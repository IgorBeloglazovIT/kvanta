
"""
Вычислительное ядро приложения «Кванта».

Главная функция — compute(query): принимает запрос на русском языке
и возвращает JSON-строку со списком «блоков» результата (как в Wolfram|Alpha):

    {"ok": true, "pods": [{"title": "...", "blocks": [...], "plain": "..."}]}

Типы блоков:
    {"t": "math",    "v": "<mrow>…</mrow>"}   — формула в MathML
    {"t": "formula", "v": "x ∧ ¬y"}           — формула обычным текстом
    {"t": "text",    "v": "..."}              — пояснение
    {"t": "table",   "head": [...], "rows": [[...]], "hl": индекс колонки}
    {"t": "plot",    "series": [...], "xmin", "xmax", "ymin", "ymax", "fill"}
    {"t": "bars",    "labels": [...], "values": [...]}
    {"t": "examples","v": ["запрос", ...]}
"""
import json
import math
import re
import threading
from collections import Counter

import sympy as sp
from sympy.parsing.sympy_parser import (
    parse_expr,
    standard_transformations,
    implicit_multiplication_application,
    convert_xor,
)
from sympy.ntheory.modular import solve_congruence

import natural
import trig
import linalg
from la_fmt import LAError





TIME_SHORT = 6
TIME_LONG = 25

X, Y, Z, T_, N_ = sp.symbols('x y z t n')


class UserError(Exception):
    """Ошибка, текст которой можно показать пользователю как есть."""


class Timeout(Exception):
    pass


def limited(fn, seconds=TIME_SHORT):
    """Выполняет fn() с ограничением по времени (в отдельном потоке)."""
    box = {}

    def run():
        try:
            box['v'] = fn()
        except BaseException as ex:
            box['e'] = ex

    th = threading.Thread(target=run, daemon=True)
    th.start()
    th.join(seconds)
    if th.is_alive():
        raise Timeout()
    if 'e' in box:
        raise box['e']
    return box.get('v')


def soft(fn, seconds=TIME_SHORT):
    """Как limited(), но при любой ошибке возвращает None."""
    try:
        return limited(fn, seconds)
    except Exception:
        return None


def main_calc(fn):
    """Основное вычисление: при превышении времени — понятная ошибка."""
    try:
        return limited(fn, TIME_LONG)
    except Timeout:
        raise UserError('Вычисление заняло слишком много времени. '
                        'Попробуйте упростить запрос.')






def MML(e):
    """Формула SymPy → блок MathML."""
    return {'t': 'math', 'v': mathml(e)}


def MMLraw(s):
    return {'t': 'math', 'v': s}


def FORM(s):
    return {'t': 'formula', 'v': s}


def TXT(s):
    return {'t': 'text', 'v': s}


def TABLE(head, rows, hl=None):
    return {'t': 'table', 'head': [str(h) for h in head],
            'rows': [[str(c) for c in r] for r in rows], 'hl': hl}


class Result:
    def __init__(self):
        self.pods = []

    def pod(self, title, *blocks, plain=''):
        blocks = [b for b in blocks if b]
        if blocks:
            self.pods.append({'title': title, 'blocks': blocks,
                              'plain': plain or ''})

    def expr(self, title, e, prefix=None):
        """Блок с одной формулой SymPy (prefix — MathML перед формулой)."""
        v = mathml(e)
        if prefix:
            v = '<mrow>' + prefix + v + '</mrow>'
        self.pod(title, MMLraw(v), plain=plain(e))

    def json(self):
        mark_roles(self.pods)
        return json.dumps({'ok': True, 'pods': self.pods},
                          ensure_ascii=False, allow_nan=False)


INPUT_TITLES = {'Ввод', 'Уравнение', 'Формула', 'Система', 'Неравенство', 'Функции', 'Матрица',
                'Сравнение', 'Система сравнений', 'Рекуррентное соотношение', 'Число',
                'Матричное уравнение', 'Векторы', 'Модель Леонтьева', 'Член определителя', 'Выражение',
                'Комплексное число', 'Условие'}
NOT_MAIN = {'Вариационный ряд', 'Размер', 'Примечание', 'Метод', 'Свойства', 'Решение по шагам'}


def mark_roles(pods):
    """role: input — что ввели, main — главный ответ, plot — график, extra — остальное."""
    main_done = False
    for p in pods:
        kinds = {b['t'] for b in p['blocks']}
        if p.get('error'):
            p['role'] = 'error'
        elif kinds == {'step'}:
            p['role'] = 'extra'
        elif p['title'] in INPUT_TITLES and not main_done:
            p['role'] = 'input'
        elif kinds & {'plot', 'bars'}:
            p['role'] = 'plot'
        elif not main_done and p['title'] not in NOT_MAIN and 'examples' not in kinds:
            p['role'] = 'main'
            main_done = True
        else:
            p['role'] = 'extra'







def mathml(e):
    try:
        return natural.rus_mathml(sp.mathml(e, printer='presentation', ln_notation=True,
                                            inv_trig_style='full'))
    except Exception:
        return '<mtext>%s</mtext>' % _esc(plain(e))


def _esc(s):
    return (str(s).replace('&', '&amp;').replace('<', '&lt;')
            .replace('>', '&gt;'))


def set_plain(st):
    if isinstance(st, sp.Interval):
        return '%s%s; %s%s' % ('(' if st.left_open else '[', plain(st.start),
                               plain(st.end), ')' if st.right_open else ']')
    if isinstance(st, sp.Union):
        return ' ∪ '.join(set_plain(a) for a in st.args)
    if isinstance(st, sp.FiniteSet):
        return '{' + '; '.join(plain(a) for a in st.args) + '}'
    if st == sp.S.Reals:
        return 'ℝ'
    if st == sp.S.EmptySet:
        return '∅'
    if isinstance(st, sp.ImageSet):
        lam = st.lamda
        return '{%s | %s ∈ ℤ}' % (plain(lam.expr), lam.variables[0])
    return None


def plain(e):
    """Запись в одну строку (для копирования)."""
    if isinstance(e, sp.Set):
        sp_ = set_plain(e)
        if sp_ is not None:
            return sp_
    try:
        s = sp.sstr(e)
    except Exception:
        s = str(e)
    s = s.replace('**', '^').replace('sqrt', '√')
    s = re.sub(r'\boo\b', '∞', s)
    s = re.sub(r'\bpi\b', 'π', s)
    s = re.sub(r'\blog\(([^(),]+),', r'Лог(\1,', s)
    s = re.sub(r'\blog\(', 'ln(', s)
    s = re.sub(r'\bE\b', 'e', s)
    return natural.rus_plain(s)


SP = '<mspace width="0.25em"/>'


def mo(s):
    return '<mo>%s</mo>' % s


def mi(s):
    return '<mi>%s</mi>' % _esc(s)


def mn(s):
    return '<mn>%s</mn>' % _esc(s)


def mt(s):
    return '<mtext>%s</mtext>' % _esc(s)


def row(*parts):
    return '<mrow>' + ''.join(parts) + '</mrow>'


def eq_mml(left, right, op='='):
    return row(mathml(left), mo(op), mathml(right))


def approx_str(v, digits=10):
    try:
        f = sp.N(v, digits)
        if f.is_real:
            s = format(float(f), '.%dg' % digits)
            return s
        re_, im_ = sp.re(f), sp.im(f)
        a = format(float(re_), '.%dg' % digits)
        b = format(abs(float(im_)), '.%dg' % digits)
        return '%s %s %si' % (a, '-' if float(im_) < 0 else '+', b)
    except Exception:
        return None


def needs_approx(v):
    try:
        return bool(v.is_number) and not v.is_Rational and bool(v.is_finite)
    except Exception:
        return False


def too_long(v):
    try:
        return v.is_number and len(sp.sstr(v)) > 70
    except Exception:
        return False


def compact(v):
    """Громоздкое точное значение (корни кубических и т.п.) → десятичное."""
    if too_long(v):
        try:
            return sp.N(v, 10, chop=True)
        except Exception:
            return v
    return v


def with_approx(left, right, op='='):
    """MathML «left = right ≈ число»."""
    if isinstance(right, sp.Basic) and right.has(sp.Float):
        return row(mathml(left), mo('≈'), mn(approx_str(right)))
    if too_long(right):
        a = approx_str(sp.N(right, 15, chop=True))
        if a:
            return row(mathml(left), mo('≈'), mn(a))
    s = eq_mml(left, right, op)
    if needs_approx(right):
        a = approx_str(right)
        if a:
            s = row(s, mo('≈'), mn(a))
    return s


def num_plain(v):
    if isinstance(v, sp.Basic) and v.has(sp.Float):
        return '≈ ' + (approx_str(v) or plain(v))
    if too_long(v):
        return '≈ ' + (approx_str(sp.N(v, 15, chop=True)) or plain(v))
    if needs_approx(v):
        return '%s ≈ %s' % (plain(v), approx_str(v))
    return plain(v)


SUP = str.maketrans('0123456789', '⁰¹²³⁴⁵⁶⁷⁸⁹')
SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')


def sup(k):
    return str(k).translate(SUP)


def natkey(name):
    return [int(p) if p.isdigit() else p for p in re.split(r'(\d+)', str(name))]






TRANSF = standard_transformations + (implicit_multiplication_application,
                                     convert_xor)
TRANSF_SIMPLE = standard_transformations + (convert_xor,)


def _lg(a):
    return sp.log(a, 10)


def _log2(a):
    return sp.log(a, 2)


LOCALS = {
    'e': sp.E, 'E': sp.E, 'pi': sp.pi, 'oo': sp.oo, 'i': sp.I, 'I': sp.I,
    'ln': sp.log, 'lg': _lg, 'log2': _log2, 'abs': sp.Abs,
    'x': X, 'y': Y, 'z': Z, 't': T_, 'n': N_, 'cbrt': sp.cbrt,
}
for _k in range(2, 21):
    LOCALS['root%d' % _k] = (lambda a, _k=_k: sp.root(a, _k))

_FUNC_NAMES = ['arcctg', 'arctg', 'arcsin', 'arccos', 'asin', 'acos', 'atan',
               'sinh', 'cosh', 'tanh', 'sqrt', 'sin', 'cos', 'tan', 'cot',
               'ctg', 'tg', 'exp', 'ln', 'lg', 'log', 'abs']
_FUNC_SET = set(_FUNC_NAMES)

_SYM_REPL = [('×', '*'), ('·', '*'), ('∙', '*'), ('÷', '/'), ('−', '-'),
             ('–', '-'), ('π', 'pi'), ('∞', 'oo'), ('²', '^2'), ('³', '^3'),
             ('≠', '!='), ('≤', '<='), ('≥', '>='), ('°', '*pi/180'),
             ('ⅇ', 'e')]

_WORD_REPL = [(r'\barcctg\b', 'acot'), (r'\barctg\b', 'atan'),
              (r'\barcsin\b', 'asin'), (r'\barccos\b', 'acos'),
              (r'\btg\b', 'tan'), (r'\bctg\b', 'cot'),
              (r'\bsh\b', 'sinh'), (r'\bch\b', 'cosh'), (r'\bth\b', 'tanh'),
              (r'бесконечност\w*', 'oo'), (r'\bmod\b', '%'),
              (r'\bC\(', 'binomial('), (r'\bA\(', 'ff('),
              (r'\bP\(', 'factorial(')]


def _func_arg(m):
    """sinx → sin(x), sin2x → sin(2x), но sinh не трогаем."""
    f, arg = m.group(1), m.group(2)
    if (f + arg) in _FUNC_SET or (f + arg[:1]) in _FUNC_SET:
        return m.group(0)
    return '%s(%s)' % (f, arg)


_FUNC_ARG_RE = re.compile(r'\b(%s)(\d*[a-z])\b' % '|'.join(_FUNC_NAMES))


_SPACED_FUNC = re.compile(r'(?<![A-Za-z])(asin|acos|atan|acot|sinh|cosh|tanh|sin|cos|tan|cot|ln|lg|exp|sqrt)[ \t]+(?=[0-9A-Za-z])')
_ATOM = re.compile(r'(\d+(?:\.\d+)?)?[ \t]*(pi(?![A-Za-z]))?[ \t]*([A-Za-z](?![A-Za-z0-9_(]))?')


def _spaced_args(s):
    """«sin x cos 2x» → «sin(x) cos(2x)»: аргумент без скобок — число, π и одна буква."""
    out, i = '', 0
    while True:
        m = _SPACED_FUNC.search(s, i)
        if not m:
            return out + s[i:]
        a = _ATOM.match(s, m.end())
        atom = a.group(0).strip() if a else ''
        nxt = s[a.end():a.end() + 1] if a else ''
        if not atom or not a.group(0).strip() or nxt in ('^', '(') or (a.group(1) and not a.group(2)
                                                                        and not a.group(3)):
            out += s[i:m.end()]
            i = m.end()
            continue
        out += s[i:m.start()] + '%s(%s)' % (m.group(1), atom)
        i = a.end()


_POW_FUNC = re.compile(r'(?<![A-Za-z])(asin|acos|atan|sinh|cosh|tanh|sin|cos|tan|cot|ln|lg)\s*\^\s*(\d+)\s*'
                       r'(\((?:[^()]|\([^()]*\))*\)|\d*\.?\d*\s*(?:pi)?\s*[A-Za-z](?![A-Za-z(]))')


def prep(s):
    """Приводит запрос к синтаксису, понятному SymPy."""
    s = s.strip()
    s = s.replace('²', '^2').replace('³', '^3')
    s = _POW_FUNC.sub(lambda m: '%s(%s)^%s' % (m.group(1), m.group(3).strip('() ') if m.group(3).startswith('(') else m.group(3).strip(), m.group(2)), s)
    s = re.sub(r'√\s*(\d+(?:\.\d+)?|[A-Za-z]\w*)', r'sqrt(\1)', s)
    s = s.replace('√', 'sqrt')
    for a, b in _SYM_REPL:
        s = s.replace(a, b)
    s = re.sub(r'\|([^|]+)\|', r'Abs(\1)', s)
    s = _FUNC_ARG_RE.sub(_func_arg, s)
    for pat, rep in _WORD_REPL:
        s = re.sub(pat, rep, s)
    s = _spaced_args(s)
    return s


def parse(s, evaluate=True, simple=False, local=None):
    src = prep(s)
    if not src:
        raise UserError('Пустое выражение.')
    if re.search(r'[А-Яа-яЁё]', src) and not (local and any(
            re.search(r'[А-Яа-яЁё]', k) for k in local)):
        raise UserError('Не понял запрос «%s». Откройте разделы (значок с квадратиками '
                        'вверху), чтобы посмотреть примеры запросов.' % s.strip())
    loc = dict(LOCALS)
    if local:
        loc.update(local)
    try:
        e = parse_expr(src, local_dict=loc,
                       transformations=TRANSF_SIMPLE if simple else TRANSF,
                       evaluate=evaluate)
    except Exception:
        raise UserError('Не удалось разобрать выражение «%s». '
                        'Проверьте скобки и знаки операций.' % s.strip())
    if callable(e) and not isinstance(e, sp.Basic):
        raise UserError('Похоже, у функции не указан аргумент: «%s».' % s.strip())
    if evaluate and isinstance(e, sp.Basic) and not isinstance(e, sp.MatrixBase):
        fl = e.atoms(sp.Float)
        if fl:
            e = e.xreplace({f: sp.nsimplify(f, rational=True) for f in fl})
    return e


def split_top(s, seps=',;'):
    """Делит строку по разделителям вне скобок."""
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            depth -= 1
        if ch in seps and depth == 0:
            out.append(cur)
            cur = ''
        else:
            cur += ch
    out.append(cur)
    return [p.strip() for p in out if p.strip()]


_REL_RE = re.compile(r'(<=|>=|!=|==|=|<|>)')
_REL = {'=': sp.Eq, '==': sp.Eq, '<': sp.Lt, '>': sp.Gt,
        '<=': sp.Le, '>=': sp.Ge, '!=': sp.Ne}


def has_rel(s):
    s = s.replace('≤', '<=').replace('≥', '>=').replace('≠', '!=')
    return bool(_REL_RE.search(s))


def parse_rel(s, evaluate=True):
    """Возвращает список отношений (для цепочки a < x < b) или выражение."""
    s = s.replace('≤', '<=').replace('≥', '>=').replace('≠', '!=')
    parts = _REL_RE.split(s)
    if len(parts) == 1:
        return parse(s, evaluate=evaluate)
    exprs = [parse(p, evaluate=evaluate) for p in parts[0::2]]
    ops = parts[1::2]
    return [_REL[o](a, b, evaluate=False)
            for o, a, b in zip(ops, exprs, exprs[1:])]


def pick_var(syms, preferred=None):
    syms = sorted(syms, key=lambda s: natkey(s.name))
    if preferred is not None:
        return preferred
    for name in ('x', 'y', 't', 'z', 'n'):
        for s in syms:
            if s.name == name:
                return s
    return syms[0] if syms else X


_VAR_TAIL = re.compile(r'\s+(?:относительно|по|для)\s+([A-Za-z]\w*)\s*$', re.I)


def take_var(text):
    m = _VAR_TAIL.search(text)
    if m:
        return text[:m.start()], sp.Symbol(m.group(1))
    return text, None


def ints(s):
    return [int(v) for v in re.findall(r'-?\d+', s)]






def _fl(v):
    try:
        c = complex(v)
    except Exception:
        return None
    if abs(c.imag) > 1e-9 * max(1.0, abs(c.real)):
        return None
    r = c.real
    if not math.isfinite(r):
        return None
    return float('%.6g' % r)


def _refine_root(g, lo, hi, flo):
    for _ in range(50):
        mid = (lo + hi) / 2
        try:
            fm = _fl(g(mid))
        except Exception:
            fm = None
        if fm is None:
            return None
        if flo * fm <= 0:
            hi = mid
        else:
            lo, flo = mid, fm
    return (lo + hi) / 2


def _refine_ext(g, lo, hi, sign):
    """Золотое сечение: sign=+1 ищет максимум, -1 — минимум."""
    phi = (5 ** 0.5 - 1) / 2
    try:
        for _ in range(60):
            c = hi - phi * (hi - lo)
            d = lo + phi * (hi - lo)
            fc, fd = _fl(g(c)), _fl(g(d))
            if fc is None or fd is None:
                return None
            if sign * fc > sign * fd:
                hi = d
            else:
                lo = c
        return (lo + hi) / 2
    except Exception:
        return None


def _marks(gs, series):
    """Нули, экстремумы (одна функция) или точки пересечения (две функции)."""
    marks = []
    if len(series) == 1:
        g, xs, ys = gs[0], series[0]['x'], series[0]['y']
        span = (max(v for v in ys if v is not None) - min(v for v in ys if v is not None)) or 1
        for i in range(1, len(xs)):
            y0, y1 = ys[i - 1], ys[i]
            if y0 is None or y1 is None:
                continue
            if y0 == 0 or y0 * y1 < 0:
                if abs(y1 - y0) > span * 0.5:
                    continue
                r = xs[i - 1] if y0 == 0 else _refine_root(g, xs[i - 1], xs[i], y0)
                if r is not None:
                    marks.append({'x': r, 'y': 0.0, 'kind': 'root'})
        for i in range(1, len(xs) - 1):
            y0, y1, y2 = ys[i - 1], ys[i], ys[i + 1]
            if None in (y0, y1, y2):
                continue
            if (y1 - y0) * (y2 - y1) < 0 and abs(y2 - y0) < span * 0.5:
                sign = 1 if y1 > y0 else -1
                r = _refine_ext(g, xs[i - 1], xs[i + 1], sign)
                if r is not None:
                    yv = _fl(g(r))
                    if yv is not None:
                        marks.append({'x': r, 'y': yv, 'kind': 'max' if sign > 0 else 'min'})
    elif len(series) == 2:
        g1, g2 = gs
        xs = series[0]['x']
        d = [None if (a is None or b is None) else a - b
             for a, b in zip(series[0]['y'], series[1]['y'])]
        dv = [v for v in d if v is not None]
        span = (max(dv) - min(dv)) if dv else 1
        def h(x):
            return g1(x) - g2(x)
        for i in range(1, len(xs)):
            y0, y1 = d[i - 1], d[i]
            if y0 is None or y1 is None:
                continue
            if (y0 == 0 or y0 * y1 < 0) and abs(y1 - y0) < span * 0.5:
                r = xs[i - 1] if y0 == 0 else _refine_root(h, xs[i - 1], xs[i], y0)
                if r is not None:
                    yv = _fl(g1(r))
                    if yv is not None:
                        marks.append({'x': r, 'y': yv, 'kind': 'cross'})
    clean = []
    for m in marks:
        if all(abs(m['x'] - c['x']) > 1e-7 or m['kind'] != c['kind'] for c in clean):
            clean.append({'x': float('%.10g' % m['x']), 'y': float('%.10g' % m['y']), 'kind': m['kind']})
    return clean if len(clean) <= 24 else [c for c in clean if c['kind'] != 'max' and c['kind'] != 'min'][:24]


def plot_data(funcs, var, a, b, labels=None, n=400, fill=None, yrange=None):
    a, b = float(a), float(b)
    if not (math.isfinite(a) and math.isfinite(b)) or a >= b:
        return None
    labels = labels or [plain(f) for f in funcs]
    series, allys, gs, srcs = [], [], [], []
    for f, lab in zip(funcs, labels):
        try:
            g = sp.lambdify(var, f, modules='mpmath')
        except Exception:
            continue
        xs, ys = [], []
        for i in range(n + 1):
            xv = a + (b - a) * i / n
            try:
                yv = _fl(g(xv))
            except Exception:
                yv = None
            xs.append(float('%.8g' % xv))
            ys.append(yv)
        series.append({'label': lab, 'x': xs, 'y': ys})
        gs.append(g)
        srcs.append(sp.srepr(f))
        allys += [v for v in ys if v is not None]
    if not allys:
        return None
    if yrange:
        lo, hi = yrange
        pad = 0
    else:
        s = sorted(allys)
        k = len(s)
        lo, hi = s[int(0.03 * (k - 1))], s[int(0.97 * (k - 1))]
        if hi - lo < 1e-12 or (s[-1] - s[0]) <= 4 * (hi - lo):
            lo, hi = s[0], s[-1]
        if hi - lo < 1e-9:
            lo, hi = lo - 1, hi + 1
        if 0 < lo < (hi - lo) * 0.6:
            lo = 0.0
        if 0 > hi > -(hi - lo) * 0.6:
            hi = 0.0
        pad = (hi - lo) * 0.08
    out = {'t': 'plot', 'series': series, 'xmin': a, 'xmax': b,
           'ymin': lo - pad, 'ymax': hi + pad,
           'src': srcs, 'var': sp.srepr(var)}
    try:
        out['marks'] = limited(lambda: _marks(gs, series), 4)
    except Exception:
        out['marks'] = []
    if fill:
        out['fill'] = [float(fill[0]), float(fill[1])]
    return out


_SREPR_NS = {k: v for k, v in sp.__dict__.items() if not k.startswith('_')}
_SREPR_NS['__builtins__'] = {}


def _from_srepr(text):
    """Обратно из sp.srepr (строки приходят только с нашей же страницы)."""
    return eval(text, dict(_SREPR_NS))


def replot(payload):
    """Пересчёт графика для нового отрезка (масштаб и сдвиг в приложении)."""
    try:
        req = json.loads(payload)
        var = _from_srepr(req['var'])
        funcs = [_from_srepr(t) for t in req['src']]
        data = plot_data(funcs, var, req['xmin'], req['xmax'], labels=req.get('labels'),
                         fill=req.get('fill'), yrange=(req['ymin'], req['ymax']))
        return json.dumps(data or {}, ensure_ascii=False, allow_nan=False)
    except Exception:
        return '{}'


def range_for(points, default=(-10.0, 10.0)):
    pts = []
    for p in points:
        try:
            if p.is_real and p.is_finite:
                pts.append(float(p))
        except Exception:
            pass
    if not pts:
        return default
    lo, hi = min(pts), max(pts)
    c = (lo + hi) / 2
    span = max(5.0, (hi - lo) * 0.75 + 2)
    return c - span, c + span


def single_var(e):
    syms = e.free_symbols
    return next(iter(syms)) if len(syms) == 1 else None






_INTERVAL_RE = re.compile(
    r'\s*[,;]?\s*(?:(?:и\s+)?(?:найди(?:те)?\s+)?(?:все\s+)?(?:корни\s*,?\s*)?(?:принадлежащие|на|из|в)\s+'
    r'(?:отрезк[уеа]|промежутк[уеа]|интервал[уеа])|[a-zA-Z]\s*∈|при)\s*'
    r'(?P<l>[\[(])\s*(?P<a>[^;\]\)]+?)\s*[;,]\s*(?P<b>[^;\]\)]+?)\s*(?P<r>[\])])\s*$', re.I)


def take_interval(text):
    m = _INTERVAL_RE.search(text)
    if not m:
        return text, None
    try:
        a, b = parse(m.group('a')), parse(m.group('b'))
        if not (a.is_real and b.is_real) or float(a) > float(b):
            return text, None
    except UserError:
        return text, None
    return text[:m.start()], (a, b, m.group('l') == '[', m.group('r') == ']')


def clean_shown(e):
    """Убираем следы разбора без вычисления: «1*3» → «3», «−1·x» → «−x»."""
    def fix(x):
        nums = [a for a in x.args if a.is_Number]
        if len(nums) >= 2 or any(a in (1, -1) for a in nums):
            coef = sp.Mul(*nums)
            rest = [a for a in x.args if not a.is_Number]
            return sp.Mul(coef, *rest) if rest else coef
        return x
    return e.replace(lambda x: x.is_Mul, fix)


def do_solve(res, text):
    text, interval = take_interval(text)
    text, var = take_var(text)
    if '≡' in text:
        return do_congruence(res, text)
    if is_recurrence(text):
        return do_recurrence(res, text)
    parts = split_top(text, ';')
    if len(parts) == 1:
        cand = split_top(text, ',')
        if len(cand) > 1 and all(has_rel(c) for c in cand):
            parts = cand
    rels = [parse_rel(p) for p in parts]
    if len(rels) > 1:
        return solve_system(res, rels)
    r = rels[0]
    if not isinstance(r, list) and not r.free_symbols:
        return do_expression(res, text)
    if isinstance(r, list):
        if len(r) == 1 and isinstance(r[0], sp.Equality):
            shown = soft(lambda: parse_rel(parts[0], evaluate=False), 3)
            shown = shown[0] if isinstance(shown, list) and len(shown) == 1 else None
            if shown is not None:
                cleaned = soft(lambda: clean_shown(shown), 2)
                if cleaned is not None:
                    shown = cleaned
            return solve_equation(res, r[0], var, shown, interval)
        return solve_inequality(res, r, var)
    return solve_equation(res, sp.Eq(r, 0, evaluate=False), var, None, interval)


def _ordered(vals):
    def key(r):
        try:
            c = complex(sp.N(r))
            return (c.real, c.imag)
        except Exception:
            return (0, 0)
    try:
        return sorted(vals, key=key)
    except Exception:
        return list(vals)


def roots_pod(res, title, roots, v):
    roots = [sp.N(r, 15) if isinstance(r, sp.Basic) and r.has(sp.CRootOf) else r
             for r in roots]
    roots = _ordered(roots)
    if not roots:
        res.pod(title, TXT('Решений нет.'))
        return
    blocks, plains = [], []
    for i, r in enumerate(roots):
        name = sp.Symbol('%s_%d' % (v.name, i + 1)) if len(roots) > 1 else v
        blocks.append(MMLraw(with_approx(name, r)))
        name_p = '%s%s' % (v.name, str(i + 1).translate(SUB)) if len(roots) > 1 else v.name
        np_ = num_plain(r)
        plains.append(('%s %s' if np_.startswith('≈') else '%s = %s') % (name_p, np_))
    res.pod(title, *blocks, plain='; '.join(plains))


def numeric_roots(expr, v, a=-50.0, b=50.0, n=4000):
    try:
        g = sp.lambdify(v, expr, modules='mpmath')
    except Exception:
        return []
    found = []
    prev_x, prev_y = None, None
    for i in range(n + 1):
        xv = a + (b - a) * i / n
        try:
            yv = _fl(g(xv))
        except Exception:
            yv = None
        if yv is not None and prev_y is not None and prev_y * yv <= 0:
            lo, hi, flo = prev_x, xv, prev_y
            for _ in range(60):
                mid = (lo + hi) / 2
                try:
                    fm = _fl(g(mid))
                except Exception:
                    fm = None
                if fm is None:
                    break
                if flo * fm <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fm
            r = (lo + hi) / 2
            if abs(r) < 1e-9:
                r = 0.0
            try:
                if abs(float(g(r))) < 1e-6 and all(abs(r - q) > 1e-6 for q in found):
                    found.append(r)
            except Exception:
                pass
        prev_x, prev_y = xv, yv
    return found


def trig_scale(expr, v):
    """Если уравнение тригонометрическое с аргументами вида c·v + d (c соизмеримы),
    возвращает g — общий множитель, так что все аргументы = k·(g·v) + d."""
    fs = [f for f in expr.atoms(sp.sin, sp.cos, sp.tan, sp.cot) if f.has(v)]
    if not fs:
        return None
    if expr.xreplace({f: sp.Dummy() for f in fs}).has(v):
        return None
    coeffs = []
    for f in fs:
        c = sp.diff(f.args[0], v)
        if c.has(v) or c == 0:
            return None
        coeffs.append(sp.nsimplify(c))
    base = abs(coeffs[0])
    ratios = [sp.nsimplify(abs(c) / base) for c in coeffs]
    if not all(r.is_Rational for r in ratios):
        return None
    g = sp.Rational(sp.igcd(*[r.p for r in ratios]), sp.ilcm(*[r.q for r in ratios]))
    return sp.simplify(base * g)


def solve_trig(expr, v, g):
    """Подстановка t = g·v, раскрытие кратных углов, разложение на множители."""
    t = sp.Symbol('t_', real=True)
    e_t = sp.expand_trig(sp.expand(expr.subs(v, t / g)))
    e_t = sp.together(sp.expand(e_t))
    num = sp.numer(e_t)
    _, facs = sp.factor_list(num)
    sets = []
    for fac, _m in facs:
        if not fac.has(t):
            continue
        st = limited(lambda fac=fac: sp.solveset(fac, t, sp.S.Reals), 6)
        if st == sp.S.EmptySet:
            continue
        parts = _imagesets(st) if not isinstance(st, sp.ImageSet) else [st]
        if not parts:
            return None
        sets += parts
    if not sets:
        return sp.S.EmptySet
    k = sp.Symbol('n', integer=True)
    out = []
    seen = set()
    for st in sets:
        lam = st.lamda
        e = sp.expand(lam.expr.subs(lam.variables[0], k) / g)
        key = sp.srepr(e)
        if key not in seen:
            seen.add(key)
            out.append(sp.ImageSet(sp.Lambda(k, e), sp.S.Integers))
    return out[0] if len(out) == 1 else sp.Union(*out, evaluate=False)






KSYM = sp.Symbol('k', integer=True)


def disp(e):
    """Округляем длинные десятичные числа для показа."""
    if isinstance(e, sp.Basic):
        fl = e.atoms(sp.Float)
        if fl:
            return e.xreplace({f: sp.Float(f, 6) for f in fl})
    return e


def sc_disp(e, t):
    """Многочлен от S, C → выражение с sin t, cos t."""
    return disp(e.xreplace({trig.S: sp.sin(t), trig.C: sp.cos(t)}))


def fam_mml(var, f):
    """MathML и текст серии «x = база + шаг·k»."""
    base, step = disp(f.base), disp(f.step)
    term = step * KSYM
    if isinstance(var, sp.Symbol):
        parts, txt = [mi(var.name), mo('=')], '%s = ' % var.name
    else:
        parts, txt = [mathml(var), mo('=')], '%s = ' % plain(var)
    if f.kind == 'alt':
        neg = float(sp.N(base)) < 0
        b = -base if neg else base
        powk = '<msup><mrow><mo>(</mo><mo>−</mo><mn>1</mn><mo>)</mo></mrow>%s</msup>' % (
            '<mrow><mi>k</mi><mo>+</mo><mn>1</mn></mrow>' if neg else '<mi>k</mi>')
        parts += [powk, mo('·'), mathml(b), mo('+'), mathml(term)]
        txt += '(−1)^%s·%s + %s' % ('(k+1)' if neg else 'k', plain(b), plain(term))
    elif f.kind == 'pm':
        parts += [mo('±'), mathml(base), mo('+'), mathml(term)]
        txt += '±%s + %s' % (plain(base), plain(term))
    elif base == 0:
        parts += [mathml(term)]
        txt += plain(term)
    else:
        parts += [mathml(base), mo('+'), mathml(term)]
        txt += '%s + %s' % (plain(base), plain(term))
    return row(*parts), txt


def school(kind, a, t):
    """Ответ к простейшему уравнению kind(t) = a в школьной записи (список серий)."""
    av = trig.as_real(a)
    if av is None:
        return []
    F = trig.Family
    if kind in ('sin', 'cos') and abs(av) > 1 + 1e-12:
        return []
    pi = sp.pi
    if kind == 'sin':
        if abs(av) < 1e-15:
            return [F(sp.Integer(0), pi)]
        if abs(av - 1) < 1e-15:
            return [F(pi / 2, 2 * pi)]
        if abs(av + 1) < 1e-15:
            return [F(-pi / 2, 2 * pi)]
        return [F(trig.nice(sp.asin(a)) if not isinstance(a, sp.Float) else sp.Float(sp.asin(a), 8), pi, 'alt')]
    if kind == 'cos':
        if abs(av) < 1e-15:
            return [F(pi / 2, pi)]
        if abs(av - 1) < 1e-15:
            return [F(sp.Integer(0), 2 * pi)]
        if abs(av + 1) < 1e-15:
            return [F(pi, 2 * pi)]
        return [F(trig.nice(sp.acos(a)) if not isinstance(a, sp.Float) else sp.Float(sp.acos(a), 8), 2 * pi, 'pm')]
    return [F(trig.nice(sp.atan(a)) if not isinstance(a, sp.Float) else sp.Float(sp.atan(a), 8), pi)]


FN = {'sin': sp.sin, 'cos': sp.cos, 'tan': sp.tan}


def trig_steps(sol, v):
    """Ход решения → блоки."""
    t = sol.tvar
    blocks = []
    n = 0

    def line(text, ml=None):
        nonlocal n
        if text:
            text = re.sub(r'\bsin', 'син', text)
            text = re.sub(r'\bcos', 'кос', text)
            text = re.sub(r'\btg\b', 'тнг', text)
            blocks.append(TXT(text))
        if ml:
            blocks.append(MMLraw(ml))

    for st in sol.steps:
        kind = st[0]
        if kind == 'subst':
            line('Замена:', row(mi(st[1].name), mo('='), mathml(st[2])))
        elif kind == 'domain':
            ml = row(*sum([[mathml(sc_disp(f, t)), mo('≠'), mn(0), mo(',')] for f in st[1]], [])[:-1])
            line('ОДЗ (знаменатели не равны нулю):', ml)
        elif kind == 'text':
            line(st[1])
        elif kind == 'eq':
            line(None, eq_mml(sc_disp(st[1], t), st[2]))
        elif kind == 'factor':
            line('Приравниваем к нулю множитель:', eq_mml(sc_disp(st[1], t), 0))
        elif kind == 'poly':
            fn = FN[st[1]](t)
            line(None, eq_mml(disp(st[2].xreplace({trig.U: fn})), 0))
        elif kind == 'simple':
            fn = FN[st[1]](t)
            a = disp(st[2])
            fams = school(st[1], st[2], t)
            left = row(mathml(fn), mo('='), mathml(a))
            if not fams:
                line(None, row(left, mo('&nbsp;'), mo('⇒'), mo('&nbsp;'), mtext_('решений нет, так как |%s| ≤ 1'
                                                                                  % plain(fn))))
            else:
                ml, _ = fam_mml(t, fams[0])
                line(None, row(left, mo('&nbsp;'), mo('⇒'), mo('&nbsp;'), ml))
        elif kind == 'aux':
            a, b, d, R, phi, rhs = st[1:]
            line('Метод вспомогательного угла: делим обе части на √(a² + b²) = %s, где a = %s, b = %s — '
                 'коэффициенты при sin %s и cos %s:' % (ptxt(plain(R)), ptxt(plain(a)), ptxt(plain(b)), t, t), None)
            arg = sp.Add(t, disp(phi), evaluate=False) if phi != 0 else t
            left = row(mi('син'), mo('('), mathml(arg), mo(')'), mo('='), mathml(disp(rhs)))
            fams = school('sin', rhs, t)
            if fams:
                ml, _ = fam_mml(arg, fams[0])
                line(None, row(left, mo('&nbsp;'), mo('⇒'), mo('&nbsp;'), ml))
            else:
                line(None, row(left, mo('&nbsp;'), mo('⇒'), mo('&nbsp;'), mtext_('решений нет')))
        elif kind == 'removed':
            txt = '; '.join(ptxt(fam_mml(t, f)[1]) for f in st[1])
            line('Исключаем значения, не входящие в ОДЗ: ' + txt + '.')
        elif kind == 'back':
            line('Обратная замена: %s = %s, то есть делим найденные серии на %s.' %
                 (st[1].name, ptxt(plain(st[2])), ptxt(plain(st[2] / v))))
    line('Каждая серия проверена подстановкой в исходное уравнение.')
    return blocks


def ptxt(s):
    """Текстовая запись для фраз: 2*π*k → 2πk, √(3)*x → √3·x."""
    s = re.sub(r'(\d)\*(?=[πkxyztX(√a-zа-я])', r'\1', str(s))
    s = re.sub(r'π\*(?=[kxyzt])', 'π', s)
    s = re.sub(r'√\((\d+)\)', r'√\1', s)
    return s.replace('*', '·').replace('-', '−')


def mtext_(s):
    return '<mtext>%s</mtext>' % _esc(s)


def trig_pods(res, eq, v, expr, sol, interval):
    if sol.all_real:
        if sol.excluded:
            ex = '; '.join(ptxt(fam_mml(v, trig.Family(f.base / sol.g, f.step / sol.g, f.kind))[1])
                           for f in sol.excluded)
            res.pod('Решение', TXT('Любое %s, кроме %s, k ∈ ℤ.' % (v, ex)),
                    plain='любое %s, кроме %s' % (v, ex))
        else:
            res.pod('Решение', TXT('Любое действительное %s — уравнение является тождеством.' % v),
                    plain='любое %s' % v)
    elif not sol.families:
        res.pod('Решение', TXT('Действительных решений нет.'), plain='нет решений')
    else:
        blocks, plains = [], []
        for f in sol.families:
            ml, txt = fam_mml(v, f)
            blocks.append(MMLraw(ml))
            plains.append(txt)
        blocks.append(TXT('k ∈ ℤ'))
        if sol.alt:
            ml, txt = fam_mml(v, sol.alt[2])
            blocks.append(TXT('Две серии можно записать одной формулой:'))
            blocks.append(MMLraw(ml))
        if interval:
            a, b, lc, rc = interval
            roots = trig.roots_in(sol, a, b)
            roots = [r for r in roots
                     if (lc or float(sp.N(r)) > float(sp.N(a)) + 1e-12) and (rc or float(sp.N(r)) < float(sp.N(b)) - 1e-12)]
            name = '%s%s; %s%s' % ('[' if lc else '(', ptxt(plain(a)), ptxt(plain(b)), ']' if rc else ')')
            if roots:
                blocks.append(TXT('Корни на промежутке %s:' % name))
                blocks.append(MMLraw(row(*sum([[mathml(r), mo(';')] for r in roots], [])[:-1])))
                plains.append('на %s: %s' % (name, '; '.join(plain(r) for r in roots)))
            else:
                blocks.append(TXT('На промежутке %s корней нет.' % name))
        res.pod('Решение', *blocks, plain='; '.join(plains) + ', k ∈ ℤ')
    steps = trig_steps(sol, v)
    if steps:
        res.pod('Ход решения', *steps)
        res.pods[-1]['open'] = True

    P = float(sp.N(sol.period))
    a, b = (-P, P) if P <= 30 else (-10, 10)
    if interval:
        ia, ib = float(sp.N(interval[0])), float(sp.N(interval[1]))
        pad = (ib - ia) * 0.1 + 0.1
        a, b = ia - pad, ib + pad
    funcs = [eq.lhs] if eq.rhs == 0 else [eq.lhs, eq.rhs]
    res.pod('График', soft(lambda: plot_data(funcs, v, a, b, n=600)))


def solve_equation(res, eq, var=None, shown=None, interval=None):
    expr = eq.lhs - eq.rhs
    syms = expr.free_symbols
    d = shown if shown is not None else eq
    res.pod('Уравнение', MMLraw(eq_mml(d.lhs, d.rhs)), plain=plain(d.lhs) + ' = ' + plain(d.rhs))
    if not syms:
        ok = soft(lambda: sp.simplify(expr) == 0)
        res.pod('Результат', TXT('Равенство верно.' if ok else 'Равенство неверно.'))
        return
    v = pick_var(syms, var)
    if v not in syms:
        raise UserError('Переменной %s нет в уравнении.' % v)
    others = syms - {v}
    roots_shown = []
    if others:
        sols = main_calc(lambda: sp.solve(expr, v))
        roots_pod(res, 'Решение относительно %s' % v, sols, v)
        res.pod('Примечание', TXT('Остальные буквы (%s) считаются параметрами.' %
                                  ', '.join(sorted(s.name for s in others))))
        return
    tsol = soft(lambda: trig.solve(expr, v), 20)
    if tsol is not None:
        return trig_pods(res, eq, v, expr, tsol, interval)
    g = soft(lambda: trig_scale(expr, v), 3)
    period = sp.simplify(2 * sp.pi / g) if g is not None else None
    sol = soft(lambda: solve_trig(expr, v, g), 15) if g is not None else None
    if sol is None:
        try:
            sol = limited(lambda: sp.solveset(expr, v, sp.S.Reals), 10 if g is not None else TIME_LONG)
        except Timeout:
            sol = sp.ConditionSet(v, sp.Eq(expr, 0), sp.S.Reals)
    if isinstance(sol, sp.FiniteSet):
        roots_pod(res, 'Действительные решения', list(sol), v)
        roots_shown = list(sol)
    elif sol == sp.S.EmptySet:
        res.pod('Действительные решения', TXT('Действительных решений нет.'))
    elif sol == sp.S.Reals:
        res.pod('Действительные решения', TXT('Любое действительное %s является решением.' % v))
    elif _imagesets(sol):
        blocks, plains = [], []
        for st in _imagesets(sol):
            k = st.lamda.variables[0]
            kk = sp.Symbol('k', integer=True)
            ex = st.lamda.expr.subs(k, kk)
            blocks.append(MMLraw(row(mi(v.name), mo('='), mathml(ex), mo(','), mo('&nbsp;'),
                                     mi('k'), mo('∈'), mi('ℤ'))))
            plains.append('%s = %s' % (v, plain(ex)))
        res.pod('Действительные решения', *blocks, plain='; '.join(plains) + ', k ∈ ℤ')
        base = []
        for st in _imagesets(sol):
            k = st.lamda.variables[0]
            for kv in (0, 1):
                base.append(st.lamda.expr.subs(k, kv))
        roots_shown = base
    elif soft(lambda: expr.is_polynomial(v)) and not isinstance(sol, sp.ConditionSet):
        rr = soft(lambda: [r for r in sp.Poly(expr, v).nroots(n=15)
                           if abs(sp.im(r)) < 1e-12], TIME_LONG) or []
        rr = [sp.Float(sp.re(r), 15) for r in rr]
        roots_pod(res, 'Действительные решения (приближённо)', rr, v)
        roots_shown = rr
    elif (isinstance(sol, sp.ConditionSet) or sol.has(sp.ConditionSet)) and period is not None:
        T = float(period)
        nr = numeric_roots(expr, v, 0.0, T, n=3000)
        nr = sorted({round(r % T, 10) for r in nr if abs((r % T) - T) > 1e-9})
        if nr:
            blocks = [MMLraw(row(mi(v.name), mo('≈'), mn('%.10g' % r), mo('+'), mathml(period),
                                 mi('k'))) for r in nr]
            res.pod('Решения (приближённо)', TXT('Точную формулу найти не удалось. Функция периодична '
                                                  'с периодом %s; корни на одном периоде:' % plain(period)),
                    *blocks, TXT('k ∈ ℤ'),
                    plain='; '.join('%s ≈ %.10g + %s·k' % (v, r, plain(period)) for r in nr) + ', k ∈ ℤ')
            roots_shown = [sp.Float(r) for r in nr]
        else:
            res.pod('Решения', TXT('Действительных решений не найдено.'))
    elif isinstance(sol, sp.ConditionSet) or sol.has(sp.ConditionSet):
        nr = numeric_roots(expr, v)
        if nr:
            blocks = [MMLraw(row(mi(v.name), mo('≈'), mn('%.10g' % r))) for r in nr]
            res.pod('Приближённые решения', TXT('Точное решение найти не удалось. '
                                                 'Найдены корни на отрезке [−50; 50]:'),
                    *blocks, plain='; '.join('%s ≈ %.10g' % (v, r) for r in nr))
            roots_shown = [sp.Float(r) for r in nr]
        else:
            res.pod('Решения', TXT('Не удалось найти решения.'))
    else:
        res.pod('Действительные решения',
                MMLraw(row(mi(v.name), mo('∈'), mathml(sol))),
                plain='%s ∈ %s' % (v, plain(sol)))

    if soft(lambda: expr.is_polynomial(v)):
        csol = soft(lambda: sp.solveset(expr, v, sp.S.Complexes))
        if isinstance(csol, sp.FiniteSet):
            nonreal = [c for c in csol if c.is_real is False]
            if nonreal:
                roots_pod(res, 'Комплексные решения', nonreal, v)

    a, b = range_for(roots_shown)
    if period is not None and float(period) < 10:
        a, b = -float(period), float(period)
    funcs = [eq.lhs] if eq.rhs == 0 else [eq.lhs, eq.rhs]
    res.pod('График', soft(lambda: plot_data(funcs, v, a, b)))


def _imagesets(sol):
    if isinstance(sol, sp.ImageSet):
        return [sol]
    if isinstance(sol, sp.Union) and all(isinstance(a, sp.ImageSet) for a in sol.args):
        return list(sol.args)
    return []


def solve_inequality(res, rels, var=None):
    syms = set()
    for r in rels:
        syms |= r.free_symbols
    if not syms:
        ok = soft(lambda: all(bool(sp.simplify(r)) for r in rels))
        res.pod('Результат', TXT('Верно.' if ok else 'Неверно.'))
        return
    if len(syms) > 1 and var is None:
        raise UserError('Неравенства с несколькими переменными пока не поддерживаются.')
    v = pick_var(syms, var)
    parts = [mathml(rels[0].lhs)]
    plain_parts = [plain(rels[0].lhs)]
    for r in rels:
        parts.append(mo(_rel_symbol(r)))
        parts.append(mathml(r.rhs))
        plain_parts += [_rel_symbol(r), plain(r.rhs)]
    res.pod('Неравенство', MMLraw(row(*parts)), plain=' '.join(plain_parts))
    sets = [main_calc(lambda r=r: sp.solveset(r, v, sp.S.Reals)) for r in rels]
    sol = sp.Intersection(*sets) if len(sets) > 1 else sets[0]
    if sol == sp.S.EmptySet:
        res.pod('Решение', TXT('Решений нет.'))
    elif sol == sp.S.Reals:
        res.pod('Решение', TXT('Любое действительное %s.' % v))
    else:
        res.pod('Решение', MMLraw(row(mi(v.name), mo('∈'), mathml(sol))),
                plain='%s ∈ %s' % (v, plain(sol)))
    pts = []
    try:
        pts = list(sol.boundary) if isinstance(sol.boundary, sp.FiniteSet) else []
    except Exception:
        pass
    a, b = range_for(pts)
    r0 = rels[0]
    funcs = [r0.lhs] if r0.rhs == 0 else [r0.lhs, r0.rhs]
    res.pod('График', soft(lambda: plot_data(funcs, v, a, b)))


def _rel_symbol(r):
    return {'<': '<', '>': '>', '<=': '≤', '>=': '≥', '!=': '≠', '==': '='}.get(
        getattr(r, 'rel_op', '='), '=')


def solve_system(res, rels):
    eqs = []
    for r in rels:
        if isinstance(r, list):
            if len(r) != 1 or not isinstance(r[0], sp.Equality):
                raise UserError('Системы неравенств пока не поддерживаются.')
            eqs.append(r[0])
        else:
            eqs.append(sp.Eq(r, 0, evaluate=False))
    syms = set()
    for e in eqs:
        syms |= e.free_symbols
    syms = sorted(syms, key=lambda s: natkey(s.name))
    table = '<mtable columnalign="left">' + ''.join(
        '<mtr><mtd>%s</mtd></mtr>' % eq_mml(e.lhs, e.rhs) for e in eqs) + '</mtable>'
    res.pod('Система', MMLraw(row(mo('{'), table)),
            plain='; '.join('%s = %s' % (plain(e.lhs), plain(e.rhs)) for e in eqs))
    sols = main_calc(lambda: sp.solve(eqs, syms, dict=True))
    if not sols:
        res.pod('Решение', TXT('Решений нет (или их не удалось найти).'))
        return
    blocks, plains = [], []
    free = set()
    for s in sols:
        parts = []
        for k in syms:
            if k in s:
                parts.append(with_approx(k, s[k]))
            else:
                free.add(k.name)
        blocks.append(MMLraw(row(*sum([[p, mo(',')] for p in parts], [])[:-1])))
        plains.append(', '.join('%s = %s' % (k, num_plain(s[k])) for k in syms if k in s))
    res.pod('Решение' if len(sols) == 1 else 'Решения (%d)' % len(sols), *blocks,
            plain='; '.join(plains))
    if free:
        res.pod('Примечание', TXT('Свободные переменные (могут быть любыми): %s.' %
                                  ', '.join(sorted(free))))






_INT_HEAD = re.compile(r'^инт(?![А-Яа-яЁё])\s*(?:\[\s*(?P<b>[^\]]+?)\s*[,;]\s*(?P<a>[^\]]+?)\s*\])?\s*(?P<f>.+)$', re.I)


def _matching_paren(s, i):
    depth = 0
    for j in range(i, len(s)):
        if s[j] == '(':
            depth += 1
        elif s[j] == ')':
            depth -= 1
            if depth == 0:
                return j
    return -1


def _strip_outer(f):
    f = f.strip()
    if f.startswith('(') and _matching_paren(f, 0) == len(f) - 1:
        return f[1:-1].strip()
    return f


def int_command(q):
    """«инт[в, н](f)» или «инт f» во всём запросе → тело для do_integral."""
    m = _INT_HEAD.match(q)
    if not m:
        return None
    f = m.group('f').strip()
    if f.startswith('(') and _matching_paren(f, 0) not in (-1, len(f) - 1):
        tail = f[_matching_paren(f, 0) + 1:].strip()
        if not re.match(r'^d[a-z]$', tail):
            return None
    if has_rel(f):
        return None
    f = _strip_outer(f)
    var = ''
    mv = re.search(r'\s*\bd([a-z])\s*$', f)
    if mv:
        var = ' d' + mv.group(1)
        f = _strip_outer(f[:mv.start()])
    if m.group('b'):
        return '%s от %s до %s%s' % (f, m.group('a'), m.group('b'), var)
    return f + var


def expand_int_calls(q):
    """«инт[в, н](f)» внутри выражения → intg(f, н, в)."""
    out, i = '', 0
    pat = re.compile(r'(?<![А-Яа-яЁё])инт(?![А-Яа-яЁё])\s*(?:\[\s*([^\]]+?)\s*[,;]\s*([^\]]+?)\s*\])?\s*\(', re.I)
    while True:
        m = pat.search(q, i)
        if not m:
            return out + q[i:]
        j = _matching_paren(q, m.end() - 1)
        if j < 0:
            return out + q[i:]
        inner = q[m.end():j]
        if m.group(1):
            out += q[i:m.start()] + 'intg(%s, %s, %s)' % (inner, m.group(2), m.group(1))
        else:
            out += q[i:m.start()] + 'intg(%s)' % inner
        i = j + 1


def _intg(f, a=None, b=None):
    f = sp.sympify(f)
    bs = set()
    if a is not None:
        bs = sp.sympify(a).free_symbols | sp.sympify(b).free_symbols
    cand = (f.free_symbols - bs) or f.free_symbols
    v = pick_var(cand) if cand else X
    return sp.integrate(f, v) if a is None else sp.integrate(f, (v, a, b))


LOCALS['intg'] = _intg


def do_simplify(res, body):
    e = parse(body)
    res.expr('Ввод', e)
    s = main_calc(lambda: sp.simplify(e))
    res.expr('Упрощённая форма', s)
    f = soft(lambda: sp.factor(s))
    if f is not None and f != s:
        res.expr('Разложение на множители', f)


def do_factor(res, body):
    e = parse(body)
    if e.is_Integer:
        return int_factor_pods(res, int(e), first=True)
    res.expr('Ввод', e)
    f = main_calc(lambda: sp.factor(e))
    res.expr('Разложение на множители', f)
    if e.is_polynomial() and len(e.free_symbols) == 1:
        fc = soft(lambda: sp.factor(e, extension=sp.I))
        if fc is not None and fc != f:
            res.expr('Над комплексными числами', fc)


def do_expand(res, body):
    e = parse(body)
    res.expr('Ввод', e)
    res.expr('Раскрытие скобок', main_calc(lambda: sp.expand(e)))


def int_factor_pods(res, nint, first=False):
    if first:
        res.pod('Число', MMLraw(mn(nint)), plain=str(nint))
    if abs(nint) < 2:
        res.pod('Разложение на простые множители', TXT('У числа %d нет простых делителей.' % nint))
        return
    if abs(nint) > 10 ** 40:
        return
    fac = soft(lambda: sp.factorint(abs(nint)), TIME_LONG)
    if fac is None:
        return
    if len(fac) == 1 and list(fac.values())[0] == 1:
        res.pod('Разложение на простые множители', TXT('%d — простое число.' % abs(nint)))
        return
    parts = []
    for p, k in sorted(fac.items()):
        parts.append('<msup><mn>%d</mn><mn>%d</mn></msup>' % (p, k) if k > 1 else mn(p))
    body = (mo('−') if nint < 0 else '') + (mo('·').join(parts))
    txt = (' · '.join('%d%s' % (p, sup(k) if k > 1 else '') for p, k in sorted(fac.items())))
    res.pod('Разложение на простые множители', MMLraw(row(mn(nint), mo('='), body)),
            plain='%d = %s%s' % (nint, '−' if nint < 0 else '', txt))


def _diff_order(word):
    words = {'вторая': 2, 'третья': 3, 'четвертая': 4, 'четвёртая': 4, 'пятая': 5}
    if not word:
        return 1
    word = word.lower()
    if word in words:
        return words[word]
    d = re.match(r'\d+', word)
    return int(d.group()) if d else 1


def do_diff(res, body, order=1):
    body = body.strip()
    var = None
    m = re.match(r'^по\s+([A-Za-z])\s+(?:от\s+)?(.+)$', body, re.I)
    if m:
        var, body = sp.Symbol(m.group(1)), m.group(2)
    body, v2 = take_var(body)
    var = var or v2
    e = parse(body)
    v = pick_var(e.free_symbols, var)
    d = main_calc(lambda: sp.diff(e, v, order))
    ds = soft(lambda: sp.simplify(d))
    if ds is not None and sp.count_ops(ds) < sp.count_ops(d):
        d = ds
    left = sp.Derivative(e, (v, order))
    res.pod('Производная' if order == 1 else 'Производная %d-го порядка' % order,
            MMLraw(eq_mml(left, d)), plain=plain(d))
    if len(e.free_symbols) == 1:
        fd = soft(lambda: sp.factor(d))
        if fd is not None and fd != d and sp.count_ops(fd) <= sp.count_ops(d) + 2:
            res.expr('Другая форма', fd)
        crit = soft(lambda: sp.solveset(sp.diff(e, v), v, sp.S.Reals))
        pts = list(crit) if isinstance(crit, sp.FiniteSet) and len(crit) <= 8 else []
        if order == 1 and pts:
            roots_pod(res, 'Критические точки (f′ = 0)', pts, v)
        a, b = range_for(pts)
        res.pod('График', soft(lambda: plot_data(
            [e, d], v, a, b, labels=['f(%s) = %s' % (v, plain(e)),
                                     "f%s(%s)" % ("′" * min(order, 3), v)])))


def do_integral(res, body):
    body = body.strip()
    var = None
    m = re.search(r'\s*\bd([a-z])\s*$', body)
    if m:
        var, body = sp.Symbol(m.group(1)), body[:m.start()]
    body, v2 = take_var(body)
    var = var or v2
    m = re.match(r'^(?P<f>.+?)\s+(?:от|на отрезке от)\s+(?P<a>.+?)\s+до\s+(?P<b>.+?)$', body, re.I)
    if not m:
        m2 = re.match(r'^(?P<f>.+?)\s*(?:на|,)\s*\[\s*(?P<a>[^;,\]]+)\s*[;,]\s*(?P<b>[^\]]+)\]\s*$', body)
        m = m2
    if m:
        e = parse(m.group('f'))
        a, b = parse(m.group('a')), parse(m.group('b'))
        v = pick_var(e.free_symbols, var)
        val = main_calc(lambda: sp.integrate(e, (v, a, b)))
        if val.has(sp.Integral):
            val = sp.N(sp.Integral(e, (v, a, b)), 15)
        else:
            vs = soft(lambda: sp.simplify(val))
            val = vs if vs is not None else val
        res.pod('Определённый интеграл', MMLraw(with_approx(sp.Integral(e, (v, a, b)), val)),
                plain=num_plain(val))
        F = soft(lambda: sp.integrate(e, v))
        if F is not None and not F.has(sp.Integral):
            res.pod('Первообразная', MMLraw(row(eq_mml(sp.Integral(e, v), F), mo('+'), mi('C'))),
                    plain=plain(F) + ' + C')
        if len(e.free_symbols) <= 1 and a.is_real and b.is_real and a.is_finite and b.is_finite:
            fa, fb = float(a), float(b)
            span = max(1.0, (fb - fa) * 0.3)
            res.pod('Площадь под графиком', soft(lambda: plot_data(
                [e], v, min(fa, fb) - span, max(fa, fb) + span, fill=(fa, fb))))
        return
    e = parse(body)
    v = pick_var(e.free_symbols, var)
    F = main_calc(lambda: sp.integrate(e, v))
    if F.has(sp.Integral):
        res.pod('Неопределённый интеграл', MMLraw(mathml(sp.Integral(e, v))),
                TXT('Первообразную не удалось выразить через элементарные функции.'))
        return
    Fs = soft(lambda: sp.simplify(F))
    if Fs is not None and sp.count_ops(Fs) < sp.count_ops(F):
        F = Fs
    res.pod('Неопределённый интеграл',
            MMLraw(row(eq_mml(sp.Integral(e, v), F), mo('+'), mi('C'))),
            plain=plain(F) + ' + C')
    if len(e.free_symbols) == 1:
        res.pod('График', soft(lambda: plot_data(
            [e, F], v, -10, 10, labels=['f(%s) = %s' % (v, plain(e)), 'F(%s)' % v])))


def do_limit(res, body):
    m = re.match(r'^(?P<f>.+?)\s*(?:,|при|когда|где)?\s*(?P<v>[A-Za-z])\s*'
                 r'(?:->|→|стремится\s+к|стремящемся\s+к)\s*(?P<p>.+)$', body.strip(), re.I)
    if not m:
        raise UserError('Не понял запрос. Пример: предел sin(x)/x при x -> 0')
    e = parse(m.group('f'))
    v = sp.Symbol(m.group('v'))
    p_str = m.group('p').strip()
    direction = None
    mm = re.match(r'^(.+?)\s*([+-])\s*0?$', p_str)
    if mm and mm.group(1).strip() not in ('', '+', '-') and p_str not in ('-oo', '+oo') \
            and not p_str.endswith('oo') and not p_str.endswith('∞'):
        direction = mm.group(2)
        p_str = mm.group(1)
    p = parse(p_str)
    if direction:
        lim = main_calc(lambda: sp.limit(e, v, p, direction))
        res.pod('Односторонний предел', MMLraw(with_approx(sp.Limit(e, v, p, direction), lim)),
                plain=num_plain(lim))
    elif p in (sp.oo, -sp.oo):
        lim = main_calc(lambda: sp.limit(e, v, p))
        res.pod('Предел', MMLraw(with_approx(sp.Limit(e, v, p), lim)), plain=num_plain(lim))
    else:
        lp = main_calc(lambda: sp.limit(e, v, p, '+'))
        lm = main_calc(lambda: sp.limit(e, v, p, '-'))
        if lp == lm:
            res.pod('Предел', MMLraw(with_approx(sp.Limit(e, v, p, '+-'), lp)),
                    plain=num_plain(lp))
        else:
            res.pod('Предел', TXT('Двусторонний предел не существует: '
                                  'односторонние пределы различны.'))
            res.pod('Справа', MMLraw(with_approx(sp.Limit(e, v, p, '+'), lp)), plain=num_plain(lp))
            res.pod('Слева', MMLraw(with_approx(sp.Limit(e, v, p, '-'), lm)), plain=num_plain(lm))
    if len(e.free_symbols) == 1:
        if p.is_finite and p.is_real:
            a, b = float(p) - 5, float(p) + 5
        else:
            a, b = (0.1, 50) if p == sp.oo else (-50, -0.1)
        res.pod('График', soft(lambda: plot_data([e], v, a, b)))


def do_series(res, body):
    m = re.match(r'^(?P<f>.+?)(?:\s+(?:в\s+точке|около|при|в)\s+(?:[A-Za-z]\s*=\s*)?(?P<p>\S+))?'
                 r'(?:\s+до\s+(?:порядка\s+|степени\s+)?(?P<k>\d+))?\s*$', body.strip(), re.I)
    e = parse(m.group('f'))
    v = pick_var(e.free_symbols)
    p = parse(m.group('p')) if m.group('p') else sp.Integer(0)
    k = int(m.group('k')) if m.group('k') else 5
    k = max(1, min(k, 30))
    s = main_calc(lambda: sp.series(e, v, p, k + 1))
    res.pod('Ряд Тейлора' if p != 0 else 'Ряд Маклорена (Тейлора в точке 0)',
            MMLraw(eq_mml(e, s)), plain=plain(s))
    poly = s.removeO()
    res.expr('Многочлен Тейлора степени %d' % k, poly)
    if len(e.free_symbols) == 1 and p.is_real:
        c = float(p)
        res.pod('Сравнение графиков', soft(lambda: plot_data(
            [e, poly], v, c - 4, c + 4, labels=[plain(e), 'многочлен степени %d' % k])))


def do_plot(res, body):
    m = re.match(r'^(?P<f>.+?)(?:\s+(?:от|на|при)\s+(?:[a-z]\s+от\s+)?(?P<a>\S+)\s+(?:до|\.\.)\s+(?P<b>\S+))?\s*$',
                 body.strip(), re.I)
    fstr = m.group('f')
    fstr = re.sub(r'\s+и\s+', ';', fstr)
    funcs = []
    for part in split_top(fstr, ';,'):
        part = re.sub(r'^\s*(?:[yf]\s*(?:\(\s*[a-z]\s*\))?\s*=)', '', part)
        if has_rel(part):
            raise UserError('Неявные графики (вида x² + y² = 1) пока не поддерживаются. '
                            'Запишите функцию в виде y = f(x).')
        funcs.append(parse(part))
    syms = set()
    for f in funcs:
        syms |= f.free_symbols
    if len(syms) > 1:
        raise UserError('Для графика нужна функция одной переменной.')
    v = next(iter(syms)) if syms else X
    a = float(parse(m.group('a'))) if m.group('a') else -10.0
    b = float(parse(m.group('b'))) if m.group('b') else 10.0
    res.pod('Функции', *[MMLraw(row(mi('y'), mo('='), mathml(f))) for f in funcs],
            plain='; '.join(plain(f) for f in funcs))
    data = main_calc(lambda: plot_data(funcs, v, a, b))
    if not data:
        raise UserError('Функция не определена на отрезке [%g; %g].' % (a, b))
    res.pod('График', data)
    if len(funcs) == 1 and syms:
        f = funcs[0]
        zeros = soft(lambda: sp.solveset(f, v, sp.Interval(a, b)))
        if isinstance(zeros, sp.FiniteSet) and 0 < len(zeros) <= 10:
            roots_pod(res, 'Нули функции на отрезке', list(zeros), v)
        d = soft(lambda: sp.simplify(sp.diff(f, v)))
        if d is not None:
            res.pod('Производная', MMLraw(row(mi("y′"), mo('='), mathml(d))), plain=plain(d))






def do_expression(res, q):
    e = parse(q)
    if isinstance(e, sp.MatrixBase):
        return matrix_pods(res, e)
    if isinstance(e, (bool, sp.logic.boolalg.BooleanAtom)):
        res.pod('Результат', TXT('Истина' if bool(e) else 'Ложь'))
        return
    if isinstance(e, (tuple, list)):
        res.pod('Результат', *[MML(sp.sympify(v)) for v in e])
        return
    if e.has(sp.zoo) or e.has(sp.nan):
        raise UserError('Выражение не определено (например, деление на ноль).')
    syms = e.free_symbols
    inp = soft(lambda: parse(q, evaluate=False), 3) if not syms else None
    res.expr('Ввод', inp if inp is not None else e)
    if not syms:
        return number_pods(res, e)
    shown = [e]

    def add(title, val):
        if val is not None and all(val != s for s in shown):
            res.expr(title, val)
            shown.append(val)

    v = single_var(e)
    roots = None
    if v is not None:
        roots = soft(lambda: sp.solveset(e, v, sp.S.Reals))
        pts = list(roots) if isinstance(roots, sp.FiniteSet) and len(roots) <= 10 else []
        a, b = range_for(pts)
        res.pod('График', soft(lambda: plot_data([e], v, a, b)))
    add('Упрощённая форма', soft(lambda: sp.simplify(e)))
    add('Разложение на множители', soft(lambda: sp.factor(e)))
    add('Раскрытие скобок', soft(lambda: sp.expand(e)))
    if v is not None:
        if isinstance(roots, sp.FiniteSet) and 0 < len(roots) <= 10:
            roots_pod(res, 'Корни (где выражение равно 0)', list(roots), v)
        elif roots == sp.S.EmptySet:
            res.pod('Корни', TXT('Действительных корней нет.'))
        d = soft(lambda: sp.diff(e, v))
        if d is not None:
            ds = soft(lambda: sp.simplify(d))
            if ds is not None and sp.count_ops(ds) < sp.count_ops(d):
                d = ds
            res.pod('Производная', MMLraw(eq_mml(sp.Derivative(e, v), d)), plain=plain(d))
        F = soft(lambda: sp.integrate(e, v))
        if F is not None and not F.has(sp.Integral):
            res.pod('Первообразная',
                    MMLraw(row(eq_mml(sp.Integral(e, v), F), mo('+'), mi('C'))),
                    plain=plain(F) + ' + C')
    else:
        blocks, plains = [], []
        for s in sorted(syms, key=lambda s: natkey(s.name))[:4]:
            d = soft(lambda s=s: sp.simplify(sp.diff(e, s)))
            if d is not None:
                blocks.append(MMLraw(eq_mml(sp.Derivative(e, s), d)))
                plains.append('∂/∂%s = %s' % (s, plain(d)))
        res.pod('Частные производные', *blocks, plain='; '.join(plains))


def periodic_decimal(p, q, max_digits=60):
    sign = '-' if p * q < 0 else ''
    p, q = abs(p), abs(q)
    whole, rem = divmod(p, q)
    digits, seen = [], {}
    while rem and rem not in seen and len(digits) < max_digits:
        seen[rem] = len(digits)
        rem *= 10
        digits.append(str(rem // q))
        rem %= q
    if not rem:
        frac = ''.join(digits)
        return sign + str(whole) + ('.' + frac if frac else '')
    if rem in seen:
        i = seen[rem]
        return '%s%d.%s(%s)' % (sign, whole, ''.join(digits[:i]), ''.join(digits[i:]))
    return sign + str(whole) + '.' + ''.join(digits) + '…'


def number_pods(res, e):
    val = soft(lambda: sp.nsimplify(sp.simplify(e), rational=False)
               if not e.is_Rational else e)
    if val is None:
        val = e
    if val.is_Integer:
        nint = int(val)
        res.pod('Результат', MMLraw(mn(nint)), plain=str(nint))
        if abs(nint) > 1:
            int_factor_pods(res, nint)
        if abs(nint) < 10 ** 30:
            res.pod('В других системах счисления', TABLE(
                ['Основание', 'Запись'],
                [['2', format(nint, 'b')], ['8', format(nint, 'o')],
                 ['16', format(nint, 'X')]]))
        if len(str(abs(nint))) > 15:
            res.pod('Количество цифр', TXT(str(len(str(abs(nint))))))
        return
    if val.is_Rational:
        p, q = val.p, val.q
        res.pod('Результат', MMLraw(mathml(val)), plain='%d/%d' % (p, q))
        res.pod('Десятичная запись', TXT(periodic_decimal(p, q)),
                plain=periodic_decimal(p, q))
        if abs(p) > q:
            w = int(p / q)
            r = abs(p - w * q)
            res.pod('Смешанное число', MMLraw(row(mn(w), '<mfrac><mn>%d</mn><mn>%d</mn></mfrac>' % (r, q))),
                    plain='%d %d/%d' % (w, r, q))
        return
    if val.is_number and val.is_real is False:
        alg = soft(lambda: sp.expand_complex(val)) or val
        res.expr('Результат', alg)
        a = approx_str(alg)
        if a:
            res.pod('Приближённое значение', TXT(a), plain=a)
        res.pod('Модуль', MMLraw(with_approx(sp.Abs(sp.Symbol('z')), sp.simplify(sp.Abs(alg)))))
        res.pod('Аргумент', MMLraw(with_approx(sp.Function('arg')(sp.Symbol('z')),
                                               sp.simplify(sp.arg(alg)))))
        return
    if val != e or not val.is_Atom or val.is_NumberSymbol:
        res.expr('Точная форма', val)
    a = soft(lambda: sp.N(val, 25))
    if a is not None:
        res.pod('Приближённое значение', TXT(str(a)), plain=str(a))






_LT = [('<->', 'EQ'), ('<=>', 'EQ'), ('↔', 'EQ'), ('⇔', 'EQ'), ('≡', 'EQ'), ('==', 'EQ'),
       ('->', 'IMP'), ('=>', 'IMP'), ('→', 'IMP'), ('⇒', 'IMP'),
       ('&&', 'AND'), ('||', 'OR'), ('&', 'AND'), ('∧', 'AND'), ('·', 'AND'), ('*', 'AND'),
       ('|', 'OR'), ('∨', 'OR'), ('⊕', 'XOR'), ('^', 'XOR'), ('↑', 'NAND'), ('↓', 'NOR'),
       ('¬', 'NOT'), ('~', 'NOT'), ('!', 'NOT'), ('(', 'LP'), (')', 'RP')]
_LW = {'и': 'AND', 'and': 'AND', 'или': 'OR', 'or': 'OR', 'не': 'NOT', 'not': 'NOT',
       'xor': 'XOR', 'nand': 'NAND', 'nor': 'NOR'}
_LSYM = {'AND': '∧', 'OR': '∨', 'XOR': '⊕', 'NAND': '↑', 'NOR': '↓', 'IMP': '→', 'EQ': '↔'}
_IDENT = re.compile(r'[A-Za-zА-Яа-яЁё_][\wА-Яа-яЁё]*|[01]')


def ltokens(s):
    i, out = 0, []
    while i < len(s):
        if s[i].isspace():
            i += 1
            continue
        for sym, kind in _LT:
            if s.startswith(sym, i):
                out.append((kind, sym))
                i += len(sym)
                break
        else:
            m = _IDENT.match(s, i)
            if not m:
                raise UserError('Непонятный символ «%s» в логическом выражении.' % s[i])
            w = m.group()
            i = m.end()
            low = w.lower()
            if low in _LW:
                out.append((_LW[low], w))
            elif w in ('0', '1'):
                out.append(('CONST', w))
            else:
                out.append(('VAR', w))
    return out


class LogicParser:
    """Приоритет: ¬ > ∧,↑ > ∨,⊕,↓ > → > ↔. Возвращает (sympy, текст)."""

    def __init__(self, text):
        self.t = ltokens(text)
        self.i = 0
        self.vars = {}

    def peek(self):
        return self.t[self.i][0] if self.i < len(self.t) else None

    def parse(self):
        if not self.t:
            raise UserError('Пустое логическое выражение.')
        e = self.eq()
        if self.i != len(self.t):
            raise UserError('Ошибка в логическом выражении возле «%s».' % self.t[self.i][1])
        return e

    def eq(self):
        a, s = self.imp()
        while self.peek() == 'EQ':
            self.i += 1
            b, sb = self.imp()
            a, s = sp.Equivalent(a, b), '%s ↔ %s' % (s, sb)
        return a, s

    def imp(self):
        a, s = self.orr()
        if self.peek() == 'IMP':
            self.i += 1
            b, sb = self.imp()
            return sp.Implies(a, b), '%s → %s' % (s, sb)
        return a, s

    def orr(self):
        a, s = self.andd()
        while self.peek() in ('OR', 'XOR', 'NOR'):
            k = self.peek()
            self.i += 1
            b, sb = self.andd()
            a = {'OR': sp.Or, 'XOR': sp.Xor, 'NOR': sp.Nor}[k](a, b)
            s = '%s %s %s' % (s, _LSYM[k], sb)
        return a, s

    def andd(self):
        a, s = self.unary()
        while self.peek() in ('AND', 'NAND'):
            k = self.peek()
            self.i += 1
            b, sb = self.unary()
            a = sp.And(a, b) if k == 'AND' else sp.Nand(a, b)
            s = '%s %s %s' % (s, _LSYM[k], sb)
        return a, s

    def unary(self):
        k = self.peek()
        if k == 'NOT':
            self.i += 1
            a, s = self.unary()
            return sp.Not(a), '¬' + s
        if k == 'LP':
            self.i += 1
            a, s = self.eq()
            if self.peek() != 'RP':
                raise UserError('Не хватает закрывающей скобки.')
            self.i += 1
            return a, '(' + s + ')'
        if k == 'VAR':
            name = self.t[self.i][1]
            self.i += 1
            sym = self.vars.setdefault(name, sp.Symbol(name))
            return sym, name
        if k == 'CONST':
            c = self.t[self.i][1]
            self.i += 1
            return (sp.true if c == '1' else sp.false), c
        raise UserError('Ошибка в логическом выражении: ожидалась переменная или скобка.')


def has_logic(s):
    if re.search(r'[∧∨¬→↔⊕↑↓⇒⇔]', s):
        return True
    if re.search(r'<->|<=>|->|(?<![<>=!])=>|&|\|\||~|\s\|\s|!\s*[A-Za-z(]', s):
        return True
    if re.search(r'(?:^|[\s(])(и|или|не|and|or|not|xor)(?=[\s(]|$)', s, re.I):
        return True
    return False


def lit(name, val, neg_style='¬'):
    return name if val else neg_style + name


def lform(e):
    """Текстовая запись булевой формулы SymPy."""
    if e is sp.true or e == sp.true:
        return '1'
    if e is sp.false or e == sp.false:
        return '0'
    if isinstance(e, sp.Symbol):
        return e.name
    if isinstance(e, sp.Not):
        a = e.args[0]
        inner = lform(a)
        return '¬' + (inner if isinstance(a, sp.Symbol) else '(' + inner + ')')
    key = lambda a: natkey(str(a).replace('~', ''))
    if isinstance(e, sp.And):
        parts = [lform(a) if not isinstance(a, (sp.Or, sp.Xor)) else '(' + lform(a) + ')'
                 for a in sorted(e.args, key=key)]
        return ' ∧ '.join(parts)
    if isinstance(e, sp.Or):
        return ' ∨ '.join('(' + lform(a) + ')' if isinstance(a, sp.And) else lform(a)
                          for a in sorted(e.args, key=key))
    return str(e)


def do_logic(res, text):
    lp = LogicParser(text)
    e, shown = lp.parse()
    vars_ = sorted(lp.vars.values(), key=lambda s: natkey(s.name))
    nv = len(vars_)
    res.pod('Формула', FORM(shown), plain=shown)
    if nv > 8:
        raise UserError('Слишком много переменных (%d). Поддерживается до 8.' % nv)
    total = 2 ** nv
    vals = []
    for mask in range(total):
        bits = [(mask >> (nv - 1 - j)) & 1 for j in range(nv)]
        sub = {v: (sp.true if b else sp.false) for v, b in zip(vars_, bits)}
        r = e.xreplace(sub) if nv else e
        vals.append(1 if r == sp.true else 0)
    names = [v.name for v in vars_]
    if nv == 0:
        res.pod('Значение', TXT(str(vals[0])))
        return
    if nv <= 6:
        rows = []
        for mask in range(total):
            bits = [(mask >> (nv - 1 - j)) & 1 for j in range(nv)]
            rows.append(bits + [vals[mask]])
        res.pod('Таблица истинности', TABLE(names + ['f'], rows, hl=nv),
                plain='\n'.join(' '.join(map(str, r)) for r in rows))
    vec = ''.join(map(str, vals))
    vec_g = ' '.join(vec[i:i + 4] for i in range(0, len(vec), 4))
    res.pod('Вектор значений', FORM('f = (%s)' % vec_g), plain=vec)
    ones = sum(vals)
    if ones == total:
        kind = 'Тождественно истинная формула (тавтология).'
    elif ones == 0:
        kind = 'Тождественно ложная формула (противоречие).'
    else:
        kind = 'Выполнимая формула: истинна на %d из %d наборов.' % (ones, total)
    res.pod('Свойства', TXT(kind))


    def bits_of(mask):
        return [(mask >> (nv - 1 - j)) & 1 for j in range(nv)]

    if ones == 0:
        sdnf = 'не существует (функция тождественно равна 0)'
    else:
        terms = []
        for mask in range(total):
            if vals[mask]:
                b = bits_of(mask)
                terms.append(' ∧ '.join(lit(nm, bv) for nm, bv in zip(names, b)))
        sdnf = ' ∨ '.join('(' + t + ')' if nv > 1 and len(terms) > 1 else t for t in terms)
    if ones == total:
        sknf = 'не существует (функция тождественно равна 1)'
    else:
        terms = []
        for mask in range(total):
            if not vals[mask]:
                b = bits_of(mask)
                terms.append(' ∨ '.join(lit(nm, not bv) for nm, bv in zip(names, b)))
        sknf = ' ∧ '.join('(' + t + ')' if nv > 1 and len(terms) > 1 else t for t in terms)
    res.pod('СДНФ', FORM(sdnf), plain=sdnf)
    res.pod('СКНФ', FORM(sknf), plain=sknf)

    minterms = [bits_of(m) for m in range(total) if vals[m]]
    if 0 < ones < total:
        dnf = soft(lambda: sp.SOPform(vars_, minterms))
        cnf = soft(lambda: sp.POSform(vars_, minterms))
        if dnf is not None:
            res.pod('Минимальная ДНФ', FORM(lform(dnf)), plain=lform(dnf))
        if cnf is not None:
            res.pod('Минимальная КНФ', FORM(lform(cnf)), plain=lform(cnf))


    a = vals[:]
    for i in range(nv):
        step = 1 << i
        for m in range(total):
            if m & step:
                a[m] ^= a[m ^ step]
    monos = [m for m in range(total) if a[m]]
    monos.sort(key=lambda m: (bin(m).count('1'), [-(m >> (nv - 1 - j) & 1) for j in range(nv)]))
    terms = []
    for m in monos:
        if m == 0:
            terms.append('1')
        else:
            terms.append(''.join(nm for j, nm in enumerate(names) if (m >> (nv - 1 - j)) & 1)
                         if all(len(nm) == 1 for nm in names) else
                         '·'.join(nm for j, nm in enumerate(names) if (m >> (nv - 1 - j)) & 1))
    zh = ' ⊕ '.join(terms) if terms else '0'
    res.pod('Полином Жегалкина', FORM(zh), plain=zh)


    t0 = vals[0] == 0
    t1 = vals[-1] == 1
    s_ = all(vals[i] != vals[total - 1 - i] for i in range(total))
    m_ = all(vals[i] <= vals[j] for i in range(total) for j in range(total) if i & j == i)
    l_ = all(bin(m).count('1') <= 1 for m in monos)
    yes = lambda b: 'да' if b else 'нет'
    res.pod('Классы Поста', TABLE(
        ['Класс', 'Принадлежит'],
        [['T₀ — сохраняет 0', yes(t0)], ['T₁ — сохраняет 1', yes(t1)],
         ['S — самодвойственная', yes(s_)], ['M — монотонная', yes(m_)],
         ['L — линейная', yes(l_)]]))
    if not any([t0, t1, s_, m_, l_]):
        res.pod('Вывод', TXT('Функция не входит ни в один класс Поста, поэтому '
                             'сама по себе образует полную систему (как штрих Шеффера).'))






def _sub_sup(base, sub_, sup_):
    return '<msubsup>%s<mn>%s</mn><mn>%s</mn></msubsup>' % (base, sub_, sup_)


def do_combinatorics(res, kind, rep, body):
    nums = ints(body)
    kind = kind.lower()
    if kind.startswith('перестанов'):
        if rep:
            if len(nums) < 1 or any(v < 0 for v in nums):
                raise UserError('Пример: перестановки с повторениями 2 3 1')
            tot = sum(nums)
            val = sp.factorial(tot) / sp.prod([sp.factorial(v) for v in nums])
            frac = '<mfrac><mrow><mn>%d</mn><mo>!</mo></mrow><mrow>%s</mrow></mfrac>' % (
                tot, mo('·').join('<mn>%d</mn><mo>!</mo>' % v for v in nums))
            res.pod('Перестановки с повторениями',
                    MMLraw(row('<msub><mi>P</mi><mrow>%s</mrow></msub>' % mo(',').join(mn(v) for v in nums),
                               mo('='), frac, mo('='), mn(val))), plain=str(val))
            return
        if not nums:
            raise UserError('Пример: перестановки 5')
        nn = nums[0]
        val = sp.factorial(nn)
        res.pod('Перестановки', MMLraw(row('<msub><mi>P</mi>%s</msub>' % mn(nn), mo('='),
                                           mn(nn), mo('!'), mo('='), mn(val))), plain=str(val))
        return
    if len(nums) < 2:
        raise UserError('Нужно два числа, например: сочетания из 10 по 3')
    nn, k = nums[0], nums[1]
    if nn < 0 or k < 0:
        raise UserError('Числа должны быть неотрицательными.')
    if kind.startswith('сочетан'):
        if rep:
            val = sp.binomial(nn + k - 1, k)
            res.pod('Сочетания с повторениями', MMLraw(row(
                _sub_sup('<mover><mi>C</mi><mo>‾</mo></mover>', nn, k), mo('='),
                _sub_sup('<mi>C</mi>', nn + k - 1, k), mo('='), mn(val))), plain=str(val))
            res.pod('Формула', TXT('C̄(n, k) = C(n + k − 1, k) — выбор k элементов из n типов, '
                                   'порядок не важен, повторы разрешены.'))
        else:
            val = sp.binomial(nn, k)
            res.pod('Число сочетаний', MMLraw(row(
                _sub_sup('<mi>C</mi>', nn, k), mo('='),
                '<mfrac><mrow><mn>%d</mn><mo>!</mo></mrow><mrow><mn>%d</mn><mo>!</mo><mo>·</mo>'
                '<mn>%d</mn><mo>!</mo></mrow></mfrac>' % (nn, k, max(nn - k, 0)),
                mo('='), mn(val))), plain=str(val))
            if k > nn:
                res.pod('Примечание', TXT('k > n, поэтому сочетаний нет.'))
            elif nn <= 20:
                res.pod('Строка треугольника Паскаля (n = %d)' % nn,
                        TXT(' '.join(str(sp.binomial(nn, i)) for i in range(nn + 1))))
    else:
        if rep:
            val = sp.Integer(nn) ** k
            res.pod('Размещения с повторениями', MMLraw(row(
                _sub_sup('<mover><mi>A</mi><mo>‾</mo></mover>', nn, k), mo('='),
                '<msup><mn>%d</mn><mn>%d</mn></msup>' % (nn, k), mo('='), mn(val))), plain=str(val))
        else:
            val = sp.ff(nn, k)
            res.pod('Число размещений', MMLraw(row(
                _sub_sup('<mi>A</mi>', nn, k), mo('='),
                '<mfrac><mrow><mn>%d</mn><mo>!</mo></mrow><mrow><mo>(</mo><mn>%d</mn><mo>−</mo>'
                '<mn>%d</mn><mo>)</mo><mo>!</mo></mrow></mfrac>' % (nn, nn, k),
                mo('='), mn(val))), plain=str(val))


def do_factorial(res, body):
    nums = ints(body)
    if not nums or nums[0] < 0:
        raise UserError('Пример: факториал 20')
    nn = nums[0]
    if nn > 5000:
        raise UserError('Слишком большое число (до 5000).')
    val = sp.factorial(nn)
    res.pod('Факториал', MMLraw(row(mn(nn), mo('!'), mo('='), mn(val))), plain=str(val))
    if nn > 20:
        res.pod('Количество цифр', TXT(str(len(str(val)))))


def ext_gcd(a, b):
    """Расширенный алгоритм Евклида: (g, u, v, шаги), g = u·a + v·b."""
    steps = []
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        q = old_r // r
        steps.append('%d = %d · %d + %d' % (old_r, q, r, old_r - q * r))
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t, steps


def do_gcd_lcm(res, kind, body):
    nums = [abs(v) for v in ints(body)]
    if len(nums) < 2:
        raise UserError('Нужно хотя бы два целых числа, например: нод 252 105')
    kind = kind.lower()
    g = sp.igcd(*nums)
    l = sp.ilcm(*nums)
    args = ', '.join(map(str, nums))
    if kind in ('нод', 'gcd'):
        res.pod('НОД', MMLraw(row(mi('НОД'), mo('('), mt(args), mo(')'), mo('='), mn(g))),
                plain=str(g))
        res.pod('НОК', TXT('НОК(%s) = %d' % (args, l)), plain=str(l))
    else:
        res.pod('НОК', MMLraw(row(mi('НОК'), mo('('), mt(args), mo(')'), mo('='), mn(l))),
                plain=str(l))
        res.pod('НОД', TXT('НОД(%s) = %d' % (args, g)), plain=str(g))
    if len(nums) == 2 and min(nums) > 0:
        a, b = max(nums), min(nums)
        gg, u, v, steps = ext_gcd(a, b)
        res.pod('Алгоритм Евклида', *[FORM(s) for s in steps], plain='\n'.join(steps))
        res.pod('Соотношение Безу',
                FORM('%d = %d · %d %s %d · %d' % (gg, u, a, '+' if v >= 0 else '−', abs(v), b)))
    for nint in nums[:3]:
        if nint > 1:
            int_factor_pods(res, nint)


def do_prime(res, body):
    nums = ints(body)
    if not nums:
        raise UserError('Пример: простое ли 97')
    nint = nums[0]
    if nint < 2:
        res.pod('Ответ', TXT('Нет. Простыми называют натуральные числа больше 1.'))
        return
    pr = sp.isprime(nint)
    res.pod('Ответ', TXT('Да, %d — простое число.' % nint if pr else 'Нет, %d — составное число.' % nint))
    if not pr:
        int_factor_pods(res, nint)
    res.pod('Соседние простые', TXT('Предыдущее: %s, следующее: %d' % (
        sp.prevprime(nint) if nint > 2 else '—', sp.nextprime(nint))))


def do_primes_upto(res, body):
    nums = ints(body)
    if not nums:
        raise UserError('Пример: простые до 100')
    nn = nums[0]
    if nn > 100000:
        raise UserError('Слишком большое число (до 100 000).')
    ps = list(sp.primerange(2, nn + 1))
    res.pod('Количество простых чисел ≤ %d' % nn, TXT(str(len(ps))))
    shown = ps if len(ps) <= 500 else ps[:500]
    res.pod('Простые числа', TXT(', '.join(map(str, shown)) + (' …' if len(ps) > 500 else '')),
            plain=', '.join(map(str, ps)))


def do_divisors(res, body):
    nums = ints(body)
    if not nums or nums[0] == 0:
        raise UserError('Пример: делители 360')
    nn = abs(nums[0])
    ds = soft(lambda: sp.divisors(nn), TIME_LONG)
    if ds is None:
        raise UserError('Не удалось найти делители за отведённое время.')
    res.pod('Делители числа %d' % nn, TXT(', '.join(map(str, ds))), plain=', '.join(map(str, ds)))
    res.pod('Количество и сумма', TXT('τ(%d) = %d,  σ(%d) = %d' % (nn, len(ds), nn, sum(ds))))
    int_factor_pods(res, nn)


def do_totient(res, body):
    nums = ints(body)
    if not nums or nums[0] < 1:
        raise UserError('Пример: функция эйлера 36')
    nn = nums[0]
    phi = sp.totient(nn)
    fac = sp.factorint(nn)
    res.pod('Функция Эйлера', MMLraw(row(mi('φ'), mo('('), mn(nn), mo(')'), mo('='), mn(phi))),
            plain=str(phi))
    if fac:
        f = ' · '.join('(1 − 1/%d)' % p for p in sorted(fac))
        res.pod('Формула', FORM('φ(%d) = %d · %s = %d' % (nn, nn, f, phi)))


def do_mod_inverse(res, a, m):
    if m < 2:
        raise UserError('Модуль должен быть больше 1.')
    g = math.gcd(a, m)
    if g != 1:
        res.pod('Ответ', TXT('Обратного элемента нет: НОД(%d, %d) = %d ≠ 1.' % (a, m, g)))
        return
    inv = pow(a, -1, m)
    res.pod('Обратный элемент',
            MMLraw(row('<msup><mn>%d</mn><mrow><mo>−</mo><mn>1</mn></mrow></msup>' % a,
                       mo('≡'), mn(inv), mo('('), mi('mod'), SP, mn(m), mo(')'))),
            plain=str(inv))
    res.pod('Проверка', FORM('%d · %d = %d ≡ 1 (mod %d)' % (a, inv, a * inv, m)))


_BASE_WORDS = {'двоичн': 2, 'троичн': 3, 'четверичн': 4, 'восьмеричн': 8,
               'десятичн': 10, 'шестнадцатеричн': 16}
_DIG = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ'


def _base(w):
    w = w.lower()
    m = re.match(r'(\d+)', w)
    if m:
        return int(m.group(1))
    for stem, b in _BASE_WORDS.items():
        if w.startswith(stem):
            return b
    raise UserError('Не понял систему счисления «%s».' % w)


def to_base(nint, b):
    if nint == 0:
        return '0'
    sign = '-' if nint < 0 else ''
    nint = abs(nint)
    out = ''
    while nint:
        nint, r = divmod(nint, b)
        out = _DIG[r] + out
    return sign + out


def do_base(res, body):
    m = re.match(r'^(?:число\s+)?(?P<num>-?[0-9A-Za-z]+)\s*(?:из\s+(?P<frm>\S+)(?:\s+системы)?\s+)?'
                 r'в\s+(?P<to>\S+)', body.strip(), re.I)
    if not m:
        raise UserError('Пример: переведи 255 в 2  или  переведи FF из 16 в 10')
    frm = _base(m.group('frm')) if m.group('frm') else 10
    to = _base(m.group('to'))
    if not (2 <= frm <= 36 and 2 <= to <= 36):
        raise UserError('Основание должно быть от 2 до 36.')
    try:
        nint = int(m.group('num'), frm)
    except ValueError:
        raise UserError('Число «%s» не записано в %d-ичной системе.' % (m.group('num'), frm))
    out = to_base(nint, to)
    res.pod('Результат', MMLraw(row('<msub><mn>%s</mn><mn>%d</mn></msub>' % (m.group('num').upper(), frm),
                                    mo('='), '<msub><mn>%s</mn><mn>%d</mn></msub>' % (out, to))),
            plain=out)
    if to != 10 and frm != 10:
        res.pod('В десятичной системе', TXT(str(nint)))
    if to != 10 and abs(nint) < 10 ** 6 and nint > 0:
        steps, v = [], nint
        while v:
            steps.append('%d = %d · %d + %s' % (v, v // to, to, _DIG[v % to]))
            v //= to
        res.pod('Деление с остатком', *[FORM(s) for s in steps],
                TXT('Остатки, прочитанные снизу вверх, дают запись числа.'))


_CONG_RE = re.compile(r'^(?P<l>.+?)≡(?P<r>.+?)\(?\s*(?:mod|по\s+модулю)\s*(?P<m>\d+)\s*\)?\s*$', re.I)


def do_congruence(res, body):
    items = []
    for p in split_top(body, ',;'):
        m = _CONG_RE.match(p.strip())
        if not m:
            raise UserError('Не понял сравнение «%s». Пример: 3x ≡ 2 (mod 7)' % p.strip())
        l, r, mod = parse(m.group('l')), parse(m.group('r')), int(m.group('m'))
        if mod < 1:
            raise UserError('Модуль должен быть натуральным числом.')
        items.append((l, r, mod))
    syms = set()
    for l, r, _ in items:
        syms |= (l - r).free_symbols
    if len(syms) != 1:
        raise UserError('Нужна ровно одна неизвестная, например x.')
    v = next(iter(syms))
    lines = [row(mathml(l), mo('≡'), mathml(r), mo('('), mi('mod'), SP, mn(mod), mo(')'))
             for l, r, mod in items]
    if len(lines) == 1:
        res.pod('Сравнение', MMLraw(lines[0]))
    else:
        table = '<mtable columnalign="left">' + ''.join(
            '<mtr><mtd>%s</mtd></mtr>' % ln for ln in lines) + '</mtable>'
        res.pod('Система сравнений', MMLraw(row(mo('{'), table)))
    M_ = 1
    for _, _, mod in items:
        M_ = M_ * mod // math.gcd(M_, mod)
    sols = None
    if M_ <= 2_000_000:
        polys = []
        for l, r, mod in items:
            try:
                pl = sp.Poly(l - r, v)
                if not all(c.is_Integer for c in pl.all_coeffs()):
                    raise ValueError
                polys.append(([int(c) for c in pl.all_coeffs()], mod))
            except Exception:
                raise UserError('Поддерживаются сравнения с целыми коэффициентами.')

        def ok(xv):
            for coeffs, mod in polys:
                acc = 0
                for c in coeffs:
                    acc = (acc * xv + c) % mod
                if acc:
                    return False
            return True
        sols = main_calc(lambda: [xv for xv in range(M_) if ok(xv)])
    else:
        pairs = []
        for l, r, mod in items:
            pl = sp.Poly(l - r, v)
            if pl.degree() != 1:
                raise UserError('Модуль слишком велик для перебора; поддерживаются только линейные сравнения.')
            a_, b_ = [int(c) for c in pl.all_coeffs()]
            if math.gcd(a_, mod) != 1:
                raise UserError('Коэффициент при %s не взаимно прост с модулем %d.' % (v, mod))
            pairs.append(((-b_) * pow(a_, -1, mod) % mod, mod))
        crt = solve_congruence(*pairs)
        if crt is None:
            res.pod('Решение', TXT('Решений нет.'))
            return
        sols, M_ = [int(crt[0])], int(crt[1])
    if not sols:
        res.pod('Решение', TXT('Решений нет.'))
        return
    period = M_
    sset = set(sols)
    for d in sp.divisors(M_):
        if all((s + d) % M_ in sset for s in sols):
            period = d
            break
    reduced = sorted({s % period for s in sols})
    res.pod('Решение', MMLraw(row(mi(v.name), mo('≡'), mt(', '.join(map(str, reduced))),
                                  mo('('), mi('mod'), SP, mn(period), mo(')'))),
            plain='%s ≡ %s (mod %d)' % (v, ', '.join(map(str, reduced)), period))
    if len(reduced) == 1:
        res.pod('Общий вид', FORM('%s = %d + %d·k,  k ∈ ℤ' % (v, reduced[0], period)))
    if len(items) > 1 and len(reduced) == 1:
        res.pod('Метод', TXT('Китайская теорема об остатках.'))






_REC_RE = re.compile(r'(?<![A-Za-z])([A-Za-z])\s*\(\s*n\s*[-+]\s*\d+\s*\)')


def is_recurrence(s):
    return bool(_REC_RE.search(s))


def do_recurrence(res, body):
    m = _REC_RE.search(body)
    if not m:
        raise UserError('Пример: a(n) = a(n-1) + 2a(n-2), a(0) = 1, a(1) = 2')
    name = m.group(1)
    f = sp.Function(name)
    nn = sp.Symbol('n', integer=True)
    loc = {name: f, 'n': nn}
    main_eq, init = None, {}
    for p in split_top(body, ',;'):
        if '=' not in p:
            raise UserError('Каждая часть должна быть равенством: «%s».' % p)
        l, r = p.split('=', 1)
        L_, R_ = parse(l, local=loc), parse(r, local=loc)
        if L_.has(nn) or R_.has(nn):
            main_eq = sp.Eq(L_, R_, evaluate=False)
        else:
            init[L_] = R_
    if main_eq is None:
        raise UserError('Не найдено само рекуррентное соотношение (с n).')
    rel = main_eq.lhs - main_eq.rhs
    res.pod('Рекуррентное соотношение', MMLraw(eq_mml(main_eq.lhs, main_eq.rhs)),
            *[MMLraw(eq_mml(k, v)) for k, v in init.items()],
            plain=plain(main_eq.lhs) + ' = ' + plain(main_eq.rhs))
    sol = soft(lambda: sp.rsolve(rel, f(nn), init or None), TIME_LONG)
    if sol is not None:
        ss = soft(lambda: sp.simplify(sol))
        if ss is not None and sp.count_ops(ss) <= sp.count_ops(sol):
            sol = ss
        res.pod('Формула общего члена', MMLraw(eq_mml(f(nn), sol)), plain=plain(sol))
    else:
        res.pod('Формула общего члена', TXT('Не удалось найти формулу в замкнутом виде.'))

    apps = [a for a in rel.atoms(sp.Function) if a.func == f]
    shifts = []
    for a in apps:
        d = sp.simplify(a.args[0] - nn)
        if not d.is_Integer:
            return
        shifts.append(int(d))
    if not shifts or not init:
        return
    kmax = max(shifts)
    shifted = rel.subs(nn, nn - kmax)
    solved = soft(lambda: sp.solve(shifted, f(nn)))
    if not solved:
        return
    g = solved[0]
    known = {}
    for k, v in init.items():
        if k.func == f and k.args[0].is_Integer:
            known[int(k.args[0])] = v
    if not known:
        return
    idx = max(known) + 1
    while len(known) < 12:
        val = g.subs(nn, idx)
        val = val.subs({f(i): known[i] for i in known})
        if val.has(f):
            break
        known[idx] = sp.simplify(val)
        idx += 1
    terms = [known[i] for i in sorted(known)]
    res.pod('Первые члены', TXT(', '.join('%s(%d) = %s' % (name, i, plain(known[i]))
                                            for i in sorted(known))),
            plain=', '.join(plain(t) for t in terms))
    if all(t.is_real for t in terms):
        res.pod('График первых членов', {'t': 'bars', 'labels': [str(i) for i in sorted(known)],
                                         'values': [float(known[i]) for i in sorted(known)]})






def parse_matrix_input(body):
    s = body.strip().replace('{', '[').replace('}', ']')
    if '[' in s:
        s2 = re.sub(r'\[\s*\[.*?\]\s*\]', lambda m: 'Matrix(' + m.group(0) + ')', s)
        s2 = re.sub(r'\bdet\b', 'det', s2)
        return parse(s2, simple=True, local={'Matrix': sp.Matrix, 'det': lambda A: A.det(),
                                             'inv': lambda A: A.inv(), 'rank': lambda A: A.rank(),
                                             'T': lambda A: A.T})
    rows = [r for r in re.split(r'[;\n]', s) if r.strip()]
    data = [[parse(c) for c in re.split(r'[\s,]+', r.strip()) if c] for r in rows]
    if len({len(r) for r in data}) != 1:
        raise UserError('Строки матрицы должны быть одинаковой длины.')
    return sp.Matrix(data)


def do_matrix(res, body):
    e = parse_matrix_input(body)
    if isinstance(e, sp.MatrixBase):
        return matrix_pods(res, e)
    res.expr('Результат', e)
    if needs_approx(e):
        res.pod('Приближённо', TXT(approx_str(e)))


def matrix_pods(res, A):
    A = sp.Matrix(A)
    r, c = A.shape
    res.pod('Матрица', MMLraw(row(mi('A'), mo('='), mathml(A))), plain=str(A.tolist()))
    res.pod('Размер', TXT('%d × %d' % (r, c)))
    rank = soft(A.rank)
    if rank is not None:
        res.pod('Ранг', MMLraw(row(mi('rank'), SP, mi('A'), mo('='), mn(rank))), plain=str(rank))
    if r == c:
        det = soft(lambda: sp.simplify(A.det()), TIME_LONG)
        if det is not None:
            res.pod('Определитель', MMLraw(row(mi('det'), SP, mi('A'), mo('='), mathml(det))),
                    plain=plain(det))
        res.pod('След', MMLraw(row(mi('tr'), SP, mi('A'), mo('='), mathml(A.trace()))),
                plain=plain(A.trace()))
        if det is not None and det != 0:
            inv = soft(lambda: sp.simplify(A.inv()), TIME_LONG)
            if inv is not None:
                res.pod('Обратная матрица',
                        MMLraw(row('<msup><mi>A</mi><mrow><mo>−</mo><mn>1</mn></mrow></msup>',
                                   mo('='), mathml(inv))), plain=str(inv.tolist()))
        elif det == 0:
            res.pod('Обратная матрица', TXT('Матрица вырожденная (det A = 0), обратной не существует.'))
    res.pod('Транспонированная', MMLraw(row('<msup><mi>A</mi><mi>T</mi></msup>', mo('='),
                                            mathml(A.T))), plain=str(A.T.tolist()))
    if r == c and r <= 5:
        lam = sp.Symbol('λ')
        cp = soft(lambda: sp.factor(A.charpoly(lam).as_expr()))
        if cp is not None:
            res.pod('Характеристический многочлен', MMLraw(row(mi('det'), mo('('), mi('A'), mo('−'),
                                                               mi('λ'), mi('E'), mo(')'), mo('='), mathml(cp))),
                    plain=plain(cp))
        ev = soft(A.eigenvals, TIME_LONG)
        if ev:
            blocks = []
            for val, mult in _ordered_items(ev):
                s = with_approx(lam, val)
                if mult > 1:
                    s = row(s, mt('  (кратность %d)' % mult))
                blocks.append(MMLraw(s))
            res.pod('Собственные значения', *blocks,
                    plain='; '.join(num_plain(v) for v, _ in _ordered_items(ev)))
        if r <= 3:
            vecs = soft(A.eigenvects, TIME_SHORT)
            if vecs:
                blocks = []
                for val, mult, vs in vecs:
                    for vec in vs:
                        blocks.append(MMLraw(row(mi('λ'), mo('='), mathml(val), mo(':'),
                                                 mo('&nbsp;'), mathml(vec.T))))
                res.pod('Собственные векторы', *blocks)
    if r != c or rank != r:
        rref = soft(lambda: A.rref()[0])
        if rref is not None:
            res.pod('Ступенчатый вид (метод Гаусса)', MML(rref), plain=str(rref.tolist()))


def _ordered_items(d):
    keys = _ordered(list(d.keys()))
    return [(k, d[k]) for k in keys]






def fmt_num(v):
    v = sp.nsimplify(v) if not isinstance(v, sp.Basic) else v
    if v.is_Integer:
        return str(v)
    if v.is_Rational:
        d = periodic_decimal(v.p, v.q, 12)
        return d if len(d) <= 14 else '%s ≈ %.6g' % (v, float(v))
    return '%s ≈ %.6g' % (plain(v), float(v))


def do_stats(res, body):
    data = body
    if ';' in data:
        data = data.replace(',', '.')
    toks = re.findall(r'-?\d+(?:\.\d+)?', data)
    if not toks:
        raise UserError('Не найдено чисел. Пример: статистика 2, 4, 4, 5, 7, 9')
    xs = [sp.Rational(t_) for t_ in toks]
    nn = len(xs)
    srt = sorted(xs)

    def median(a):
        m = len(a)
        return a[m // 2] if m % 2 else (a[m // 2 - 1] + a[m // 2]) / 2

    mean = sum(xs) / nn
    med = median(srt)
    cnt = Counter(xs)
    maxc = max(cnt.values())
    modes = sorted(v for v, c in cnt.items() if c == maxc) if maxc > 1 else []
    var_pop = sum((v - mean) ** 2 for v in xs) / nn
    rows = [['Объём выборки n', nn], ['Сумма', fmt_num(sum(xs))],
            ['Минимум', fmt_num(srt[0])], ['Максимум', fmt_num(srt[-1])],
            ['Размах', fmt_num(srt[-1] - srt[0])], ['Среднее', fmt_num(mean)],
            ['Медиана', fmt_num(med)],
            ['Мода', ', '.join(fmt_num(v) for v in modes) if modes else 'нет (все значения разные)']]
    if nn > 1:
        var_s = sum((v - mean) ** 2 for v in xs) / (nn - 1)
        q1 = median(srt[:nn // 2])
        q3 = median(srt[(nn + 1) // 2:])
        rows += [['Квартиль Q₁', fmt_num(q1)], ['Квартиль Q₃', fmt_num(q3)],
                 ['Исправленная дисперсия s²', fmt_num(var_s)],
                 ['Стандартное отклонение s', fmt_num(sp.sqrt(var_s))]]
    rows += [['Дисперсия σ² (генеральная)', fmt_num(var_pop)],
             ['Ст. отклонение σ (генеральное)', fmt_num(sp.sqrt(var_pop))]]
    res.pod('Вариационный ряд', TXT(', '.join(fmt_num(v).split(' ')[0] for v in srt)))
    res.pod('Показатели', TABLE(['Показатель', 'Значение'], rows),
            plain='\n'.join('%s: %s' % (a, b) for a, b in rows))
    if len(cnt) <= 30:
        keys = sorted(cnt)
        res.pod('Частоты', {'t': 'bars', 'labels': [fmt_num(k).split(' ')[0] for k in keys],
                            'values': [cnt[k] for k in keys]})






HELP = [
    ('Пишите словами', 'Числа, операции и функции можно писать по-русски, как говорите.',
     ['икс в квадрате минус пять икс плюс шесть равно нулю', 'синус пи на шесть',
      'корень из восьми', 'две целых пять десятых умножить на четыре',
      'интеграл от икс в квадрате от нуля до единицы', 'найди производную синуса икс',
      'предел синус икс делить на икс при икс стремится к нулю',
      'график синуса икс от минус пи до пи', 'нод двухсот пятидесяти двух и ста пяти']),
    ('Вычисления', 'Просто введите выражение.',
     ['2^100', 'кор(8) + 1/3', 'син(пи/6)', '1/7', '(1+2i)^3', '30!', '17 ост 5', 'модуль(-7)']),
    ('Уравнения и неравенства', 'Команда «реши» необязательна, если есть знак =, < или > '
     '(или слова «равно», «больше», «меньше»).',
     ['x^2 - 5x + 6 = 0', 'реши x^3 = 8', 'реши 2x + y = 5; x - y = 1', 'x^2 - 4 > 0',
      'кос x = 1/2', 'син(8пи X) + 1 = кос(4пи X) + кор(2) * кос(4пи X - (пи/4))',
      'реши a x^2 + b x + c = 0 относительно x']),
    ('Тригонометрия', 'Любые уравнения из sin, cos, tg, ctg: ответ сериями, ход решения, учёт ОДЗ. '
     'Добавьте «на отрезке [a; b]», чтобы получить корни на отрезке.',
     ['2sin(x)^2 - sin x - 1 = 0', 'син(8пи X) + 1 = кос(4пи X) + кор(2) * кос(4пи X - (пи/4))',
      'sin(x)^2 - 3sin x cos x + 2cos(x)^2 = 0', 'sqrt(3)sin x + cos x = 2',
      'cos 2x + sin x = 0 на отрезке [-pi; 2pi]', 'tan x + cot x = 2',
      'cos x cos 2x cos 4x = 1/8', '(2cos x - 1)/(2sin x + sqrt(3)) = 0',
      'синус икс равно одной третьей']),
    ('Анализ', 'Производные, интегралы, пределы, ряды. Интеграл: инт(f), '
     'определённый — инт[верхняя, нижняя](f).',
     ['производная x^2 син x', 'вторая производная эксп(x) кос x', 'инт(x e^x)',
      'инт[1, 0](x^2)', 'инт[пи, 0](син x)', 'инт[бесконечность, 0](e^(-x))', 'предел син(x)/x при x -> 0', 'предел (1 + 1/x)^x при x -> бесконечность',
      'ряд Тейлора e^x в точке 0 до 5']),
    ('Графики', 'Несколько функций — через точку с запятой.',
     ['график син(x); кос(x)', 'график x^3 - 3x от -3 до 3', 'тнг x']),
    ('Алгебра', '', ['упрости (x^2 - 1)/(x - 1)', 'разложи x^4 - 1', 'раскрой (a + b)^3']),
    ('Логика', 'Операции: не, и, или, исключающее или (xor), следует (->), эквивалентно (<->), '
     'штрих Шеффера (↑), стрелка Пирса (↓); также ¬ ∧ ∨ ⊕ → ↔ & | ~.',
     ['таблица истинности (x -> y) и не y', 'x xor y xor z', 'сднф (a или b) и не c',
      'если x то y', 'x ↑ y']),
    ('Комбинаторика', '', ['сочетания из 10 по 3', 'размещения 8 3',
                           'сочетания с повторениями 5 3', 'перестановки с повторениями 2 3 1',
                           'C(10, 3) + A(5, 2)']),
    ('Теория чисел', '', ['нод 252 105', 'разложи 360', 'простое ли 1000003', 'делители 360',
                          'функция эйлера 36', 'обратный 3 по модулю 7', '3x ≡ 2 (mod 7)',
                          'x ≡ 2 (mod 3), x ≡ 3 (mod 5), x ≡ 2 (mod 7)', 'переведи 255 в 2',
                          'переведи FF из 16 в 10', 'простые до 100']),
    ('Рекуррентные соотношения', '',
     ['a(n) = a(n-1) + a(n-2), a(0) = 0, a(1) = 1', 'a(n) = 2a(n-1) + 1, a(0) = 0']),
    ('Матрицы', 'Записывайте как [[1, 2], [3, 4]] или «матрица 1 2; 3 4».',
     ['[[2, 1], [1, 3]]', 'матрица 1 2 3; 4 5 6; 7 8 10', '[[1, 2], [3, 4]] * [[0, 1], [1, 0]]',
      '[[1, 2], [3, 4]]^-1']),
    ('Статистика', '', ['статистика 2, 4, 4, 5, 7, 9', 'статистика 1,5; 2,5; 2,5; 4']),
]

NOTATION = [
    ['Степень', '^, «в квадрате», «в кубе», «в степени»'],
    ['Факториал', 'n!, «пять факториал»'],
    ['Остаток от деления', 'ост: 17 ост 5, ост(17, 5)'],
    ['Модуль', '|x|, модуль(x)'],
    ['Корень', '√, кор(x), «корень из», «кубический корень из»'],
    ['Экспонента', 'эксп(x), e^x'],
    ['Логарифмы', 'Нл(x), Лг(x), Лог(x, основание)'],
    ['Тригонометрия', 'син, кос, тнг, ктнг'],
    ['Обратные', 'арксин, арккос, арктнг, аркктнг'],
    ['Гиперболические', 'гпсин, гпкос, гптнг'],
    ['Константы', 'π (пи), e, ∞ (бесконечность), i'],
    ['Градусы', '°: син(30°)'],
    ['Интеграл', 'инт(f); определённый: инт[верхняя граница, нижняя граница](f)'],
    ['Матрицы', 'трмат(A) — транспонирование, обрмат(A) — обратная, опр(A) — определитель'],
    ['Неизвестные', 'латинские буквы: x, y, z, X… (регистр важен)'],
    ['Знаки', '+  −  *  /  ^  =  <  >  <=  >=']
]


HOME_ICONS = {
    'Пишите словами': ('Аа', 'Задачи обычными словами'),
    'Вычисления': ('2+2', 'Числа, дроби, корни'),
    'Уравнения и неравенства': ('x=?', 'Корни, системы, промежутки'),
    'Тригонометрия': ('син', 'Уравнения, ОДЗ, отрезки'),
    'Анализ': ('∫', 'Производные, интегралы, пределы'),
    'Графики': ('ƒ(x)', 'Функции на плоскости'),
    'Алгебра': ('(a+b)', 'Упростить, разложить'),
    'Логика': ('∧∨', 'Таблицы, СДНФ, Жегалкин'),
    'Комбинаторика': ('n!', 'Сочетания, размещения'),
    'Теория чисел': ('ℤ', 'НОД, простые, сравнения'),
    'Рекуррентные соотношения': ('aₙ', 'Формула общего члена'),
    'Матрицы': ('[ ]', 'Определитель, обратная'),
    'Статистика': ('x̄', 'Среднее, дисперсия'),
}


def la_theory_index():
    import la_theory
    return la_theory.index_examples()


LA_GROUPS = [
    ('Комплексные числа', ['(2+3i)(3-i)', '(2-i)/(1+i)', '((i^5+2)/(i^19+1))^2', 'триг 1 - i кор(3)',
                           'триг -кос(пи/7) + i син(пи/7)', '(1+i)^10', '(1+i)^5/(1-i)^3', 'кор[4](-1)',
                           'z^2 + (5-2i)z + 5(1-i) = 0', '(z+1)^4 + 16 = 0', 'z^4 = -4',
                           'z = 1+i; w = 4-2i; z w, z/w, сопр(w) w, w/сопр(z)', 'e^(i5π/4)']),
    ('Действия с матрицами', ['A = [[2,1,-1],[0,1,-4]]; B = [[-2,1,0],[-3,2,2]]; 3A + 2B',
                              'A = [[5,7],[2,1],[3,4]]; P = (10, 17); B = (90 60 90); BA, BAP',
                              'A = [[1,2],[4,-1]]; B = [[2,-3],[-4,1]]; AB - BA', '[[1,-2],[3,-4]]^3',
                              '[[1,a],[0,1]]^n', 'f(x) = x^2 - 3x + 1; A = [[1,2],[-1,3]]; f(A)',
                              'A = [[1,2],[3,4]]; трмат(A), A трмат(A), обрмат(A)',
                              'A: 3x2; b: 3x1; C: 3x3; D: 3x2; Ab, CA, трмат(b)D, трмат(b) b, b трмат(b)',
                              'тип [[1,0],[-5,1]]; [[-5,1],[1,0]]; [[1,1,0],[0,0,1],[0,0,0]]',
                              'все матрицы 2x2: X^2 = 0']),
    ('Системы и метод Гаусса', ['гаусс x - y + z = -3; -3x + 4y - z = 2; x - 3y - 2z = 7',
                                'гаусс 9x1-3x2+5x3+6x4=4; 6x1-2x2+3x3+x4=5; 3x1-x2+3x3+14x4=-8',
                                'фср 2x1-4x2+5x3+3x4=0; 3x1-6x2+4x3+2x4=0; 4x1-8x2+17x3+11x4=0',
                                'гаусс 5x1-3x2+2x3+4x4=3; 4x1-2x2+3x3+7x4=1; 8x1-6x2-x3-5x4=9; '
                                '7x1-3x2+7x3+17x4=λ',
                                'гаусс [[2,3,1,1 | 4],[1,2,0,-1 | 1],[3,4,2,4 | 9]]',
                                'канон [[1,2,-1,3,8],[-3,-1,8,6,1],[-1,0,3,1,-2]]',
                                'гаусс x + y = 51.11; x + 1.02y = 2.22', 'крамер 2x+y=5; x+3z=16; 5y-z=10',
                                'крамер 2a x - 3b y = 0; 3a x - 6b y = a b']),
    ('Определители', ['опр [[3,4,-5],[8,7,-2],[2,-1,8]]', 'опр [[a+x,x,x],[x,x+b,x],[x,x,x+c]]',
                      'опр [[x+y,z,1],[y+z,x,1],[z+x,y,1]]', 'опр по строке 2 [[9,10,11],[1,1,1],[2,3,4]]',
                      'опр [[2,-3,4,1],[4,-2,3,2],[a,b,c,d],[3,-1,4,3]]',
                      'опр гаусс [[1,2,3,4],[2,3,4,1],[3,4,1,2],[4,1,2,3]]',
                      'опр [[3,x,-x],[2,-1,3],[x+10,1,1]] = 0', 'член a43 a21 a35 a12 a54',
                      'член a62 ai5 a33 ak4 a46 a21 со знаком минус']),
    ('Обратная матрица', ['обр [[3,-4,5],[2,-3,1],[3,-5,-1]]', 'обр гаусс [[2,7,3],[2,-3,1],[3,-5,-1]]',
                          'обр [[кос(α), -син(α)],[син(α), кос(α)]]',
                          'X*[[3,-2],[5,-4]] = [[-1,2],[-5,6]]',
                          '[[1,2,-3],[3,2,-4],[2,-1,0]] X = [[1,-3,0],[10,2,7],[10,7,8]]',
                          '[[3,-1],[2,-2]] X [[5,6],[7,8]] = [[14,16],[9,10]]',
                          'упрости (AB)^-1 (AC)^-1 (D^-1 C^-1)^-1 D^-1', 'упрости A(A^-1 + B^-1)B(A+B)^-1']),
    ('Ранг и линейная зависимость', ['ранг [[25,31,17,43],[75,94,53,132],[75,94,54,134],[25,32,20,48]]',
                                     'ранг миноры [[2,-1,3,-2,4],[4,-2,5,1,7],[2,-1,1,8,2]]',
                                     'ранг [[3,1,1,4],[λ,4,10,1],[1,7,17,3],[2,2,4,3]]',
                                     'зависимы (1,1,1,1), (1,-1,-1,1), (1,-1,1,-1), (1,1,-1,-1)',
                                     'зависимы (1,1,2), (3,1,2), (1,2,1), (2,1,2)']),
    ('Модель Леонтьева', ['леонтьев C = [[0.5,0.1,0.1],[0.2,0.5,0.3],[0.1,0.3,0.4]]; d = (7900, 3950, 1975)']),
    ('Теория по лекциям', la_theory_index()),
]

LA_NOTATION = [
    ['Матрица', '[[1, 2], [3, 4]] или [1 2; 3 4]'],
    ['Вектор', '(1, 2, 3) — столбец; (1 2 3) — строка'],
    ['Свои обозначения', 'A = [[…]]; B = [[…]]; потом выражение'],
    ['Только размер', 'A: 3x2 — «определено ли выражение»'],
    ['Транспонирование', 'трмат(A), также A^T'],
    ['Обратная матрица', 'обрмат(A), также A^-1'],
    ['Определитель', 'опр(A), det(A), |A|'],
    ['Ранг', 'ранг(A)'],
    ['Единичная матрица', 'E'],
    ['Умножение', 'AB, 3A, A*B (знак можно не писать)'],
    ['Степень', 'A^3, A^n'],
    ['Многочлен от матрицы', 'f(x) = x^2 - 3x + 1; f(A)'],
    ['Параметр', 'λ (или л, lambda)'],
    ['Расширенная матрица', '[[1, 2 | 3], [4, 5 | 6]]'],
    ['Система', 'гаусс x + y = 3; x - y = 1 (или крамер, фср)'],
    ['Неизвестная матрица', 'X: AX = C, XB = C, AXB = C'],
    ['Комплексные числа', 'i, сопр(z), модуль(z), арг(z), Re(z), Im(z)'],
    ['Все корни n-й степени', 'кор[n](z), например кор[4](-1)'],
    ['Преобразования строк', 'в решении: С₂ → С₂ − 2·С₁ (Ст — столбцы)'],
    ['Дополнение', 'Aᵢⱼ = (−1)^(i+j)·Mᵢⱼ, Mᵢⱼ — минор'],
]


def home():
    """Данные для главного экрана: плитки разделов с примерами."""
    tiles = []
    for title, note, ex in HELP:
        icon, sub = HOME_ICONS.get(title, ('∑', ''))
        tiles.append({'title': title, 'icon': icon, 'sub': sub, 'note': note, 'examples': ex})
        if title == 'Матрицы':
            tiles.append({'title': 'Линейная алгебра', 'icon': 'A⁻¹', 'sub': 'Гаусс, определители, ранг, ℂ',
                          'note': 'Задачи из курса линейной алгебры с решением по шагам. У каждого шага — '
                                  'ссылка «Подробнее» на теорию из лекций.',
                          'examples': [], 'groups': [{'title': g, 'examples': ex2} for g, ex2 in LA_GROUPS],
                          'table': {'head': ['Что', 'Как писать'], 'rows': LA_NOTATION}})
    tiles.append({'title': 'Обозначения', 'icon': '√π', 'sub': 'Как писать функции и знаки',
                  'note': 'Эти обозначения работают при вводе и используются в ответах.',
                  'table': {'head': ['Что', 'Как писать'], 'rows': NOTATION}, 'examples': []})
    return json.dumps({'tiles': tiles}, ensure_ascii=False)


def help_pods(res):
    res.pod('Кванта', TXT('Введите выражение или команду на русском языке — символами или словами. '
                          'Нажмите на пример, чтобы посчитать его. '
                          'Долгое нажатие на блок копирует результат.'))
    res.pod('Обозначения', TABLE(['Что', 'Как писать'], NOTATION))
    for title, note, ex in HELP:
        blocks = [TXT(note)] if note else []
        blocks.append({'t': 'examples', 'v': ex})
        res.pod(title, *blocks)






def _r(p):
    return re.compile(p, re.I)


COMMANDS = [
    (_r(r'^(?:реши(?:ть)?|решение|найди\s+корни|корни)(?:\s+(?:уравнени[ея]|неравенств[оа]|систем[уы](?:\s+уравнений)?|сравнени[ея]|пример))?\s*:?\s+(?P<b>.+)$'),
     lambda res, m: do_solve(res, m.group('b'))),
    (_r(r'^(?:разложи(?:ть)?\s+в\s+ряд|ряд(?:\s+(?:тейлора|маклорена))?|тейлор)\s+(?:функции\s+)?(?P<b>.+)$'),
     lambda res, m: do_series(res, m.group('b'))),
    (_r(r'^(?:упрости(?:ть)?|упрощение|минимизируй)(?:\s+выражение)?\s+(?P<b>.+)$'),
     lambda res, m: do_logic(res, m.group('b')) if has_logic(m.group('b')) else do_simplify(res, m.group('b'))),
    (_r(r'^(?:разложи(?:ть)?(?:\s+на\s+(?:простые\s+)?множители)?|факторизуй|разложение)\s+(?:число\s+|многочлен\s+)?(?P<b>.+)$'),
     lambda res, m: do_factor(res, m.group('b'))),
    (_r(r'^(?:раскрой|раскрыть)(?:\s+скобки)?(?:\s+в)?\s+(?P<b>.+)$'),
     lambda res, m: do_expand(res, m.group('b'))),
    (_r(r'^(?:(?P<o>вторая|третья|четв[её]ртая|пятая|\d+)(?:-?(?:я|ая|й))?\s+)?(?:производн\w*|продифференцируй)'
        r'(?:\s+(?P<o2>\d+)(?:-?(?:го|й))?\s+порядка)?\s+(?:от\s+)?(?P<b>.+)$'),
     lambda res, m: do_diff(res, m.group('b'), _diff_order(m.group('o2') or m.group('o')))),
    (_r(r'^d/d(?P<v>[a-z])\s*(?P<b>.+)$'),
     lambda res, m: do_diff(res, m.group('b') + ' по ' + m.group('v'))),
    (_r(r'^(?:интеграл\w*|проинтегрируй|первообразн\w*|∫)\s*(?:от\s+(?=\S+\s+(?!до)))?(?P<b>.+)$'),
     lambda res, m: do_integral(res, m.group('b'))),
    (_r(r'^(?:предел\w*|lim)\s+(?P<b>.+)$'), lambda res, m: do_limit(res, m.group('b'))),
    (_r(r'^(?:построй(?:ть)?\s+)?(?:график\w*|plot)(?:\s+функци[ийя])?\s+(?P<b>.+)$'),
     lambda res, m: do_plot(res, m.group('b'))),
    (_r(r'^(?:таблица\s+истинности|сднф|скнф|днф|кнф|полином\s+жегалкина|жегалкин|классы\s+поста|логика)'
        r'\s*(?:для\s+|функции\s+|формулы\s+)?:?\s*(?P<b>.+)$'),
     lambda res, m: do_logic(res, m.group('b'))),
    (_r(r'^(?:число\s+)?(?P<k>сочетани[яй]|размещени[яй]|перестановк[иа])(?P<rep>\s+с\s+повторени(?:ями|я))?\s+(?P<b>.+)$'),
     lambda res, m: do_combinatorics(res, m.group('k'), bool(m.group('rep')), m.group('b'))),
    (_r(r'^факториал\s+(?P<b>.+)$'), lambda res, m: do_factorial(res, m.group('b'))),
    (_r(r'^(?P<k>нод|нок|gcd|lcm)\s*(?P<b>.+)$'),
     lambda res, m: do_gcd_lcm(res, m.group('k'), m.group('b'))),
    (_r(r'^простые\s+(?:числа\s+)?до\s+(?P<b>\d+)$'), lambda res, m: do_primes_upto(res, m.group('b'))),
    (_r(r'^(?:простое\s+ли(?:\s+число)?|является\s+ли(?:\s+число)?|проверь\s+на\s+простоту)\s+(?P<b>\d+)'),
     lambda res, m: do_prime(res, m.group('b'))),
    (_r(r'^(?P<b>\d+)\s+(?:—\s+|-\s+)?простое(?:\s+число)?\??$'), lambda res, m: do_prime(res, m.group('b'))),
    (_r(r'^делители(?:\s+числа)?\s+(?P<b>.+)$'), lambda res, m: do_divisors(res, m.group('b'))),
    (_r(r'^(?:функция\s+эйлера|эйлер|phi|φ)\s*\(?(?P<b>\d+)\)?$'), lambda res, m: do_totient(res, m.group('b'))),
    (_r(r'^обратн\w*(?:\s+элемент)?(?:\s+к)?\s+(?P<a>-?\d+)\s+(?:по\s+модулю|mod)\s+(?P<m>\d+)$'),
     lambda res, m: do_mod_inverse(res, int(m.group('a')), int(m.group('m')))),
    (_r(r'^(?:переведи|перевести|перевод)\s+(?P<b>.+)$'), lambda res, m: do_base(res, m.group('b'))),
    (_r(r'^(?:рекуррент\w*|реккурент\w*|рекурсия|последовательность)\s+(?P<b>.+)$'),
     lambda res, m: do_recurrence(res, m.group('b'))),
    (_r(r'^(?:матрица|определитель|детерминант|обратная(?:\s+матрица)?|ранг|собственные\s+значения|'
        r'транспонир\w*|det|inv)\s+(?:матрицы\s+)?(?P<b>.+)$'),
     lambda res, m: do_matrix(res, m.group('b'))),
    (_r(r'^(?:статистика|среднее|медиана|мода|дисперсия|выборка|описательная\s+статистика)\s*:?\s+(?P<b>.+)$'),
     lambda res, m: do_stats(res, m.group('b'))),
]

_PREFIX = _r(r'^(?:вычисли(?:ть)?|посчитай|подсчитай|сколько\s+будет|найди|найти|чему\s+(?:равно|равен|равна|равны)|пример)\s+')


def dispatch(res, q):
    q = q.strip().rstrip('?').strip()
    q = natural.normalize(q)
    q = _PREFIX.sub('', q)
    body = int_command(q)
    if body is not None:
        return do_integral(res, body)
    q = expand_int_calls(q)
    for pat, fn in COMMANDS:
        m = pat.match(q)
        if m:
            return fn(res, m)
    return do_auto(res, q)


def do_auto(res, q):
    if re.search(r'\[\s*\[|\{\s*\{', q):
        return do_matrix(res, q)
    if is_recurrence(q):
        return do_recurrence(res, q)
    if '≡' in q:
        return do_congruence(res, q)
    if has_logic(q):
        return do_logic(res, q)
    if has_rel(q):
        return do_solve(res, q)
    return do_expression(res, q)


def _error_json(msg, pods=None):
    pods = list(pods or [])
    pods.append({'title': 'Ошибка', 'blocks': [TXT(msg)], 'plain': msg, 'error': True})
    return json.dumps({'ok': False, 'pods': pods}, ensure_ascii=False)


def compute(query):
    """Точка входа: запрос → JSON-строка с результатом."""
    q = (query or '').strip()
    res = Result()
    try:
        if not q or q.lower() in ('справка', 'помощь', 'help', '?', 'примеры'):
            help_pods(res)
        else:
            la = limited(lambda: linalg.handle(q), TIME_LONG)
            if la is not None and getattr(la, 'theory', False):
                return json.dumps({'ok': True, 'pods': la.pods}, ensure_ascii=False)
            if la is not None:
                res.pods = la.pods
            else:
                dispatch(res, q)
        if not res.pods:
            return _error_json('Не удалось получить результат.')
        return res.json()
    except linalg.Undefined as ex:
        return _error_json('Операция не определена: %s.' % ex, res.pods)
    except (UserError, LAError) as ex:
        return _error_json(str(ex), res.pods)
    except Timeout:
        return _error_json('Вычисление заняло слишком много времени. '
                           'Попробуйте упростить запрос.', res.pods)
    except RecursionError:
        return _error_json('Выражение слишком сложное.', res.pods)
    except Exception as ex:
        return _error_json('Не удалось вычислить (%s). Проверьте запись запроса.' %
                           type(ex).__name__, res.pods)


def warmup():
    """Прогрев: первые вызовы SymPy медленные, делаем их заранее."""
    compute('x^2 - 1 = 0')
    return True
