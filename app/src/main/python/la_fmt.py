
"""
Линейная алгебра в «Кванте»: оформление.

MathML-помощники (матрицы с чертой расширенной матрицы и подсветкой
ведущих элементов, определители, векторы), блоки «шаг решения»
и короткие подписи элементарных преобразований: С₂ → С₂ − 2·С₁.
"""
import re

import sympy as sp

import natural


class LAError(Exception):
    """Ошибка ввода/вычисления, текст которой показывается пользователю."""






def esc(s):
    return str(s).replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')


def mo(s):
    return '<mo>%s</mo>' % s


def mi(s):
    return '<mi>%s</mi>' % esc(s)


def mn(s):
    return '<mn>%s</mn>' % esc(s)


def mt(s):
    return '<mtext>%s</mtext>' % esc(s)


def row(*parts):
    return '<mrow>' + ''.join(parts) + '</mrow>'


def msub(b, s):
    return '<msub>%s%s</msub>' % (b, s)


def msup(b, s):
    return '<msup>%s%s</msup>' % (b, s)


def msubsup(b, s, p):
    return '<msubsup>%s%s%s</msubsup>' % (b, s, p)


def mfrac(a, b):
    return '<mfrac>%s%s</mfrac>' % (a, b)


def msqrt(a):
    return '<msqrt>%s</msqrt>' % a


def over(base, label):
    """Подпись над знаком (например, ~ с названием операции)."""
    return '<mover>%s<mrow>%s</mrow></mover>' % (base, label)


SP = '<mspace width="0.3em"/>'
EQ = mo('=')
TILDE = '<mo lspace="0.4em" rspace="0.4em">~</mo>'
ARROW = '<mo>⇒</mo>'


def fence(open_, inner, close):
    return row('<mo fence="true" stretchy="true" form="prefix">%s</mo>' % open_, inner,
               '<mo fence="true" stretchy="true" form="postfix">%s</mo>' % close)


def paren(inner):
    return fence('(', inner, ')')






_SUB = str.maketrans('0123456789-+', '₀₁₂₃₄₅₆₇₈₉₋₊')
_SUP = str.maketrans('0123456789-+', '⁰¹²³⁴⁵⁶⁷⁸⁹⁻⁺')


def sub_digits(n):
    return str(n).translate(_SUB)


def sup_digits(n):
    return str(n).translate(_SUP)


def _fix(s):
    s = (s.replace('&ImaginaryI;', 'i').replace('&ExponentialE;', 'e')
         .replace('&#8520;', 'i').replace('&#8519;', 'e'))
    return natural.rus_mathml(s)


def ms(e):
    """Скаляр SymPy → MathML (целые и дроби — быстро, без принтера)."""
    e = sp.sympify(e)
    if e == sp.I:
        return mi('i')
    if e.is_Integer:
        v = int(e)
        return row(mo('−'), mn(-v)) if v < 0 else mn(v)
    if e.is_Rational:
        p, q = int(e.p), int(e.q)
        f = mfrac(mn(abs(p)), mn(q))
        return row(mo('−'), f) if p < 0 else f
    try:
        return _fix(sp.mathml(e, printer='presentation', ln_notation=True,
                              inv_trig_style='full', order='lex'))
    except Exception:
        return mt(plain(e))


def is_neg(e):
    """Выражение выглядит как «минус …» (для расстановки скобок и знаков)."""
    e = sp.sympify(e)
    if e.is_number and e.is_real:
        return bool(e < 0)
    if e.is_Mul:
        c = e.as_coeff_Mul()[0]
        return c.is_number and c.is_real and c < 0
    if e.is_Add:
        return is_neg(e.as_ordered_terms()[0])
    return False


def is_atom_like(e):
    """Можно ли писать без скобок в произведении."""
    e = sp.sympify(e)
    if e.is_Add:
        return False
    if e == sp.I:
        return True
    if e.is_number and not e.is_real:
        return False
    return not is_neg(e)


def msp(e):
    """Скаляр в скобках, если нужно (в произведениях и после знаков)."""
    return ms(e) if is_atom_like(e) else paren(ms(e))


def plain(e):
    try:
        s = sp.sstr(e)
    except Exception:
        s = str(e)
    s = s.replace('**', '^').replace('sqrt', '√').replace('*I', 'i')
    s = re.sub(r'\bI\b', 'i', s)
    s = re.sub(r'\bpi\b', 'π', s)
    s = re.sub(r'\bE\b', 'e', s)
    s = s.replace('*', '·')
    return natural.rus_plain(s)


def num_text(e):
    """Короткая запись числа для подписей операций: 2, 1/3, (λ−1)."""
    e = sp.sympify(e)
    if e.is_Rational:
        return str(e)
    t = plain(e)
    return t if re.fullmatch(r'[\w√π.]+', t) else '(' + t + ')'






BAR = 'border-left:1.5px solid currentColor;padding-left:10px'
HL = 'background:var(--hl);border-radius:6px'


def mat(M, bar=None, hl=(), delim='()', cell=None, col_hl=()):
    """Матрица в MathML.
    bar — номер столбца, перед которым рисуется черта (расширенная матрица);
    hl — клетки (i, j) для подсветки; col_hl — подсвеченные столбцы."""
    rows = []
    cell = cell or ms
    hl = set(hl)
    nr, nc = (M.shape if hasattr(M, 'shape') else (len(M), len(M[0]) if M else 0))
    for i in range(nr):
        cells = []
        for j in range(nc):
            styles = []
            if bar is not None and j == bar:
                styles.append(BAR)
            if (i, j) in hl or j in col_hl:
                styles.append(HL)
            st = ' style="%s"' % ';'.join(styles) if styles else ''
            cells.append('<mtd%s>%s</mtd>' % (st, cell(M[i, j] if hasattr(M, 'shape') else M[i][j])))
        rows.append('<mtr>' + ''.join(cells) + '</mtr>')
    table = '<mtable>' + ''.join(rows) + '</mtable>'
    o, c = delim[0], delim[1]
    return fence(o, table, c)


def det_bars(M, **kw):
    return mat(M, delim='||', **kw)


def vec(v):
    """Вектор-столбец."""
    return mat(sp.Matrix(v))


def name_mml(name):
    """Имя матрицы/вектора: A, A₁, Aᵀ — как есть; x1 → x с индексом."""
    m = re.fullmatch(r'([A-Za-zА-Яа-яα-ωΑ-Ω])(\d+)', name)
    if m:
        return msub(mi(m.group(1)), mn(m.group(2)))
    return mi(name)


def sym_mml(s):
    """Переменная системы: x1 → x₁, y → y."""
    return name_mml(str(s))


def var_text(s):
    m = re.fullmatch(r'([A-Za-zα-ω])(\d+)', str(s))
    return m.group(1) + sub_digits(m.group(2)) if m else str(s)


def idx(name, *ij):
    """aᵢⱼ, Mᵢⱼ — буква с индексами."""
    return msub(mi(name), mn(''.join(str(k) for k in ij)))






def R(i, lab='С'):
    return lab + sub_digits(i + 1)


def op_swap(i, j, lab='С'):
    return '%s ↔ %s' % (R(i, lab), R(j, lab))


def op_scale(i, k, lab='С'):
    k = sp.sympify(k)
    if k == -1:
        return '%s → −%s' % (R(i, lab), R(i, lab))
    return '%s → %s·%s' % (R(i, lab), num_text(k), R(i, lab))


def op_add(i, k, j, lab='С'):
    """Сᵢ → Сᵢ + k·Сⱼ с аккуратным знаком."""
    k = sp.sympify(k)
    if is_neg(k):
        sign, k = '−', -k
    else:
        sign = '+'
    coef = '' if k == 1 else num_text(k) + '·'
    return '%s → %s %s %s%s' % (R(i, lab), R(i, lab), sign, coef, R(j, lab))


def op_comb(i, a, k, j, lab='С'):
    """Сᵢ → a·Сᵢ + k·Сⱼ (две элементарные операции сразу)."""
    a = sp.sympify(a)
    k = sp.sympify(k)
    first = R(i, lab) if a == 1 else ('−' + R(i, lab) if a == -1 else num_text(a) + '·' + R(i, lab))
    if is_neg(k):
        sign, k = '−', -k
    else:
        sign = '+'
    coef = '' if k == 1 else num_text(k) + '·'
    return '%s → %s %s %s%s' % (R(i, lab), first, sign, coef, R(j, lab))






def MATH(*parts):
    return {'t': 'math', 'v': row(*parts)}


def TEXT(s):
    return {'t': 'text', 'v': s}


def FORMULA(s):
    return {'t': 'formula', 'v': s}


def TABLE(head, rows):
    return {'t': 'table', 'head': [str(h) for h in head],
            'rows': [[str(c) for c in r] for r in rows], 'hl': None}


class Steps:
    """Нумерованные шаги решения; у каждого шага — ссылка на тему."""

    def __init__(self):
        self.items = []

    def add(self, title, *blocks, topic=None):
        from la_theory import TOPICS, url_of
        blocks = [b for b in blocks if b]
        sig = title + repr(blocks)
        for it in self.items:
            if it.get('_sig') == sig:
                return it
        item = {'t': 'step', 'n': len(self.items) + 1, 'title': title, 'blocks': blocks, '_sig': sig}
        if topic and topic in TOPICS:
            item['topic'] = topic
            item['tt'] = TOPICS[topic]['title']
            item['url'] = url_of(topic)
        self.items.append(item)
        return item

    def extend(self, other):
        for it in other.items:
            it['n'] = len(self.items) + 1
            self.items.append(it)

    def __len__(self):
        return len(self.items)


class Out:
    """Накопитель карточек результата (совместим с engine.Result.pods)."""

    def __init__(self):
        self.pods = []

    def pod(self, title, *blocks, plain='', open_=False):
        blocks = [b for b in blocks if b]
        if blocks:
            p = {'title': title, 'blocks': blocks, 'plain': plain or ''}
            if open_:
                p['open'] = True
            self.pods.append(p)

    def steps(self, st, title='Решение по шагам'):
        if st and len(st):
            for it in st.items:
                it.pop('_sig', None)
            self.pods.append({'title': title, 'blocks': st.items, 'plain': '', 'open': True})


def mat_plain(M):
    M = sp.Matrix(M)
    return '[' + ', '.join('[' + ', '.join(plain(x) for x in M.row(i)) + ']'
                           for i in range(M.rows)) + ']'


def soft(fn, seconds=4.0):
    """Выполнить fn() с ограничением по времени; при ошибке/таймауте — None."""
    import threading
    box = {}

    def run():
        try:
            box['v'] = fn()
        except BaseException:
            box['e'] = True

    th = threading.Thread(target=run, daemon=True)
    th.start()
    th.join(seconds)
    if th.is_alive() or 'e' in box:
        return None
    return box.get('v')
