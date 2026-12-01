
"""
Линейная алгебра в «Кванте»: разбор матричных выражений.

Понимает:
    [[1, 2], [3, 4]]         матрица по строкам; [1 2; 3 4] — то же
    [1, 2, 3], (1, 2, 3)     вектор-столбец;  (90 60 90) — вектор-строка
    A = …; B = …; выражение  именованные матрицы и числа
    A: 3x2                   «матрица размера 3×2» (для вопросов «определено ли»)
    f(x) = x^2 - 3x + 1      многочлен, который потом можно вычислить от матрицы: f(A)
    трмат(A), A^T, Aᵀ        транспонирование
    обрмат(A), A^-1, A⁻¹     обратная матрица
    опр(A), det(A), |A|      определитель;  ранг(A)
    E                        единичная матрица нужного размера
    3A + 2B, AB, A^3, A^n    операции; умножение можно не писать
и комплексные числа: i, сопр(z), модуль(z), арг(z) / Arg(z), Re, Im, e^(iπ/2), кор[n](z).
"""
import re

import sympy as sp

from la_fmt import (LAError, esc, mi, mn, mo, mt, row, msub, msup, mfrac, msqrt, paren, fence,
                    ms, msp, mat, name_mml, SP)

LAMBDA = sp.Symbol('λ')





_TOKEN = re.compile(r'''
    (?P<num>\d+(?:\.\d+)?)
  | (?P<sup>[ᵀ⁻¹²³⁴⁵⁶⁷⁸⁹⁰]+)
  | (?P<id>[A-Za-z_]+\d*|[А-Яа-яЁё]+|[α-ωΑ-Ω]\d*)
  | (?P<op>\*\*|<=|>=|[-+*/^()\[\],;|=:·×√<>])
  | (?P<ws>\s+)
''', re.X)

_SUPMAP = {'⁰': '0', '¹': '1', '²': '2', '³': '3', '⁴': '4', '⁵': '5', '⁶': '6', '⁷': '7',
           '⁸': '8', '⁹': '9'}


def prepare(s):
    s = (s.replace('−', '-').replace('–', '-').replace('—', '-').replace('﹣', '-')
         .replace('∙', '·').replace('⋅', '·').replace('{', '[').replace('}', ']')
         .replace('‖', '|').replace('ё', 'е'))
    return s


def tokenize(s):
    s = prepare(s)
    out = []
    pos = 0
    while pos < len(s):
        m = _TOKEN.match(s, pos)
        if not m:
            raise LAError('Не понимаю символ «%s».' % s[pos])
        pos = m.end()
        kind = m.lastgroup
        if kind == 'ws':
            if out:
                out[-1] = (out[-1][0], out[-1][1], True)
            continue
        val = m.group(kind)
        if kind == 'op':
            val = {'**': '^', '·': '*', '×': '*'}.get(val, val)
        out.append((kind, val, False))
    return out






FUNC_WORDS = {
    'sin': 'sin', 'син': 'sin', 'cos': 'cos', 'кос': 'cos', 'tan': 'tan', 'tg': 'tan', 'тнг': 'tan',
    'тг': 'tan', 'cot': 'cot', 'ctg': 'cot', 'ктнг': 'cot', 'ктг': 'cot',
    'arcsin': 'asin', 'asin': 'asin', 'арксин': 'asin', 'arccos': 'acos', 'acos': 'acos',
    'арккос': 'acos', 'arctg': 'atan', 'arctan': 'atan', 'atan': 'atan', 'арктнг': 'atan',
    'арктг': 'atan', 'arcctg': 'acot', 'аркктнг': 'acot', 'аркктг': 'acot',
    'sinh': 'sinh', 'гпсин': 'sinh', 'cosh': 'cosh', 'гпкос': 'cosh', 'tanh': 'tanh', 'гптнг': 'tanh',
    'sqrt': 'sqrt', 'кор': 'sqrt', 'корень': 'sqrt', 'exp': 'exp', 'эксп': 'exp', 'ln': 'ln', 'нл': 'ln',
    'lg': 'lg', 'лг': 'lg', 'abs': 'abs', 'модуль': 'abs', 'conj': 'conj', 'сопр': 'conj',
    're': 're', 'im': 'im', 'arg': 'arg', 'арг': 'arg',
    'det': 'det', 'опр': 'det', 'определитель': 'det', 'rank': 'rank', 'rg': 'rank', 'ранг': 'rank',
    'трмат': 'T', 'transpose': 'T', 'обрмат': 'inv', 'inv': 'inv', 'inverse': 'inv',
    'tr': 'trace', 'след': 'trace',
}
CONST_WORDS = {'pi': sp.pi, 'пи': sp.pi, 'π': sp.pi}
GREEK = {'lambda': LAMBDA, 'лямбда': LAMBDA, 'л': LAMBDA, 'λ': LAMBDA,
         'alpha': sp.Symbol('α'), 'альфа': sp.Symbol('α'), 'beta': sp.Symbol('β'),
         'бета': sp.Symbol('β'), 'phi': sp.Symbol('φ'), 'фи': sp.Symbol('φ'),
         'theta': sp.Symbol('θ'), 'тета': sp.Symbol('θ'), 'mu': sp.Symbol('μ'), 'мю': sp.Symbol('μ')}










class Parser:
    def __init__(self, text, names=(), funcs=()):
        self.toks = tokenize(text)
        self.i = 0
        self.names = set(names)
        self.funcs = set(funcs)
        self.text = text


    def peek(self, k=0):
        j = self.i + k
        return self.toks[j] if j < len(self.toks) else (None, None, False)

    def take(self):
        t = self.peek()
        self.i += 1
        return t

    def expect(self, v):
        t = self.take()
        if t[1] != v:
            raise LAError('Ожидалось «%s».' % v)

    def at(self, *vals):
        return self.peek()[1] in vals

    def done(self):
        return self.i >= len(self.toks)


    def parse(self):
        e = self.expr()
        if not self.done():
            raise LAError('Не понимаю «%s» в записи.' % self.peek()[1])
        return e

    def expr(self):
        terms = []
        sign = 1
        if self.at('-'):
            self.take()
            sign = -1
        elif self.at('+'):
            self.take()
        terms.append((sign, self.term()))
        while self.at('+', '-'):
            s = 1 if self.take()[1] == '+' else -1
            terms.append((s, self.term()))
        if len(terms) == 1 and terms[0][0] == 1:
            return terms[0][1]
        return ('add', terms)

    def _starts_primary(self):
        k, v, _ = self.peek()
        if k in ('num', 'id'):
            return True
        return v in ('(', '[', '√')

    def term(self):
        node = self.unary()
        while True:
            if self.at('*'):
                self.take()
                node = _mul(node, self.unary())
            elif self.at('/'):
                self.take()
                node = ('div', node, self.unary())
            elif self._starts_primary():
                node = _mul(node, self.power())
            else:
                break
        return node

    def unary(self):
        if self.at('-'):
            self.take()
            return ('add', [(-1, self.unary())])
        if self.at('+'):
            self.take()
            return self.unary()
        return self.power()

    def power(self):
        base = self.postfix()
        if self.at('^'):
            self.take()
            if self.peek()[1] in ('T', 'т', 'Т') and self.peek()[0] == 'id':
                self.take()
                return self._post(('T', base))
            if self.at('-'):
                self.take()
                ex = self.postfix()
                return self._post(('pow', base, ('add', [(-1, ex)])))
            ex = self.postfix()
            return self._post(('pow', base, ex))
        return base

    def _post(self, node):

        while self.at('^') or self.peek()[0] == 'sup':
            if self.peek()[0] == 'sup':
                node = self._sup(node, self.take()[1])
                continue
            self.take()
            if self.peek()[0] == 'id' and self.peek()[1] in ('T', 'т', 'Т'):
                self.take()
                node = ('T', node)
            elif self.at('-'):
                self.take()
                node = ('pow', node, ('add', [(-1, self.postfix())]))
            else:
                node = ('pow', node, self.postfix())
        return node

    def _sup(self, node, s):
        if s.startswith('ᵀ'):
            node = ('T', node)
            s = s[1:]
        if not s:
            return node
        neg = s.startswith('⁻')
        s = s.lstrip('⁻')
        if s.startswith('ᵀ'):
            return ('T', node)
        digits = ''.join(_SUPMAP.get(c, '') for c in s)
        if not digits:
            raise LAError('Не понимаю показатель степени.')
        ex = ('num', sp.Integer(digits))
        if neg:
            ex = ('add', [(-1, ex)])
        return ('pow', node, ex)

    def postfix(self):
        node = self.primary()
        while self.peek()[0] == 'sup':
            node = self._sup(node, self.take()[1])
        return node

    def primary(self):
        k, v, sp_after = self.take()
        if k is None:
            raise LAError('Запись оборвалась — проверьте скобки.')
        if k == 'num':
            return ('num', sp.Rational(v) if '.' in v else sp.Integer(v))
        if v == '√':
            return ('fn', 'sqrt', [self.postfix()])
        if v == '(':
            return self.paren_group()
        if v == '[':
            return self.matrix_literal()
        if v == '|':
            inner = self.expr()
            self.expect('|')
            return ('abs', inner)
        if k == 'id':
            return self.ident(v)
        raise LAError('Не понимаю «%s».' % v)

    def paren_group(self):

        start = self.i
        j = self.i
        nums = 0
        while j < len(self.toks):
            k, v, _ = self.toks[j]
            if k == 'num':
                nums += 1
            elif v == '-' and j + 1 < len(self.toks) and self.toks[j + 1][0] == 'num':
                pass
            else:
                break
            j += 1
        if nums >= 2 and j < len(self.toks) and self.toks[j][1] == ')':
            row_ = []
            while self.i < j:
                neg = False
                if self.at('-'):
                    self.take()
                    neg = True
                n = self.take()[1]
                val = sp.Rational(n) if '.' in n else sp.Integer(n)
                row_.append(('num', -val if neg else val))
            self.take()
            return ('mat', [row_])
        items = [self.expr()]
        if self.at(','):
            while self.at(','):
                self.take()
                items.append(self.expr())
            self.expect(')')
            return ('mat', [[x] for x in items])
        if self.at(')'):
            self.take()
            return items[0]

        self.i = start
        nums = []
        while self.peek()[0] in ('num',) or (self.at('-') and self.peek(1)[0] == 'num'):
            neg = False
            if self.at('-'):
                self.take()
                neg = True
            n = self.take()[1]
            val = sp.Rational(n) if '.' in n else sp.Integer(n)
            nums.append(('num', -val if neg else val))
        if len(nums) >= 2 and self.at(')'):
            self.take()
            return ('mat', [nums])
        raise LAError('Не хватает закрывающей скобки «)».')

    def _comma_mode(self):
        """Есть ли запятая на верхнем уровне до закрывающей «]»."""
        depth = 0
        j = self.i
        while j < len(self.toks):
            v = self.toks[j][1]
            if v in ('(', '['):
                depth += 1
            elif v in (')', ']'):
                if depth == 0:
                    return False
                depth -= 1
            elif v == ',' and depth == 0:
                return True
            j += 1
        return False

    def matrix_literal(self):

        if self.at('['):
            rows = []
            while True:
                self.expect('[')
                rows.append(self._row_items())
                self.expect(']')
                if self.at(','):
                    self.take()
                if self.at(']'):
                    self.take()
                    break
                if not self.at('['):
                    raise LAError('Ожидалась строка матрицы «[…]».')
            return self._check_rect(rows)

        rows = []
        cur = []
        comma = self._comma_mode()
        while not self.at(']'):
            if self.done():
                raise LAError('Не хватает «]».')
            if self.at(';'):
                self.take()
                rows.append(cur)
                cur = []
                comma = self._comma_mode()
                continue
            if self.at(','):
                self.take()
                continue
            if self.at('|'):
                self.take()
                cur.append('|')
                continue
            cur.append(self.expr() if comma else self.unary_in_matrix())
        self.take()
        rows.append(cur)
        rows = [r for r in rows if r]
        if len(rows) == 1 and '|' not in rows[0]:
            return ('mat', [[x] for x in rows[0]])
        return self._check_rect(rows)

    def unary_in_matrix(self):

        if self.at('-'):
            self.take()
            return ('add', [(-1, self.power())])
        node = self.power()
        while (self.at('+', '-', '*', '/') and not self.toks[self.i - 1][2]):
            op = self.take()[1]
            rhs = self.power()
            if op in '+-':
                node = ('add', [(1, node), (1 if op == '+' else -1, rhs)])
            elif op == '*':
                node = _mul(node, rhs)
            else:
                node = ('div', node, rhs)
        return node

    def _row_items(self):
        items = []
        comma = self._comma_mode()
        while not self.at(']'):
            if self.done():
                raise LAError('Не хватает «]».')
            if self.at(','):
                self.take()
                continue
            if self.at('|'):
                self.take()
                items.append('|')
                continue
            items.append(self.expr() if comma else self.unary_in_matrix())
        return items

    def _check_rect(self, rows):
        bars = set()
        clean = []
        for r in rows:
            if '|' in r:
                bars.add(r.index('|'))
            clean.append([x for x in r if x != '|'])
        if len({len(r) for r in clean}) != 1 or not clean[0]:
            raise LAError('Строки матрицы должны быть одинаковой длины.')
        node = ('mat', clean)
        if len(bars) == 1:
            node = ('mat', clean, bars.pop())
        return node

    def ident(self, v):
        low = v.lower()
        nxt = self.peek()[1]
        if v in self.names:
            return ('name', v)
        if v in self.funcs and nxt == '(':
            self.take()
            a = self.expr()
            self.expect(')')
            return ('call', v, a)
        if low in FUNC_WORDS or v in ('Arg', 'Re', 'Im'):
            fn = FUNC_WORDS.get(low, low)
            if fn == 'sqrt' and nxt == '[':

                self.take()
                n = self.expr()
                self.expect(']')
                self.expect('(')
                a = self.expr()
                self.expect(')')
                return ('nroot', n, a)
            if nxt == '(':
                self.take()
                args = [self.expr()]
                while self.at(','):
                    self.take()
                    args.append(self.expr())
                self.expect(')')
            else:
                args = [self.power()]
            if fn in ('det', 'rank', 'T', 'inv', 'trace', 'abs'):
                return (fn, args[0])
            return ('fn', fn, args)
        if low in CONST_WORDS:
            return ('num', CONST_WORDS[low])
        if low in GREEK or v in GREEK:
            return ('sym', GREEK.get(v, GREEK.get(low)))
        if re.fullmatch(r'[α-ωΑ-Ω]', v):
            return ('sym', sp.Symbol(v))
        if re.search(r'[А-Яа-я]', v):
            raise LAError('Неизвестное слово «%s». Посмотрите обозначения в разделе «Линейная алгебра».' % v)
        m = re.fullmatch(r'([A-Za-z_]+)(\d*)', v)
        letters, digits = m.group(1), m.group(2)
        if digits and letters == 'i' and 'i' not in self.names:
            return _mul(('num', sp.I), ('num', sp.Integer(digits)))
        if digits and len(letters) == 1 and letters not in self.names:
            return ('sym', sp.Symbol(v))
        parts = [self._letter(c) for c in letters]
        if digits:
            parts.append(('num', sp.Integer(digits)))
        node = parts[0]
        for p in parts[1:]:
            node = _mul(node, p)
        return node

    def _letter(self, c):
        if c in self.names:
            return ('name', c)
        if c == 'E':
            return ('E',)
        if c == 'i':
            return ('num', sp.I)
        if c == 'e':
            return ('num', sp.E)
        return ('sym', sp.Symbol(c))


def _mul(a, b):
    fa = list(a[1]) if a[0] == 'mul' else [a]
    fb = list(b[1]) if b[0] == 'mul' else [b]
    return ('mul', fa + fb)


def parse_expr(text, names=(), funcs=()):
    return Parser(text, names, funcs).parse()






def split_top(s, seps):
    out, depth, cur = [], 0, ''
    bars = 0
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
    return [x.strip() for x in out if x.strip()]


_DEF = re.compile(r'^\s*([A-WYZa-zα-ωΑ-Ω]\d*)\s*=\s*(.+)$', re.S)
_FDEF = re.compile(r'^\s*([a-zA-Z])\s*\(\s*([a-zA-Z])\s*\)\s*=\s*(.+)$', re.S)
_SHAPE = re.compile(r'^\s*([A-Za-z]\d*)\s*:\s*(\d+)\s*[xх×*]\s*(\d+)\s*$')


def statements(text):
    """Запрос → список утверждений: ('def', имя, текст) / ('fdef', f, x, текст) /
    ('shape', имя, m, n) / ('expr', текст) / ('eq', левая, правая)."""
    out = []
    for st in split_top(text, ';\n'):
        m = _SHAPE.match(st)
        if m:
            out.append(('shape', m.group(1), int(m.group(2)), int(m.group(3))))
            continue
        m = _FDEF.match(st)
        if m and '=' not in m.group(3):
            out.append(('fdef', m.group(1), m.group(2), m.group(3)))
            continue
        m = _DEF.match(st)
        if m and '=' not in m.group(2) and m.group(1) not in ('X',):
            out.append(('def', m.group(1), m.group(2)))
            continue
        if st.count('=') == 1 and not re.search(r'[<>]=|=[<>]', st):
            l, r = st.split('=')
            out.append(('eq', l.strip(), r.strip()))
            continue
        for e in split_top(st, ','):
            out.append(('expr', e))
    return out






def node_mml(n, ctx=None, prec=0):
    k = n[0]
    if k == 'num':
        return msp(n[1]) if prec >= 2 else ms(n[1])
    if k == 'sym':
        return ms(n[1])
    if k == 'name':
        return name_mml(n[1])
    if k == 'E':
        return mi('E')
    if k == 'mat':
        vals = sp.Matrix([[_quick(x) for x in r] for r in n[1]])
        return mat(vals, bar=n[2] if len(n) > 2 else None)
    if k == 'add':
        parts = []
        for j, (s, t) in enumerate(n[1]):
            body = node_mml(t, ctx, 2)
            if j == 0:
                parts.append(row(mo('−'), body) if s < 0 else body)
            else:
                parts.append(mo('−' if s < 0 else '+'))
                parts.append(body)
        r = row(*parts)
        return paren(r) if prec >= 2 and (len(n[1]) > 1 or prec >= 3) else r
    if k == 'mul':
        parts = []
        for j, f in enumerate(n[1]):
            m = node_mml(f, ctx, 2)
            if j and ((f[0] == 'num' and f[1].is_Rational) or (n[1][j - 1][0] in ('mat',) and f[0] == 'mat')):
                parts.append(mo('·'))
            parts.append(m)
        r = row(*parts)
        return paren(r) if prec >= 3 else r
    if k == 'div':
        f = mfrac(node_mml(n[1], ctx, 0), node_mml(n[2], ctx, 0))
        return paren(f) if prec >= 4 else f
    if k == 'pow':
        return msup(node_mml(n[1], ctx, 4), node_mml(n[2], ctx, 0))
    if k == 'T':
        return msup(node_mml(n[1], ctx, 4), mi('T'))
    if k == 'inv':
        return msup(node_mml(n[1], ctx, 4), row(mo('−'), mn(1)))
    if k == 'det':
        inner = n[1]
        if inner[0] == 'mat':
            vals = sp.Matrix([[_quick(x) for x in r] for r in inner[1]])
            return mat(vals, delim='||')
        return row(mi('det'), SP, node_mml(inner, ctx, 4))
    if k == 'rank':
        return row(mi('rank'), SP, node_mml(n[1], ctx, 4))
    if k == 'trace':
        return row(mi('tr'), SP, node_mml(n[1], ctx, 4))
    if k == 'abs':
        return fence('|', node_mml(n[1], ctx, 0), '|')
    if k == 'call':
        return row(mi(n[1]), paren(node_mml(n[2], ctx, 0)))
    if k == 'nroot':
        return '<mroot>%s%s</mroot>' % (node_mml(n[2], ctx, 0), node_mml(n[1], ctx, 0))
    if k == 'fn':
        name, args = n[1], n[2]
        if name == 'conj':
            return '<mover>%s<mo>‾</mo></mover>' % node_mml(args[0], ctx, 4)
        if name == 'sqrt':
            return msqrt(node_mml(args[0], ctx, 0))
        label = {'sin': 'син', 'cos': 'кос', 'tan': 'тнг', 'cot': 'ктнг', 'asin': 'арксин',
                 'acos': 'арккос', 'atan': 'арктнг', 'acot': 'аркктнг', 'exp': 'эксп', 'ln': 'Нл',
                 'lg': 'Лг', 'arg': 'Arg', 're': 'Re', 'im': 'Im', 'sinh': 'гпсин', 'cosh': 'гпкос',
                 'tanh': 'гптнг'}.get(name, name)
        return row(mi(label), paren(row(*_join([node_mml(a, ctx, 0) for a in args], mo(',')))))
    return mt('?')


def _join(items, sep):
    out = []
    for j, x in enumerate(items):
        if j:
            out.append(sep)
        out.append(x)
    return out


def _quick(n):
    """Быстрое вычисление скалярного узла внутри литерала матрицы (для показа)."""
    try:
        v = Evaluator({}, {}).scalar_of(n)
        return v
    except Exception:
        return sp.Symbol('?')






class Eye:
    """Единичная матрица E «нужного размера» с множителем k."""

    def __init__(self, k=sp.Integer(1)):
        self.k = k

    def of(self, n):
        return sp.ImmutableMatrix(sp.eye(n) * self.k)


def is_mat(v):
    return isinstance(v, sp.MatrixBase)


def shape_txt(M):
    return '%d×%d' % M.shape


class Undefined(LAError):
    """Операция не определена (например, размеры не согласованы)."""


class Evaluator:
    """Вычисляет дерево; для матричных операций пишет шаги в steps (la_fmt.Steps)."""

    def __init__(self, env, funcs, steps=None, shapes_only=False, complex_hook=None):
        self.env = env
        self.funcs = funcs
        self.steps = steps
        self.shapes_only = shapes_only
        self.cx = complex_hook


    def scalar_of(self, n):
        v = self.ev(n)
        if is_mat(v) or isinstance(v, Eye):
            raise LAError('Внутри матрицы должны стоять числа.')
        return v

    def ev(self, n):
        k = n[0]
        f = getattr(self, 'ev_' + k)
        if self.cx is not None and k in ('add', 'mul') and _cx_literal(n):
            cx, self.cx = self.cx, None
            try:
                return f(n)
            finally:
                self.cx = cx
        return f(n)

    def ev_num(self, n):
        return n[1]

    def ev_sym(self, n):
        return n[1]

    def ev_name(self, n):
        return self.env[n[1]]

    def ev_E(self, n):
        return Eye()

    def ev_mat(self, n):
        return sp.ImmutableMatrix([[simp(self.scalar_of(x)) for x in r] for r in n[1]])


    def ev_add(self, n):
        vals = [(s, self.ev(t), t) for s, t in n[1]]
        if len(vals) == 1:
            s, v, t = vals[0]
            if is_mat(v):
                return sp.ImmutableMatrix(-v)
            if isinstance(v, Eye):
                return Eye(-v.k)
            return simp(-v) if s < 0 else v
        mats = [v for _, v, _ in vals if is_mat(v)]
        if mats:
            shape = mats[0].shape
            for (s, v, t) in vals:
                if is_mat(v) and v.shape != shape:
                    raise Undefined('складывать можно только матрицы одного размера, а здесь %s и %s'
                                    % (shape_txt(mats[0]), shape_txt(v)))
                if not is_mat(v) and not isinstance(v, Eye):
                    raise Undefined('нельзя складывать матрицу с числом')
            if any(isinstance(v, Eye) for _, v, _ in vals) and shape[0] != shape[1]:
                raise Undefined('E — квадратная матрица, её нельзя сложить с матрицей %s' % shape_txt(mats[0]))
            res = sp.zeros(*shape)
            for s, v, t in vals:
                M = v.of(shape[0]) if isinstance(v, Eye) else v
                res += M if s > 0 else -M
            res = sp.ImmutableMatrix(res.applyfunc(simp))
            self.log_add(n, vals, res)
            return res
        if all(isinstance(v, Eye) for _, v, _ in vals):
            return Eye(sum((v.k if s > 0 else -v.k) for s, v, _ in vals))
        if any(isinstance(v, Eye) for _, v, _ in vals):
            raise Undefined('нельзя складывать матрицу E с числом')
        total = sum((v if s > 0 else -v) for s, v, _ in vals)
        if self.cx and _is_cnum(total):
            self.cx.add(n, vals, total)
        return simp(total)


    def ev_mul(self, n):
        acc = None
        acc_node = None
        for f in n[1]:
            v = self.ev(f)
            if acc is None:
                acc, acc_node = v, f
                continue
            acc = self.mul2(acc, v, acc_node, f)
            acc_node = ('mul', (list(acc_node[1]) if acc_node[0] == 'mul' else [acc_node]) + [f])
        return acc

    def mul2(self, a, b, na, nb):
        if isinstance(a, Eye) and isinstance(b, Eye):
            return Eye(simp(a.k * b.k))
        if isinstance(a, Eye):
            if is_mat(b):
                if b.rows and a.k == 1:
                    return b
                return sp.ImmutableMatrix((b * a.k).applyfunc(simp))
            return Eye(simp(a.k * b))
        if isinstance(b, Eye):
            if is_mat(a):
                return a if b.k == 1 else sp.ImmutableMatrix((a * b.k).applyfunc(simp))
            return Eye(simp(a * b.k))
        if is_mat(a) and is_mat(b):
            if a.shape[1] != b.shape[0]:
                raise Undefined('число столбцов первого множителя (%d) не равно числу строк второго (%d)'
                                % (a.shape[1], b.shape[0]))
            res = sp.ImmutableMatrix((a * b).applyfunc(simp))
            self.log_matmul(na, nb, a, b, res)
            return res
        if is_mat(a) or is_mat(b):
            M, k = (a, b) if is_mat(a) else (b, a)
            res = sp.ImmutableMatrix((M * k).applyfunc(simp))
            self.log_scale(na, nb, k, M, res, left=not is_mat(a))
            return res
        if self.cx and (_is_cnum(a) and _is_cnum(b)) and (not a.is_real or not b.is_real):
            return self.cx.mul(na, nb, a, b)
        return simp(a * b)

    def ev_div(self, n):
        a = self.ev(n[1])
        b = self.ev(n[2])
        if is_mat(b) or isinstance(b, Eye):
            raise Undefined('делить на матрицу нельзя — умножайте на обратную: обрмат(B)')
        if b == 0:
            raise LAError('Деление на ноль.')
        if is_mat(a):
            res = sp.ImmutableMatrix((a / b).applyfunc(simp))
            self.log_scale(n[1], n[2], 1 / b, a, res, left=False, div=b)
            return res
        if isinstance(a, Eye):
            return Eye(simp(a.k / b))
        if self.cx and _is_cnum(a) and _is_cnum(b) and (not sp.im(b).is_zero):
            return self.cx.div(n[1], n[2], a, b)
        return simp(a / b)


    def ev_pow(self, n):
        base = self.ev(n[1])
        ex = self.scalar_of(n[2])
        if isinstance(base, Eye):
            return Eye(simp(base.k ** ex)) if ex.is_Integer else Eye(simp(base.k ** ex))
        if not is_mat(base):
            if self.cx and _is_cnum(base) and ex.is_Integer and not sp.im(base).is_zero:
                return self.cx.pow(n[1], base, int(ex))
            if base == sp.E and self.cx and _is_cnum(ex) and not sp.im(ex).is_zero:
                return self.cx.euler(ex)
            return simp(base ** ex)
        if base.rows != base.cols:
            raise Undefined('возводить в степень можно только квадратную матрицу (а здесь %s)' % shape_txt(base))
        if ex.is_Integer:
            e = int(ex)
            if e < 0:
                inv = self.inverse(n[1], base)
                return self.mat_power(('inv', n[1]), inv, -e)
            if e == 0:
                return sp.ImmutableMatrix(sp.eye(base.rows))
            return self.mat_power(n[1], base, e)
        if ex.free_symbols:
            return self.mat_power_symbolic(n[1], base, ex)
        raise LAError('Показатель степени матрицы должен быть целым числом или буквой (n).')

    def mat_power(self, nb, A, e):
        from la_det import explain_power
        return explain_power(self, nb, A, e)

    def mat_power_symbolic(self, nb, A, ex):
        from la_det import explain_power_symbolic
        return explain_power_symbolic(self, nb, A, ex)

    def inverse(self, nb, A):
        from la_det import inverse_brief
        return inverse_brief(self, nb, A)


    def ev_T(self, n):
        v = self.ev(n[1])
        if isinstance(v, Eye):
            return v
        if not is_mat(v):
            return v
        res = sp.ImmutableMatrix(v.T)
        if self.steps is not None and not self.shapes_only:
            from la_fmt import MATH, TEXT
            self.steps.add('Транспонирование ' + _short(n),
                           TEXT('Строки становятся столбцами: (Aᵀ)ᵢⱼ = aⱼᵢ, размер %s → %s.'
                                % (shape_txt(v), shape_txt(res))),
                           MATH(node_mml(n), mo('='), mat(res)), topic='transpose')
        return res

    def ev_inv(self, n):
        v = self.ev(n[1])
        if is_mat(v):
            return self.inverse(n[1], v)
        if isinstance(v, Eye):
            return Eye(1 / v.k)
        if v == 0:
            raise LAError('У нуля нет обратного.')
        return simp(1 / v)

    def ev_det(self, n):
        v = self.ev(n[1])
        if not is_mat(v):
            raise Undefined('определитель вычисляют только у квадратной матрицы')
        if v.rows != v.cols:
            raise Undefined('определитель есть только у квадратной матрицы, а здесь %s' % shape_txt(v))
        from la_det import det_brief
        return det_brief(self, n[1], v)

    def ev_abs(self, n):
        v = self.ev(n[1])
        if is_mat(v):
            return self.ev_det(('det', n[1]))
        if self.cx and _is_cnum(v):
            return self.cx.modulus(n[1], v)
        return simp(sp.Abs(v))

    def ev_rank(self, n):
        v = self.ev(n[1])
        if not is_mat(v):
            raise Undefined('ранг считают у матрицы')
        return sp.Integer(v.rank(simplify=True))

    def ev_trace(self, n):
        v = self.ev(n[1])
        if not is_mat(v) or v.rows != v.cols:
            raise Undefined('след есть только у квадратной матрицы')
        return simp(v.trace())

    def ev_call(self, n):
        fname, arg = n[1], n[2]
        var, body = self.funcs[fname]
        v = self.ev(arg)
        if is_mat(v):
            from la_det import explain_poly_of_matrix
            return explain_poly_of_matrix(self, fname, var, body, arg, v)
        return simp(body.subs(var, v))

    def ev_nroot(self, n):
        raise LAError('Все корни n-й степени — это отдельная задача; запишите просто «кор[n](z)».')

    def ev_fn(self, n):
        name, args = n[1], n[2]
        vals = [self.ev(a) for a in args]
        if any(is_mat(v) for v in vals):
            raise Undefined('функцию «%s» нельзя применить к матрице' % name)
        x = vals[0]
        if name == 'conj':
            if self.cx and _is_cnum(x):
                return self.cx.conj(args[0], x)
            return simp(sp.conjugate(x))
        if name in ('arg',):
            if self.cx and _is_cnum(x):
                return self.cx.arg(args[0], x)
            return sp.arg(x)
        if name == 're':
            return simp(sp.re(x))
        if name == 'im':
            return simp(sp.im(x))
        if name == 'exp' and self.cx and _is_cnum(x) and not sp.im(x).is_zero:
            return self.cx.euler(x)
        f = {'sin': sp.sin, 'cos': sp.cos, 'tan': sp.tan, 'cot': sp.cot, 'asin': sp.asin,
             'acos': sp.acos, 'atan': sp.atan, 'acot': sp.acot, 'sinh': sp.sinh, 'cosh': sp.cosh,
             'tanh': sp.tanh, 'sqrt': sp.sqrt, 'exp': sp.exp, 'ln': sp.log,
             'lg': lambda t: sp.log(t, 10)}.get(name)
        if f is None:
            raise LAError('Неизвестная функция «%s».' % name)
        return simp(f(*vals))


    def log_add(self, n, vals, res):
        if self.steps is None or self.shapes_only:
            return
        from la_fmt import MATH, TEXT
        r, c = res.shape
        blocks = [TEXT('Матрицы одного размера (%s) складываются поэлементно.' % shape_txt(res))]
        if r * c <= 16 and len(vals) <= 4:
            mats = []
            for s, v, t in vals:
                M = v.of(r) if isinstance(v, Eye) else v
                mats.append((s, M))
            entries = [[_sum_mml([(s, M[i, j]) for s, M in mats]) for j in range(c)] for i in range(r)]
            blocks.append(MATH(node_mml(n), mo('='), mat(entries_matrix(entries), cell=lambda x: x)))
            blocks.append(MATH(mo('='), mat(res)))
        else:
            blocks.append(MATH(node_mml(n), mo('='), mat(res)))
        self.steps.add('Сумма ' + _short(n), *blocks, topic='mat_lin')

    def log_scale(self, na, nb, k, M, res, left=True, div=None):
        if self.steps is None or self.shapes_only:
            return
        from la_fmt import MATH, TEXT
        node = ('div', na, nb) if div is not None else (('mul', [na, nb]) if left else ('mul', [na, nb]))
        if div is not None:
            txt = 'Делим каждый элемент матрицы на %s.' % _plain(div)
        else:
            txt = 'Умножаем каждый элемент матрицы на %s.' % _plain(k)
        self.steps.add('Умножение на число: ' + _short(node), TEXT(txt),
                       MATH(node_mml(node), mo('='), mat(res)), topic='mat_lin')

    def log_matmul(self, na, nb, A, B, res):
        if self.steps is None or self.shapes_only:
            return
        from la_fmt import MATH, TEXT
        m, n = A.shape
        p = B.shape[1]
        node = ('mul', (list(na[1]) if na[0] == 'mul' else [na]) + [nb])
        blocks = [TEXT('%s · %s: столбцов у первой матрицы %d, строк у второй %d — произведение '
                       'определено, его размер %d×%d. Элемент cᵢⱼ — «i-я строка на j-й столбец».'
                       % (shape_txt(A), shape_txt(B), n, n, m, p))]
        lhs = row(_mml_operand(na, A), mo('·'), _mml_operand(nb, B))
        if m * p <= 16 and n <= 4:
            entries = [[_dot_mml(A.row(i), B.col(j)) for j in range(p)] for i in range(m)]
            blocks.append(MATH(lhs, mo('='), mat(entries_matrix(entries), cell=lambda x: x)))
            blocks.append(MATH(mo('='), mat(res)))
        else:
            blocks.append(MATH(lhs, mo('='), mat(res)))
        self.steps.add('Произведение ' + _short(node), *blocks, topic='mat_mult')


def _mml_operand(node, M):
    if node[0] in ('name', 'mat'):
        return node_mml(node) if node[0] == 'mat' else mat(M)
    return mat(M)


def entries_matrix(entries):
    return entries


class _Grid(list):
    pass


def _sum_mml(terms):
    parts = []
    for j, (s, v) in enumerate(terms):
        neg = (s < 0)
        body = ms(v)
        from la_fmt import is_neg
        if j == 0:
            parts.append(row(mo('−'), _wrap(v)) if neg else body)
        else:
            parts.append(mo('−' if neg else '+'))
            parts.append(_wrap(v))
    return row(*parts)


def _wrap(v):
    return msp(v)


def _dot_mml(r, c):
    parts = []
    for j in range(len(r)):
        if j:
            parts.append(mo('+'))
        parts.append(row(msp(r[j]), mo('·'), msp(c[j])))
    return row(*parts)


def _short(n):
    """Короткая текстовая запись узла для заголовков шагов."""
    k = n[0]
    if k == 'name':
        return n[1]
    if k == 'num':
        return _plain(n[1])
    if k == 'sym':
        return str(n[1])
    if k == 'E':
        return 'E'
    if k == 'mat':
        return '[матрица]'
    if k == 'add':
        s = ''
        for j, (sg, t) in enumerate(n[1]):
            body = _short(t)
            if j == 0:
                s += ('−' if sg < 0 else '') + body
            else:
                s += (' − ' if sg < 0 else ' + ') + body
        return s
    if k == 'mul':
        parts = []
        for f in n[1]:
            t = _short(f)
            parts.append('(' + t + ')' if f[0] == 'add' else t)
        return ''.join(parts) if all(f[0] in ('name', 'num', 'sym', 'E', 'T', 'inv', 'pow') for f in n[1]) \
            else '·'.join(parts)
    if k == 'div':
        return _short(n[1]) + '/' + _short(n[2])
    if k == 'pow':
        b = _short(n[1])
        if n[1][0] not in ('name', 'num', 'sym', 'E'):
            b = '(' + b + ')'
        return b + '^' + _short(n[2])
    if k == 'T':
        b = _short(n[1])
        return (b if n[1][0] == 'name' else '(' + b + ')') + 'ᵀ'
    if k == 'inv':
        b = _short(n[1])
        return (b if n[1][0] == 'name' else '(' + b + ')') + '⁻¹'
    if k == 'det':
        return 'det ' + _short(n[1])
    if k == 'call':
        return '%s(%s)' % (n[1], _short(n[2]))
    if k == 'abs':
        return '|' + _short(n[1]) + '|'
    if k == 'fn':
        return '%s(%s)' % (n[1], ', '.join(_short(a) for a in n[2]))
    return '…'


def _plain(v):
    from la_fmt import plain
    return plain(v)


def _real_num(n):
    """Узел — действительное число без переменных и без i (кор(3), син(пи/7), 2/3…)."""
    k = n[0]
    if k == 'num':
        return n[1] != sp.I and n[1].is_real is not False
    if k == 'fn':
        return n[1] not in ('conj', 'arg', 're', 'im') and all(_real_num(a) for a in n[2])
    if k in ('div', 'pow'):
        return _real_num(n[1]) and _real_num(n[2])
    if k == 'mul':
        return all(_real_num(f) for f in n[1])
    if k == 'add':
        return all(_real_num(t) for _, t in n[1])
    return False


def _imag_part(n):
    """b·i, i·b или i."""
    if n == ('num', sp.I):
        return True
    if n[0] == 'mul':
        fs = n[1]
        return sum(1 for f in fs if f == ('num', sp.I)) == 1 and all(_real_num(f) for f in fs if f != ('num', sp.I))
    return False


def _cx_literal(n, depth=0):
    """Запись вида a + bi / bi (a, b — действительные числа)."""
    if _real_num(n) or _imag_part(n):
        return True
    if n[0] == 'add' and len(n[1]) <= 2:
        return all(_real_num(t) or _imag_part(t) for _, t in n[1])
    return False


def _is_cnum(v):
    return isinstance(v, sp.Basic) and not is_mat(v) and v.is_number


def simp(e):
    """Упрощение элемента: точная арифметика, без потери вида выражения."""
    e = sp.sympify(e)
    if e.is_Rational:
        return e
    if e.is_number:
        if e.has(sp.I):
            r = sp.expand(sp.radsimp(e))
            return r
        r = sp.nsimplify(e) if e.is_Float else e
        return sp.radsimp(r) if r.has(sp.Pow) else r
    if e.has(sp.sin, sp.cos, sp.tan, sp.cot):
        return sp.trigsimp(sp.factor_terms(sp.cancel(e)))
    r = sp.cancel(e)
    if r.has(sp.I):
        r = sp.expand(r)
    if r.is_Add or r.is_Mul:
        ex = sp.expand(r) if not r.as_numer_denom()[1].free_symbols else r
        if len(str(ex)) <= len(str(r)):
            r = ex
    return r
