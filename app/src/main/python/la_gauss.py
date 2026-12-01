
"""
Линейная алгебра в «Кванте»: метод Гаусса и всё, что на нём построено.

Elim — приведение матрицы к ступенчатому и каноническому виду элементарными
преобразованиями строк по алгоритму из лекции 3 (самый левый ненулевой столбец →
ненулевой элемент наверх → ведущая единица → нули ниже → повторить; затем нули
над ведущими единицами). Каждая операция записывается как С₂ → С₂ − 2·С₁.

На Elim построены: решение систем (общее решение, частное решение + связанная
однородная система, ФСР, параметр в правой части), канонический вид, ранг
(в том числе с параметром λ), линейная зависимость, модель Леонтьева,
матричные уравнения AX = C.
"""
import re
from functools import reduce

import sympy as sp

from la_fmt import (LAError, Steps, Out, MATH, TEXT, FORMULA, TABLE, mat, vec, ms, msp, mi, mn, mo,
                    mt, row, msub, mfrac, paren, fence, SP, TILDE, EQ, plain, mat_plain, is_neg,
                    op_swap, op_scale, op_add, op_comb, sub_digits, sym_mml, var_text, name_mml)
from la_parse import simp, LAMBDA






def iszero(e):
    e = sp.sympify(e)
    if e == 0:
        return True
    if e.is_number:
        return bool(sp.simplify(e) == 0) if not e.is_Rational else False
    return sp.simplify(e) == 0


def is_const(e):
    return sp.sympify(e).is_number


def _gcd(a, b):
    try:
        g = sp.gcd(a, b)
    except Exception:
        g = sp.Integer(1)
    if g == 0:
        g = sp.Integer(1)
    if is_neg(g):
        g = -g
    return g


def natkey(s):
    s = str(s)
    order = 'xyztuvw'
    m = re.fullmatch(r'([A-Za-zα-ω]+)(\d*)', s)
    if m:
        base, d = m.group(1), m.group(2)
        pos = order.index(base) if base in order else 10 + ord(base[0])
        return (pos, base, int(d) if d else -1)
    return (100, s, 0)






class Elim:
    """Элементарные преобразования строк с журналом.

    mode = 'system' — ведущие единицы (ступенчатый вид из лекции);
           'det'    — без умножения строк (только перестановки и Сᵢ + k·Сⱼ), учёт знака;
           'rank'   — без дробей: Сᵢ → p·Сᵢ − a·Сⱼ, сокращение строк на общий множитель.
    """

    def __init__(self, M, ncoef=None, bar=None, mode='system'):
        M = sp.Matrix(M)
        self.M = [[simp(x) for x in M.row(i)] for i in range(M.rows)]
        self.m, self.n = M.rows, M.cols
        self.nc = self.n if ncoef is None else ncoef
        self.bar = bar
        self.mode = mode
        self.phases = []
        self.cur = None
        self.pivots = []
        self.conds = []
        self.sign = 1
        self.bad_row = None


    def phase(self, title, topic='step_form'):
        self.cur = {'title': title, 'lines': [], 'topic': topic}
        self.phases.append(self.cur)

    def line(self, ops, note=None, hl=()):
        self.cur['lines'].append({'ops': ops, 'M': sp.Matrix(self.M), 'note': note, 'hl': set(hl)})

    def matrix(self):
        return sp.Matrix(self.M)


    def swap(self, i, j):
        self.M[i], self.M[j] = self.M[j], self.M[i]
        self.sign = -self.sign

    def scale(self, i, k):
        self.M[i] = [simp(k * x) for x in self.M[i]]

    def add(self, i, k, j):
        self.M[i] = [simp(a + k * b) for a, b in zip(self.M[i], self.M[j])]

    def comb(self, i, a, k, j):
        self.M[i] = [simp(a * x + k * y) for x, y in zip(self.M[i], self.M[j])]


    def choose(self, cand, c, r):
        M = self.M
        num = [i for i in cand if is_const(M[i][c])]
        if num:
            for t in (1, -1):
                if r in num and M[r][c] == t:
                    return r
                for i in num:
                    if M[i][c] == t:
                        return i
            ints = [i for i in num if M[i][c].is_Integer]
            best = None
            for i in ints:
                for j in ints:
                    if i == j:
                        continue
                    a, b = M[i][c], M[j][c]
                    for t in (1, -1):
                        k = (a - t) / b
                        if k.is_Integer and k != 0 and abs(k) <= 3:
                            cost = (i != r, abs(k))
                            if best is None or cost < best[0]:
                                best = (cost, i, k, j)
            if best and self.mode != 'rank':
                _, i, k, j = best
                self.add(i, -k, j)
                self.line([op_add(i, -k, j)],
                          'Чтобы не появлялись дроби, получаем в столбце %d элемент %s '
                          '(прибавление строки, умноженной на число).' % (c + 1, plain(M[i][c])),
                          hl={(i, c)})
                return i

            def key(i):
                v = M[i][c]
                return (0 if v.is_Integer else 1, abs(v) if v.is_real else 10 ** 9, i != r)
            return min(num, key=key)
        return min(cand, key=lambda i: (sp.count_ops(M[i][c]), i != r))


    def forward(self):
        r = 0
        M = self.M
        for c in range(self.nc):
            if r >= self.m:
                break
            cand = [i for i in range(r, self.m) if not iszero(M[i][c])]
            if not cand:
                continue
            self.phase('Столбец %d: ведущий элемент в строке %d' % (c + 1, r + 1))
            p = self.choose(cand, c, r)
            M = self.M
            if p != r:
                self.swap(r, p)
                self.line([op_swap(r, p)], 'Переставляем строки, чтобы ненулевой элемент оказался наверху '
                          'оставшейся части столбца %d.' % (c + 1), hl={(r, c)})
            piv = self.M[r][c]
            if not is_const(piv):
                self.conds.append(piv)
            if self.mode == 'system' and piv != 1:
                self.scale(r, 1 / piv)
                self.line([op_scale(r, 1 / piv)], 'Делаем ведущий элемент равным 1 (умножаем строку на 1/%s).'
                          % plain(piv) if not (piv == -1) else 'Делаем ведущий элемент равным 1 (умножаем строку на −1).',
                          hl={(r, c)})
            ops = []
            for i in range(r + 1, self.m):
                a = self.M[i][c]
                if iszero(a):
                    continue
                piv = self.M[r][c]
                if self.mode == 'rank':
                    q = simp(a / piv)
                    if is_const(q) and (q.is_Integer or not (is_const(a) and is_const(piv))) and \
                            (is_const(piv) or q.is_Integer):
                        self.add(i, -q, r)
                        ops.append(op_add(i, -q, r))
                    else:
                        g = _gcd(piv, a)
                        pa, qa = simp(piv / g), simp(a / g)
                        self.comb(i, pa, -qa, r)
                        ops.append(op_comb(i, pa, -qa, r))
                else:
                    q = simp(a / piv)
                    self.add(i, -q, r)
                    ops.append(op_add(i, -q, r))
            if ops:
                self.line(ops, 'Получаем нули под ведущим элементом.', hl={(r, c)})
            if self.mode == 'rank':
                self._reduce_rows(r + 1)
            self.pivots.append((r, c))
            r += 1
            if self.mode == 'system' and self.bar is not None:
                bad = self._inconsistent()
                if bad is not None:
                    self.bad_row = bad
                    return
        if self.mode == 'system' and self.bar is not None:
            self.bad_row = self._inconsistent()

    def _reduce_rows(self, start):
        ops = []
        for i in range(start, self.m):
            vals = self.M[i]
            if all(v.is_Integer for v in vals) and any(v != 0 for v in vals):
                g = reduce(sp.igcd, [int(v) for v in vals if v != 0])
                lead = next(v for v in vals if v != 0)
                if lead < 0 and all(v <= 0 for v in vals):
                    g = -g
                if g not in (1,):
                    self.scale(i, sp.Rational(1, g))
                    ops.append(op_scale(i, sp.Rational(1, g)))
        if ops:
            self.line(ops, 'Сокращаем строки на общий множитель — так проще считать.')

    def _inconsistent(self):
        for i in range(self.m):
            coef = self.M[i][:self.nc]
            rhs = self.M[i][self.nc:]
            if all(iszero(x) for x in coef) and any(is_const(x) and not iszero(x) for x in rhs):
                return i
        return None


    def backward(self):
        if not self.pivots:
            return
        self.phase('Обратный ход: нули над ведущими единицами', topic='canon_form')
        for r, c in reversed(self.pivots):
            if self.mode != 'system':
                piv = self.M[r][c]
                if piv != 1:
                    self.scale(r, 1 / piv)
                    self.line([op_scale(r, 1 / piv)], 'Делаем ведущий элемент равным 1.', hl={(r, c)})
            ops = []
            for i in range(r):
                a = self.M[i][c]
                if iszero(a):
                    continue
                self.add(i, -a, r)
                ops.append(op_add(i, -a, r))
            if ops:
                self.line(ops, 'Получаем нули над ведущей единицей в столбце %d.' % (c + 1), hl={(r, c)})
        if not self.cur['lines']:
            self.phases.pop()


    def to_steps(self, steps, start_title=None, start_note=None, show_start=True, start_topic='elem_ops'):
        if show_start:
            steps.add(start_title or 'Исходная матрица',
                      TEXT(start_note) if start_note else None,
                      MATH(mat(sp.Matrix(self._initial), bar=self.bar)) if hasattr(self, '_initial') else None,
                      topic=start_topic)
        for ph in self.phases:
            blocks = []
            for ln in ph['lines']:
                if ln['note']:
                    blocks.append(TEXT(ln['note']))
                blocks.append(FORMULA(',   '.join(ln['ops'])))
                blocks.append(MATH(TILDE, mat(ln['M'], bar=self.bar, hl=ln['hl'])))
            if blocks:
                steps.add(ph['title'], *blocks, topic=ph['topic'])

    def run(self, canonical=True):
        self._initial = sp.Matrix(self.M)
        self.forward()
        if canonical and self.bad_row is None:
            self.backward()
        return self


def rank_of_echelon(E, ncols=None):
    E = sp.Matrix(E)
    nc = E.cols if ncols is None else ncols
    return sum(1 for i in range(E.rows) if any(not iszero(E[i, j]) for j in range(nc)))






def split_equations(text):
    from la_parse import split_top
    parts = split_top(text, ';\n')
    if len(parts) == 1 and parts[0].count('=') > 1:
        raw = split_top(parts[0], ',')
        parts = []
        for p in raw:
            if '=' in p or not parts:
                parts.append(p)
            else:
                parts[-1] += '.' + p
    out = []
    for p in parts:
        p = re.sub(r'(\d),(\d)', r'\1.\2', p)
        if p.strip():
            out.append(p.strip())
    return out


PARAM_NAMES = {'λ', 'α', 'β', 'μ', 'a', 'b', 'c', 'd', 'k', 'm', 'p', 'q'}


def parse_system(text, unknowns=None):
    """Текст системы → (A, b, переменные, параметры, исходные уравнения (l, r))."""
    from la_parse import parse_expr, Evaluator
    eqs = split_equations(text)
    if not eqs:
        raise LAError('Не нашёл уравнений.')
    ev = Evaluator({}, {})
    rels = []
    for e in eqs:
        if '=' not in e:
            raise LAError('В уравнении «%s» нет знака «=».' % e)
        l, r = e.split('=', 1)
        L = ev.scalar_of(parse_expr(l))
        Rr = ev.scalar_of(parse_expr(r))
        rels.append((L, Rr))
    syms = set()
    for L, Rr in rels:
        syms |= (L - Rr).free_symbols
    if unknowns:
        vars_ = [sp.Symbol(v) for v in unknowns]
    else:
        idx = [s for s in syms if re.fullmatch(r'[a-z]\d+', s.name)]
        if idx:
            vars_ = idx
        else:
            pref = [s for s in syms if s.name in 'xyztuvw' and len(s.name) == 1]
            vars_ = pref if pref else [s for s in syms if s.name not in ('λ', 'α', 'β', 'μ')]
    vars_ = sorted(set(vars_), key=natkey)
    if not vars_:
        raise LAError('Не нашёл неизвестных (используйте латинские буквы: x, y, z или x1, x2, …).')
    params = sorted(syms - set(vars_), key=lambda s: s.name)
    rows, rhs = [], []
    for L, Rr in rels:
        ex = sp.expand(L - Rr)
        try:
            P = sp.Poly(ex, *vars_)
        except sp.PolynomialError:
            raise LAError('Система не линейная относительно %s.' % ', '.join(map(var_text, vars_)))
        if P.total_degree() > 1:
            raise LAError('Система не линейная: есть произведения или степени неизвестных.')
        rows.append([simp(ex.coeff(v)) for v in vars_])
        rhs.append(simp(-ex.subs({v: 0 for v in vars_})))
    return sp.Matrix(rows), sp.Matrix(rhs), vars_, params, rels


def dec_mml(v):
    """Значение; для дробей со знаменателем 2^a·5^b добавляем десятичную запись."""
    v = sp.sympify(v)
    m = ms(v)
    if v.is_Rational and not v.is_Integer:
        q = int(v.q)
        while q % 2 == 0:
            q //= 2
        while q % 5 == 0:
            q //= 5
        if q == 1:
            d = sp.Float(v, 30)
            txt = ('%s' % sp.nsimplify(v)).replace('/', ':')
            dec = format(sp.Rational(v.p, v.q).evalf(30), '').rstrip('0') if False else None
            from decimal import Decimal, getcontext
            getcontext().prec = 50
            dd = (Decimal(int(v.p)) / Decimal(int(v.q))).normalize()
            m = row(m, mo('='), mn(str(dd).replace('.', ',')))
    return m


def lin_mml(coeffs, vars_, rhs=None):
    """a₁x₁ + a₂x₂ + … (= b) в MathML."""
    parts = []
    for a, v in zip(coeffs, vars_):
        a = sp.sympify(a)
        if a == 0:
            continue
        neg = is_neg(a)
        k = -a if neg else a
        if parts:
            parts.append(mo('−' if neg else '+'))
        elif neg:
            parts.append(mo('−'))
        if k == 1:
            parts.append(sym_mml(v))
        else:
            parts.append(row(msp(k) if not k.is_Rational else ms(k), sym_mml(v)))
    if not parts:
        parts.append(mn(0))
    if rhs is not None:
        parts += [mo('='), ms(rhs)]
    return row(*parts)


def system_mml(A, b, vars_):
    rows = ''.join('<mtr><mtd style="text-align:left">%s</mtd></mtr>' % lin_mml(A.row(i), vars_, b[i])
                   for i in range(A.rows))
    return row('<mo stretchy="true" fence="true" form="prefix">{</mo>',
               '<mtable columnalign="left">%s</mtable>' % rows)


def system_mml_rels(rels):
    rows = ''.join('<mtr><mtd style="text-align:left">%s</mtd></mtr>' % row(ms(l), mo('='), ms(r))
                   for l, r in rels)
    return row('<mo stretchy="true" fence="true" form="prefix">{</mo>',
               '<mtable columnalign="left">%s</mtable>' % rows)


def param_symbols(vars_, k):
    names = [n for n in ['s', 't', 'u', 'v', 'w', 'p', 'q'] if n not in {str(v) for v in vars_}]
    if len(names) >= k:
        return [sp.Symbol(n) for n in names[:k]]
    return [sp.Symbol('c%d' % (i + 1)) for i in range(k)]






def read_canonical(R, nc, vars_):
    """По каноническому виду (A|b): ведущие/свободные, общее решение, p и ФСР."""
    pivots = []
    for i in range(R.rows):
        for j in range(nc):
            if not iszero(R[i, j]):
                pivots.append((i, j))
                break
    lead = [j for _, j in pivots]
    free = [j for j in range(nc) if j not in lead]
    params = param_symbols(vars_, len(free))
    sol = {}
    for j, t in zip(free, params):
        sol[vars_[j]] = t
    for i, j in pivots:
        e = R[i, nc] if R.cols > nc else sp.Integer(0)
        for f, t in zip(free, params):
            e -= R[i, f] * t
        sol[vars_[j]] = simp(e)
    p = sp.Matrix([simp(sol[v].subs({t: 0 for t in params})) for v in vars_])
    basis = []
    for t in params:
        basis.append(sp.Matrix([simp(sp.diff(sol[v], t)) for v in vars_]))
    return lead, free, params, sol, p, basis


def int_scale(v):
    """Вектор с дробями → пропорциональный целочисленный (для ФСР)."""
    dens = [sp.fraction(sp.nsimplify(x))[1] for x in v if x.is_Rational]
    if len(dens) != len(v):
        return v, 1
    L = reduce(sp.ilcm, [int(d) for d in dens], 1)
    w = v * L
    g = reduce(sp.igcd, [int(x) for x in w if x != 0], 0) or 1
    return (w / g).applyfunc(simp), sp.Rational(L, g)


def solve_system_out(out, A, b, vars_, params=(), title_input='Система', rels=None, steps=None,
                     homogeneous_fsr=None, show_input=True, extra_note=None):
    """Полное решение СЛУ методом Гаусса с пояснениями. Возвращает словарь итогов."""
    A = sp.Matrix(A)
    b = sp.Matrix(b)
    n = A.cols
    homog = all(iszero(x) for x in b)
    if homogeneous_fsr is None:
        homogeneous_fsr = homog
    st = steps or Steps()
    if show_input:
        out.pod(title_input, MATH(system_mml(A, b, vars_)),
                plain='; '.join(plain(sum(A[i, j] * vars_[j] for j in range(n))) + ' = ' + plain(b[i])
                                for i in range(A.rows)))
    Ab = A.row_join(b)
    st.add('Расширенная матрица системы',
           TEXT('Записываем коэффициенты при %s и через черту — свободные члены. '
                'Дальше работаем только со строками этой матрицы (элементарные преобразования '
                'не меняют множество решений).' % ', '.join(var_text(v) for v in vars_)),
           MATH(paren(row(mi('A'), mo('|'), mi('b'))), mo('='), mat(Ab, bar=n)), topic='slu')
    if extra_note:
        st.add(*extra_note)
    E = Elim(Ab, ncoef=n, bar=n, mode='system').run(canonical=True)
    E.to_steps(st, show_start=False)
    R = E.matrix()
    res = {'R': R, 'conds': E.conds}

    rank_A = rank_of_echelon(R, n)

    zero_rows = [i for i in range(R.rows) if all(iszero(R[i, j]) for j in range(n))]
    rhs_conds = [R[i, n] for i in zero_rows if not iszero(R[i, n])]
    if E.bad_row is not None or (rhs_conds and all(is_const(c) for c in rhs_conds)):
        i = E.bad_row if E.bad_row is not None else zero_rows[0]
        st.add('Вывод: система несовместна',
               TEXT('Строка %d означает уравнение 0 = %s — это невозможно. По теореме Кронекера — Капелли: '
                    'ранг матрицы системы меньше ранга расширенной матрицы.' % (i + 1, plain(R[i, n]))),
               MATH(row(mi('rank'), SP, mi('A'), mo('='), mn(rank_A), mo('&lt;'), mi('rank'), SP,
                        paren(row(mi('A'), mo('|'), mi('b'))), mo('='), mn(rank_A + 1))), topic='kk')
        out.pod('Ответ', TEXT('Система несовместна — решений нет.'), plain='решений нет')
        out.steps(st)
        res['kind'] = 'none'
        return res
    if rhs_conds:

        pars = sorted(set().union(*[c.free_symbols for c in rhs_conds]), key=lambda s: s.name)
        sols = sp.solve(rhs_conds, pars, dict=True)
        conds_txt = ', '.join(plain(c) + ' = 0' for c in rhs_conds)
        if not sols:
            st.add('Вывод', TEXT('Нулевые строки дают условия %s, которые не выполняются ни при каких '
                                 'значениях параметра — система несовместна.' % conds_txt), topic='kk')
            out.pod('Ответ', TEXT('Система несовместна при любых значениях параметра.'))
            out.steps(st)
            res['kind'] = 'none'
            return res
        sub = sols[0]
        sub_txt = ', '.join('%s = %s' % (k, plain(v)) for k, v in sub.items())
        st.add('Условие совместности',
               TEXT('Строки, где слева одни нули, дают уравнения 0 = %s. Значит, система совместна, '
                    'только если %s, то есть при %s. При остальных значениях — несовместна '
                    '(rank A < rank (A|b)).' % (', '.join(plain(c) for c in rhs_conds), conds_txt, sub_txt)),
               topic='kk')
        R = R.subs(sub).applyfunc(simp)
        st.add('Подставляем %s' % sub_txt, MATH(mat(R, bar=n)), topic='canon_form')
        res['param_sub'] = sub

    lead, free, pars, sol, p, basis = read_canonical(R, n, vars_)
    rank_ext = rank_A
    st.add('Ранги и число решений',
           MATH(row(mi('rank'), SP, mi('A'), mo('='), mi('rank'), SP, paren(row(mi('A'), mo('|'), mi('b'))),
                    mo('='), mn(rank_A))),
           TEXT('Ранги равны — система совместна (теорема Кронекера — Капелли). Неизвестных n = %d. %s'
                % (n, 'Ранг равен n — решение единственное.' if rank_A == n else
                   'Ранг меньше n — решений бесконечно много, свободных (неведущих) переменных: %d.'
                   % (n - rank_A))), topic='kk')
    sub_note = ''
    if 'param_sub' in res:
        sub_note = ' при ' + ', '.join('%s = %s' % (k, plain(v)) for k, v in res['param_sub'].items())
    if not free:
        lines = [MATH(sym_mml(v), mo('='), dec_mml(sol[v])) for v in vars_]
        st.add('Решение', TEXT('В каноническом виде каждая строка — это готовое значение переменной.'),
               *lines, topic='canon_form')
        check = (A * p - b).applyfunc(simp)
        if 'param_sub' in res:
            check = check.subs(res['param_sub']).applyfunc(simp)
        st.add('Проверка', TEXT('Подставляем решение в систему: A·x = b.'),
               MATH(mi('A'), mo('·'), vec(p), mo('='), vec((A * p).applyfunc(simp)), mo('='), mi('b'),
                    mt('  ✓' if all(iszero(x) for x in check) else '')), topic='slu')
        out.pod('Ответ' + sub_note, *[MATH(sym_mml(v), mo('='), dec_mml(sol[v])) for v in vars_],
                plain='; '.join('%s = %s' % (var_text(v), plain(sol[v])) for v in vars_))
        res['kind'] = 'one'
        res['solution'] = p
        out.steps(st)
        return res

    lead_txt = ', '.join(var_text(vars_[j]) for j in lead)
    free_txt = ', '.join(var_text(vars_[j]) for j in free)
    st.add('Ведущие и неведущие переменные',
           TEXT('Ведущие переменные (столбцы с ведущими единицами): %s. Неведущие (свободные): %s — '
                'они могут быть любыми, обозначим их параметрами: %s.'
                % (lead_txt, free_txt, ', '.join('%s = %s' % (var_text(vars_[j]), t) for j, t in zip(free, pars)))),
           *[MATH(sym_mml(vars_[j]), mo('='), ms(t)) for j, t in zip(free, pars)], topic='slu_general')
    st.add('Выражаем ведущие переменные',
           TEXT('Каждая ненулевая строка канонического вида: ведущая переменная + коэффициенты × '
                'свободные = правая часть. Переносим свободные вправо.'),
           *[MATH(sym_mml(vars_[j]), mo('='), ms(sol[vars_[j]])) for j in lead], topic='slu_general')
    xv = sp.Matrix(vars_)
    vec_parts = [vec(p)] if not all(iszero(x) for x in p) else []
    for t, v in zip(pars, basis):
        if vec_parts:
            vec_parts.append(mo('+'))
        vec_parts.append(row(ms(t), mo('·'), vec(v)))
    if not vec_parts:
        vec_parts = [vec(p)]
    st.add('Общее решение в векторной форме',
           TEXT('x = p + ' + ' + '.join('%s·v%s' % (t, sub_digits(k + 1)) for k, t in enumerate(pars)) +
                ': p — частное решение (все параметры равны 0), а ' +
                ' + '.join('%s·v%s' % (t, sub_digits(k + 1)) for k, t in enumerate(pars)) +
                ' — общее решение связанной однородной системы Ax = 0.' if not homog else
                'Система однородная: x = ' + ' + '.join('%s·v%s' % (t, sub_digits(k + 1)) for k, t in enumerate(pars)) + '.'),
           MATH(vec(xv), mo('='), *vec_parts), topic='slu_general')
    checks = []
    if not homog:
        Ap = (A * p).applyfunc(simp)
        checks.append(MATH(mi('A'), mi('p'), mo('='), vec(Ap), mo('='), mi('b'),
                           mt('  ✓' if all(iszero(x) for x in (Ap - b).subs(res.get('param_sub', {}))) else '')))
    for k, v in enumerate(basis):
        Av = (A * v).applyfunc(simp)
        checks.append(MATH(mi('A'), msub(mi('v'), mn(k + 1)), mo('='), vec(Av),
                           mt('  ✓' if all(iszero(x) for x in Av) else '')))
    st.add('Проверка', TEXT('Частное решение должно удовлетворять Ap = b, а векторы vₖ — однородной '
                            'системе: Avₖ = 0.'), *checks, topic='slu_general')
    fsr = []
    if homogeneous_fsr:
        for v in basis:
            w, k = int_scale(v)
            fsr.append(w)
        st.add('Фундаментальная система решений',
               TEXT('ФСР — %d линейно независимых решения однородной системы (n − rank A = %d − %d). '
                    'Векторы можно умножать на ненулевые числа — для удобства избавляемся от дробей.'
                    % (len(fsr), n, rank_A)),
               MATH(*sum(([row(msub(mi('v'), mn(k + 1)), mo('='), vec(w))] + ([mo(',')] if k + 1 < len(fsr) else [])
                          for k, w in enumerate(fsr)), [])), topic='fsr')
    blocks = [MATH(sym_mml(vars_[j]), mo('='), ms(sol[vars_[j]])) for j in lead]
    blocks.append(TEXT(', '.join(var_text(vars_[j]) for j in free) + ' — любые (параметры ' +
                       ', '.join(str(t) for t in pars) + ').'))
    blocks.append(MATH(vec(xv), mo('='), *vec_parts))
    out.pod('Общее решение' + sub_note, *blocks,
            plain='; '.join('%s = %s' % (var_text(vars_[j]), plain(sol[vars_[j]])) for j in lead))
    if fsr:
        out.pod('ФСР', MATH(*sum(([row(msub(mi('v'), mn(k + 1)), mo('='), vec(w))] +
                                   ([mo(',')] if k + 1 < len(fsr) else []) for k, w in enumerate(fsr)), [])),
                plain='; '.join(mat_plain(w.T) for w in fsr))
    res.update(kind='many', p=p, basis=basis, params=pars, lead=lead, free=free, fsr=fsr)
    out.steps(st)
    return res


def classify(A, b):
    """Короткий итог для частных значений параметров."""
    A = sp.Matrix(A)
    b = sp.Matrix(b)
    rA = A.rank(simplify=True)
    rAb = A.row_join(b).rank(simplify=True)
    if rA < rAb:
        return 'несовместна'
    if rA == A.cols:
        sol = A.gauss_jordan_solve(b)[0]
        return 'единственное решение ' + mat_plain(sol.T)
    return 'бесконечно много решений (свободных переменных: %d)' % (A.cols - rA)


def gauss_command(out, text, homogeneous=False):
    text = text.strip()
    if text.startswith('[') or text.startswith('('):
        from la_parse import parse_expr, Evaluator
        node = parse_expr(text)
        M = Evaluator({}, {}).ev(node)
        if not isinstance(M, sp.MatrixBase):
            raise LAError('Ожидалась матрица.')
        bar = node[2] if node[0] == 'mat' and len(node) > 2 else None
        if bar is None:
            if homogeneous:
                A, b = M, sp.zeros(M.rows, 1)
            else:
                return canonical_command(out, M, text_input=True)
        else:
            A, b = M[:, :bar], M[:, bar:]
            if b.cols != 1:
                return canonical_command(out, M, bar=bar, text_input=True)
        vars_ = [sp.Symbol('x%d' % (j + 1)) for j in range(A.cols)]
        return solve_system_out(out, A, b, vars_, homogeneous_fsr=homogeneous or None)
    A, b, vars_, params, rels = parse_system(text)
    if homogeneous and not all(iszero(x) for x in b):
        st = Steps()
        st.add('Связанная однородная система',
               TEXT('Для ФСР берём однородную систему с теми же коэффициентами и нулевыми правыми частями.'),
               topic='fsr')
        b = sp.zeros(A.rows, 1)
        return solve_system_out(out, A, b, vars_, params, steps=st, homogeneous_fsr=True)
    if any(not is_const(x) for x in A):
        return param_matrix_system(out, A, b, vars_, params)
    return solve_system_out(out, A, b, vars_, params)


def param_matrix_system(out, A, b, vars_, params):
    """Параметры в коэффициентах: общий случай + особые значения."""
    st = Steps()
    if A.rows == A.cols:
        from la_det import det_explain
        out.pod('Система', MATH(system_mml(A, b, vars_)))
        st.add('Определитель матрицы системы',
               TEXT('Коэффициенты зависят от параметров. Найдём Δ = det A: при Δ ≠ 0 решение '
                    'единственное (метод Крамера).'), MATH(mi('Δ'), mo('='), mat(A, delim='||')), topic='cramer')
        d = det_explain(A, st, name='Δ', show_matrix=False)
        d = sp.factor(d)
        special = _special_values(d, params)
        return cramer_out(out, A, b, vars_, st, delta=d, special=special, show_input=False)
    res = solve_system_out(out, A, b, vars_, params, steps=st)
    return res


def _special_values(expr, params):
    vals = []
    if iszero(expr):
        return vals
    for p in params:
        if expr.has(p):
            try:
                for r in sp.solve(expr, p):
                    vals.append({p: r})
            except Exception:
                pass
    return vals[:6]






def cramer_command(out, text):
    A, b, vars_, params, rels = parse_system(text)
    if A.rows != A.cols:
        raise LAError('Метод Крамера применим только к квадратным системам (уравнений столько же, '
                      'сколько неизвестных). Используйте «гаусс».')
    return cramer_out(out, A, b, vars_)


def cramer_out(out, A, b, vars_, st=None, delta=None, special=None, show_input=True):
    from la_det import det_explain
    n = A.rows
    if show_input:
        out.pod('Система', MATH(system_mml(A, b, vars_)))
    st = st or Steps()
    if delta is None:
        st.add('Главный определитель Δ',
               TEXT('Метод Крамера: Δ = det A, где A — матрица коэффициентов. Если Δ ≠ 0, '
                    'то xᵢ = Δᵢ/Δ.'), MATH(mi('Δ'), mo('='), mat(A, delim='||')), topic='cramer')
        delta = sp.factor(det_explain(A, st, name='Δ', show_matrix=False))
        if special is None and not is_const(delta):
            special = _special_values(delta, sorted(delta.free_symbols, key=lambda s: s.name))
    if iszero(delta):
        st.add('Δ = 0', TEXT('Главный определитель равен нулю — метод Крамера неприменим. '
                             'Решаем методом Гаусса.'), topic='cramer')
        out.steps(st)
        return solve_system_out(out, A, b, vars_, show_input=False)
    deltas = []
    for i in range(n):
        Ai = A.copy()
        Ai[:, i] = b
        st.add('Определитель Δ%s' % sub_digits(i + 1),
               TEXT('Заменяем %d-й столбец (коэффициенты при %s) столбцом свободных членов.'
                    % (i + 1, var_text(vars_[i]))),
               MATH(msub(mi('Δ'), mn(i + 1)), mo('='), mat(Ai, delim='||', col_hl=(i,))), topic='cramer')
        d = det_explain(Ai, st, name='Δ' + sub_digits(i + 1), show_matrix=False)
        deltas.append(sp.factor(d))
    sols = [simp(sp.factor(d / delta)) for d in deltas]
    st.add('Находим неизвестные', *[MATH(sym_mml(v), mo('='), mfrac(msub(mi('Δ'), mn(i + 1)), mi('Δ')), mo('='),
                                         mfrac(ms(deltas[i]), ms(delta)), mo('='), ms(sols[i]))
                                    for i, v in enumerate(vars_)], topic='cramer')
    cond = ''
    if not is_const(delta):
        cond = ' (при Δ = %s ≠ 0)' % plain(delta)
    out.pod('Ответ' + cond, *[MATH(sym_mml(v), mo('='), ms(s)) for v, s in zip(vars_, sols)],
            plain='; '.join('%s = %s' % (var_text(v), plain(s)) for v, s in zip(vars_, sols)))
    if special:
        rows = []
        for sub in special:
            Asub = A.subs(sub).applyfunc(simp)
            bsub = b.subs(sub).applyfunc(simp)
            rows.append([', '.join('%s = %s' % (k, plain(v)) for k, v in sub.items()), classify(Asub, bsub)])
        st.add('Особые значения параметров',
               TEXT('При значениях, где Δ = 0, формулы Крамера не работают — исследуем систему методом Гаусса '
                    '(сравниваем ранги A и (A|b)).'),
               TABLE(['Значение', 'Система'], rows), topic='kk')
        out.pod('Когда Δ = 0', TABLE(['Значение', 'Система'], rows))
    out.steps(st)
    return sols






def canonical_command(out, M, bar=None, text_input=False):
    M = sp.Matrix(M)
    out.pod('Матрица', MATH(mat(M, bar=bar)), plain=mat_plain(M))
    st = Steps()
    st.add('Цель', TEXT('Приводим матрицу к ступенчатому виду (прямой ход метода Гаусса), а затем — '
                        'к каноническому (нули над ведущими единицами).'),
           MATH(mat(M, bar=bar)), topic='step_form')
    E = Elim(M, ncoef=M.cols, bar=bar, mode='system').run(canonical=True)
    E.to_steps(st, show_start=False)
    R = E.matrix()
    r = len(E.pivots)
    out.pod('Канонический вид', MATH(mat(R, bar=bar, hl=set(E.pivots))), plain=mat_plain(R))
    lead = ', '.join(str(c + 1) for _, c in E.pivots)
    st.add('Итог', TEXT('Ведущие единицы стоят в столбцах %s. Ненулевых строк: %d, значит rank = %d.'
                        % (lead or '—', r, r)), topic='canon_form')
    out.pod('Ранг', MATH(mi('rank'), mo('='), mn(r)), plain=str(r))
    if bar is None and M.cols >= 2:
        A = M[:, :-1]
        last_pivot = any(c == M.cols - 1 for _, c in E.pivots)
        st.add('Если это расширенная матрица (A|b)',
               TEXT('Последний столбец — свободные члены. ' +
                    ('В последнем столбце есть ведущая единица — строка (0 … 0 | 1), система несовместна.'
                     if last_pivot else 'Ведущих единиц в последнем столбце нет — система совместна.')),
               topic='kk')
    out.steps(st)
    return R


def rank_command(out, M, method='gauss'):
    M = sp.Matrix(M)
    params = sorted(M.free_symbols, key=lambda s: s.name)
    out.pod('Матрица', MATH(mat(M)), plain=mat_plain(M))
    if method == 'minors' and not params:
        return rank_minors(out, M)
    st = Steps()
    st.add('Метод', TEXT('Элементарные преобразования не меняют ранг. Приводим матрицу к ступенчатому виду; '
                         'ранг равен числу ненулевых строк.'), MATH(mat(M)), topic='rank_gauss')
    E = Elim(M, mode='rank').run(canonical=False)
    E.to_steps(st, show_start=False)
    R = E.matrix()
    r = len(E.pivots)
    if not params:
        st.add('Считаем ненулевые строки', MATH(mat(R, hl=set(E.pivots))),
               TEXT('Ненулевых строк: %d. Значит rank = %d.' % (r, r)), topic='rank_gauss')
        out.pod('Ответ', MATH(mi('rank'), SP, mi('A'), mo('='), mn(r)), plain=str(r))
        out.steps(st)
        return r

    crit = []
    for c in E.conds:
        for p in params:
            if c.has(p):
                for v in sp.solve(sp.factor(c), p):
                    if v not in crit:
                        crit.append(v)
    p = params[0]
    st.add('Ведущие элементы с параметром',
           TEXT('Ведущими оказались элементы, зависящие от %s: %s. Пока они не равны нулю, '
                'ненулевых строк %d. Отдельно рассмотрим значения, при которых они обращаются в ноль: %s.'
                % (p, '; '.join(plain(sp.factor(c)) for c in E.conds), r,
                   ', '.join('%s = %s' % (p, plain(v)) for v in crit) or 'таких нет')),
           MATH(mat(R, hl=set(E.pivots))), topic='rank_gauss')
    rows = [['%s ∉ {%s}' % (p, '; '.join(plain(v) for v in crit)) if crit else 'любое', str(r)]]
    for v in crit:
        Ms = M.subs(p, v).applyfunc(simp)
        Es = Elim(Ms, mode='rank').run(canonical=False)
        rs = len(Es.pivots)
        sub = Steps()
        Es.to_steps(sub, show_start=False)
        st.add('Случай %s = %s' % (p, plain(v)),
               TEXT('Подставляем значение в исходную матрицу и снова приводим к ступенчатому виду.'),
               MATH(mat(Ms)),
               *[b for it in sub.items for b in it['blocks']],
               TEXT('Ненулевых строк: %d — rank = %d.' % (rs, rs)), topic='rank_gauss')
        rows.append(['%s = %s' % (p, plain(v)), str(rs)])
    if len({b for _, b in rows}) == 1:
        st.add('Итог', TEXT('Во всех случаях ранг одинаковый: rank = %s при любом %s.' % (rows[0][1], p)),
               topic='rank_gauss')
        out.pod('Ответ', MATH(mi('rank'), SP, mi('A'), mo('='), mn(rows[0][1])),
                TEXT('при любом значении %s' % p), plain=rows[0][1])
    else:
        out.pod('Ответ', TABLE([str(p), 'rank'], rows), plain='; '.join('%s: %s' % (a, b) for a, b in rows))
    out.steps(st)
    return rows


def rank_minors(out, M):
    """Метод окаймляющих миноров с перечислением вычисленных миноров."""
    import itertools
    st = Steps()
    m, n = M.shape
    st.add('Метод окаймляющих миноров',
           TEXT('Ищем ненулевой минор и окаймляем его: добавляем по одной строке и столбцу. '
                'Если все окаймляющие миноры равны нулю — порядок найденного минора и есть ранг.'),
           topic='rank_border')
    start = None
    for i in range(m):
        for j in range(n):
            if not iszero(M[i, j]):
                start = ([i], [j])
                break
        if start:
            break
    if not start:
        st.add('Нулевая матрица', TEXT('Все элементы равны нулю, rank = 0.'), topic='rank_def')
        out.pod('Ответ', MATH(mi('rank'), SP, mi('A'), mo('='), mn(0)), plain='0')
        out.steps(st)
        return 0
    R, C = start
    st.add('Минор 1-го порядка', TEXT('Берём ненулевой элемент a%s%s = %s.' % (sub_digits(R[0] + 1),
                                                                             sub_digits(C[0] + 1), plain(M[R[0], C[0]]))),
           MATH(mat(M, hl={(R[0], C[0])})), topic='rank_def')
    count = 0
    while len(R) < min(m, n):
        found = None
        tried = []
        for i in range(m):
            if i in R:
                continue
            for j in range(n):
                if j in C:
                    continue
                rr, cc = sorted(R + [i]), sorted(C + [j])
                sub = M.extract(rr, cc)
                d = simp(sub.det())
                count += 1
                tried.append((rr, cc, sub, d))
                if not iszero(d):
                    found = (rr, cc, d)
                    break
            if found:
                break
        k = len(R) + 1
        blocks = []
        for rr, cc, sub, d in tried[-8:]:
            blocks.append(MATH(msub(mi('M'), mt('стр. %s; ст. %s' % (','.join(str(x + 1) for x in rr),
                                                                  ','.join(str(x + 1) for x in cc)))),
                               mo('='), mat(sub, delim='||'), mo('='), ms(d)))
        if len(tried) > 8:
            blocks.insert(0, TEXT('Проверено окаймляющих миноров: %d (показаны последние 8).' % len(tried)))
        if found:
            R, C = found[0], found[1]
            st.add('Окаймляющие миноры %d-го порядка' % k, *blocks,
                   TEXT('Нашёлся ненулевой минор %d-го порядка — продолжаем окаймлять его.' % k),
                   MATH(mat(M, hl={(i, j) for i in R for j in C})), topic='rank_border')
        else:
            st.add('Окаймляющие миноры %d-го порядка' % k, *blocks,
                   TEXT('Все окаймляющие миноры равны нулю. Значит, rank = %d, а найденный минор '
                        '%d-го порядка — базисный.' % (len(R), len(R))), topic='rank_border')
            break
    r = len(R)
    out.pod('Ответ', MATH(mi('rank'), SP, mi('A'), mo('='), mn(r)), plain=str(r))
    out.pod('Базисный минор', TEXT('Строки %s, столбцы %s' % (', '.join(str(x + 1) for x in R),
                                                              ', '.join(str(x + 1) for x in C))),
            MATH(mat(M.extract(R, C), delim='||'), mo('='), ms(simp(M.extract(R, C).det()))))
    out.steps(st)
    return r






def dependence_command(out, vectors):
    vs = [sp.Matrix(v) for v in vectors]
    if len({v.rows for v in vs}) != 1:
        raise LAError('У векторов разная длина.')
    k = len(vs)
    names = [msub(mi('a'), mn(i + 1)) for i in range(k)]
    out.pod('Векторы', *[MATH(names[i], mo('='), mat(vs[i].T)) for i in range(k)],
            plain='; '.join(mat_plain(v.T) for v in vs))
    M = reduce(lambda a, b: a.row_join(b), vs)
    st = Steps()
    st.add('Составляем матрицу',
           TEXT('Записываем векторы столбцами. Векторы линейно независимы ⇔ ранг этой матрицы равен '
                'их количеству (%d). Канонический вид покажет и ранг, и как зависимые векторы выражаются '
                'через базисные.' % k),
           MATH(mat(M)), topic='lin_dep')
    E = Elim(M, mode='system').run(canonical=True)
    E.to_steps(st, show_start=False)
    R = E.matrix()
    piv = [c for _, c in E.pivots]
    r = len(piv)
    if r == k:
        st.add('Вывод', TEXT('rank = %d = числу векторов — векторы линейно независимы.' % r), topic='lin_dep')
        out.pod('Ответ', TEXT('Векторы линейно независимы (rank = %d).' % r), plain='независимы')
        out.steps(st)
        return
    exprs = []
    for j in range(k):
        if j in piv:
            continue
        parts = []
        for t, (ri, c) in enumerate(E.pivots):
            coef = R[ri, j]
            if iszero(coef):
                continue
            neg = is_neg(coef)
            if parts:
                parts.append(mo('−' if neg else '+'))
            elif neg:
                parts.append(mo('−'))
            a = -coef if neg else coef
            parts.append(row(ms(a), names[c]) if a != 1 else names[c])
        exprs.append(MATH(names[j], mo('='), *(parts or [mn(0)])))
    basis_txt = ', '.join('a' + sub_digits(c + 1) for c in piv)
    st.add('Вывод', TEXT('rank = %d < %d — векторы линейно зависимы. Базис системы: %s (столбцы с ведущими '
                         'единицами). Коэффициенты небазисного столбца в каноническом виде — это '
                         'коэффициенты его разложения по базисным векторам.' % (r, k, basis_txt)),
           *exprs, topic='lin_dep')
    out.pod('Ответ', TEXT('Векторы линейно зависимы (rank = %d < %d). Базис: %s.' % (r, k, basis_txt)), *exprs,
            plain='зависимы')
    out.steps(st)






def leontief_command(out, C, d):
    C = sp.Matrix(C)
    d = sp.Matrix(d)
    n = C.rows
    if C.rows != C.cols or d.rows != n:
        raise LAError('Нужна квадратная матрица потребления C и вектор спроса d той же размерности.')
    out.pod('Модель Леонтьева', MATH(mi('C'), mo('='), mat(C), mo(','), SP, mi('d'), mo('='), vec(d)))
    st = Steps()
    st.add('Уравнение межотраслевого баланса',
           TEXT('Выпуск x идёт на промежуточное потребление Cx и на внешний спрос d: x = Cx + d, '
                'то есть (E − C)x = d.'), topic='leontief')
    L = (sp.eye(n) - C).applyfunc(simp)
    st.add('Матрица Леонтьева E − C', MATH(mi('E'), mo('−'), mi('C'), mo('='), mat(L)), topic='leontief')
    vars_ = [sp.Symbol('x%d' % (i + 1)) for i in range(n)]
    sub_out = Out()
    res = solve_system_out(sub_out, L, d, vars_, steps=st, show_input=False)
    if res.get('kind') != 'one':
        out.pods += sub_out.pods
        return
    x = res['solution']
    st = Steps()
    ok = all(v >= 0 for v in x)
    Cx = (C * x).applyfunc(simp)
    st.add('Экономический смысл',
           TEXT('Все объёмы выпуска неотрицательны — план выполним.' if ok else
                'Есть отрицательные объёмы — такой спрос модель обеспечить не может.'),
           MATH(mi('C'), mi('x'), mo('='), vec(Cx), mt('  — промежуточный спрос')),
           MATH(mi('x'), mo('−'), mi('C'), mi('x'), mo('='), vec((x - Cx).applyfunc(simp)), mo('='), mi('d'), mt(' ✓')),
           topic='leontief')
    out.pod('Производственный вектор', MATH(mi('x'), mo('='), vec(x)), plain=mat_plain(x.T))
    out.pods += [p for p in sub_out.pods if p['title'] == 'Решение по шагам']
    out.pod('Промежуточный спрос', MATH(mi('C'), mi('x'), mo('='), vec(Cx)))
    out.steps(st, title='Проверка и вывод')
