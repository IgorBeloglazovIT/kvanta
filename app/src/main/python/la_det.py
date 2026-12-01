
"""
Линейная алгебра в «Кванте»: определители, обратные матрицы, степени,
многочлены от матриц, виды матриц, знак члена определителя, упрощение
выражений с обратными матрицами и матричные уравнения.
"""
import itertools
import re

import sympy as sp

from la_fmt import (LAError, Steps, Out, MATH, TEXT, FORMULA, TABLE, mat, vec, ms, msp, mi, mn, mo, mt,
                    row, msub, msup, mfrac, paren, fence, SP, EQ, plain, mat_plain, is_neg, sub_digits,
                    sup_digits, soft, name_mml)
from la_parse import simp, is_mat, Undefined, _short, node_mml
from la_gauss import Elim, iszero, is_const, _gcd


def _lab(name):
    """Подпись определителя: det A, Δ, Δ₁."""
    if name.startswith('Δ') or name.startswith('|'):
        return mi(name)
    if re.fullmatch(r'[A-Za-z][A-Za-z0-9]*', name):
        return row(mi('det'), SP, name_mml(name))
    return row(mi('det'), SP, paren(mt(name)))


def nice(e):
    """Итоговый вид символьного результата: раскрытый или разложенный — что короче."""
    e = simp(e)
    if e.is_number or not e.free_symbols:
        return e
    ex = sp.expand(e)
    fa = sp.factor(ex)
    if e.has(sp.sin, sp.cos):
        t = sp.trigsimp(ex)
        return t
    return fa if sp.count_ops(fa) < sp.count_ops(ex) else ex






def _prod_mml(vals):
    parts = []
    for j, v in enumerate(vals):
        if j:
            parts.append(mo('·'))
        parts.append(msp(v))
    return row(*parts)


def _signed_sum(terms):
    """terms: [(знак, mathml)] → «a + b − c»."""
    parts = []
    for j, (s, m) in enumerate(terms):
        if j == 0:
            parts.append(row(mo('−'), m) if s < 0 else m)
        else:
            parts += [mo('−' if s < 0 else '+'), m]
    return row(*parts) if parts else mn(0)


def _num_sum(vals):
    """Список чисел → «168 − 16 + 40»."""
    parts = []
    for j, v in enumerate(vals):
        neg = is_neg(v)
        a = -v if neg else v
        if j == 0:
            parts.append(row(mo('−'), msp(a)) if neg else ms(a))
        else:
            parts += [mo('−' if neg else '+'), msp(a)]
    return row(*parts)


def _lines(M):
    """Строки и столбцы как (тип, номер, вектор)."""
    n = M.rows
    out = [('строка', i, list(M.row(i))) for i in range(n)]
    out += [('столбец', j, list(M.col(j))) for j in range(n)]
    return out


def _proportional(u, v):
    """Пропорциональны ли векторы (v ≠ 0); возвращает коэффициент u = k·v."""
    if all(iszero(x) for x in v):
        return None
    for a, b in itertools.combinations(range(len(u)), 2):
        if not iszero(sp.expand(u[a] * v[b] - u[b] * v[a])):
            return None
    j = next(t for t in range(len(v)) if not iszero(v[t]))
    return simp(u[j] / v[j])


def property_zero(M, st, lab, show=False):
    """Определитель равен нулю по свойствам 2, 4, 6 или после одного Стᵢ + Стⱼ."""
    n = M.rows
    head = MATH(lab, mo('='), mat(M, delim='||')) if show else None
    for kind, i, vals in _lines(M):
        if all(iszero(x) for x in vals):
            st.add('Нулевая %s' % kind, head, TEXT('%s %d состоит из нулей — по свойству 2 определитель равен 0.'
                                            % (kind.capitalize(), i + 1)),
                   MATH(lab, mo('='), mn(0)), topic='det_props')
            return True
    for kind in ('строка', 'столбец'):
        L = [x for x in _lines(M) if x[0] == kind]
        for (_, i, u), (_, j, v) in itertools.combinations(L, 2):
            k = _proportional(u, v)
            if k is not None:
                what = 'одинаковые (свойство 4)' if k == 1 else 'пропорциональны: %s %d = %s · %s %d (свойство 6)' % (
                    kind, i + 1, plain(k), kind, j + 1)
                st.add('Свойство определителя', head, TEXT('%s %d и %d %s, поэтому определитель равен 0.'
                                                      % (('Строки' if kind == 'строка' else 'Столбцы'),
                                                         i + 1, j + 1, what)),
                       MATH(lab, mo('='), mn(0)), topic='det_props')
                return True
    if n >= 3 and M.free_symbols:
        for kind in ('столбец', 'строка'):
            L = [x for x in _lines(M) if x[0] == kind]
            for (_, i, u), (_, j, v) in itertools.permutations(L, 2):
                if i > j:
                    continue
                s = [simp(a + b) for a, b in zip(u, v)]
                for (_, k, w) in L:
                    if k in (i, j):
                        continue
                    c = _proportional(s, w)
                    if c is not None:
                        L2 = 'Ст' if kind == 'столбец' else 'С'
                        M2 = M.copy()
                        if kind == 'столбец':
                            M2[:, i] = sp.Matrix(s)
                        else:
                            M2[i, :] = sp.Matrix([s])
                        st.add('Свойства определителя', head,
                               TEXT('Прибавим к %s %d %s %d: %s%s → %s%s + %s%s (свойство 9 — определитель не меняется).'
                                    % (kind == 'столбец' and 'столбцу' or 'строке', i + 1,
                                       kind == 'столбец' and 'столбец' or 'строку', j + 1,
                                       L2, sub_digits(i + 1), L2, sub_digits(i + 1), L2, sub_digits(j + 1))),
                               MATH(lab, mo('='), mat(M2, delim='||', col_hl=(i,) if kind == 'столбец' else ())),
                               TEXT('Теперь %s %d равен(а) %s, умноженному(ой) на %s %d — они пропорциональны, '
                                    'по свойству 6 определитель равен 0.' % (kind, i + 1, plain(c), kind, k + 1)),
                               MATH(lab, mo('='), mn(0)), topic='det_props')
                        return True
    return False


def det2(M, st, lab, show=True):
    a, b, c, d = M[0, 0], M[0, 1], M[1, 0], M[1, 1]
    val = nice(a * d - b * c)
    p1, p2 = simp(a * d), simp(b * c)
    blocks = [TEXT('Определитель 2-го порядка: произведение элементов главной диагонали минус '
                   'произведение элементов побочной.'),
              MATH(lab, mo('='), *([mat(M, delim='||'), mo('=')] if show else []), _prod_mml([a, d]), mo('−'),
                   _prod_mml([b, c]))]
    mid = sp.expand(p1 - p2)
    if p1.free_symbols or p2.free_symbols:
        blocks.append(MATH(mo('='), msp(p1) if not is_neg(p1) else ms(p1), mo('−'), msp(p2), mo('='), ms(mid)))
        if sp.simplify(mid - val) == 0 and val != mid:
            blocks.append(MATH(mo('='), ms(val)))
    else:
        blocks.append(MATH(mo('='), _num_sum([p1, -p2]), mo('='), ms(val)))
    st.add('Определитель 2×2', *blocks, topic='det_23')
    return val


def det3_triangles(M, st, lab, show=False):
    a = lambda i, j: M[i - 1, j - 1]
    plus = [(a(1, 1), a(2, 2), a(3, 3)), (a(1, 2), a(2, 3), a(3, 1)), (a(1, 3), a(2, 1), a(3, 2))]
    minus = [(a(1, 3), a(2, 2), a(3, 1)), (a(1, 1), a(2, 3), a(3, 2)), (a(1, 2), a(2, 1), a(3, 3))]
    terms = [(1, _prod_mml(t)) for t in plus] + [(-1, _prod_mml(t)) for t in minus]
    vals = [simp(sp.Mul(*t)) for t in plus] + [simp(-sp.Mul(*t)) for t in minus]
    val = nice(sum(vals))
    blocks = [TEXT('Правило треугольников: со знаком «+» — главная диагональ и два треугольника с основаниями, '
                   'параллельными ей; со знаком «−» — побочная диагональ и два треугольника вдоль неё.'),
              MATH(lab, mo('='), *([mat(M, delim='||')] if show else [_signed_sum(terms[:3])]))]
    if show:
        blocks.append(MATH(mo('='), _signed_sum(terms[:3])))
    blocks.append(MATH(mo('−'), paren(_signed_sum([(1, m) for _, m in terms[3:]]))))
    if any(v.free_symbols for v in vals):
        blocks.append(MATH(mo('='), _num_sum([v for v in vals if not iszero(v)] or [sp.Integer(0)])))
        ex = sp.expand(sum(vals))
        blocks.append(MATH(mo('='), ms(ex)))
        if val != ex:
            blocks.append(MATH(mo('='), ms(val)))
    else:
        blocks.append(MATH(mo('='), _num_sum(vals), mo('='), ms(val)))
    st.add('Определитель 3×3 по правилу треугольников', *blocks, topic='det_23')
    return val


def _best_line(M):
    """Строка/столбец с наибольшим числом нулей; при равенстве — где есть буквы (их удобно оставить)."""
    best = None
    n = M.rows
    for kind, i, vals in _lines(M):
        zeros = sum(1 for x in vals if iszero(x))
        letters = sum(1 for x in vals if not is_const(x))
        key = (zeros, letters, kind == 'строка', -i)
        if best is None or key > best[0]:
            best = (key, kind, i)
    return best[1], best[2], best[0][0]


def _letter_line(M):
    """Строка/столбец, где все буквенные элементы, а остальное — числа."""
    n = M.rows
    cells = [(i, j) for i in range(n) for j in range(n) if not is_const(M[i, j])]
    if not cells:
        return None
    rows_ = {i for i, _ in cells}
    cols_ = {j for _, j in cells}
    if len(rows_) == 1:
        return ('строка', rows_.pop())
    if len(cols_) == 1:
        return ('столбец', cols_.pop())
    return None


def det_expand(M, st, lab, kind, k, depth=0):
    n = M.rows
    elems = [(k, j) if kind == 'строка' else (j, k) for j in range(n)]
    terms_f = []
    for i, j in elems:
        terms_f.append(row(msub(mi('a'), mn('%d%d' % (i + 1, j + 1))), msub(mi('A'), mn('%d%d' % (i + 1, j + 1)))))
    blocks = [TEXT('Раскладываем по %s %d: det A = Σ aᵢⱼ·Aᵢⱼ, где Aᵢⱼ = (−1)^(i+j)·Mᵢⱼ — алгебраическое '
                   'дополнение, Mᵢⱼ — минор (вычёркиваем i-ю строку и j-й столбец). Слагаемые с нулевыми '
                   'элементами пропадают.' % ('строке' if kind == 'строка' else 'столбцу', k + 1)),
              MATH(lab, mo('='), row(*(sum((([mo('+')] if t else []) + [x] for t, x in enumerate(terms_f)), []) or [mn(0)])))]
    total = sp.Integer(0)
    summ = []
    for i, j in elems:
        a = M[i, j]
        if iszero(a):
            continue
        minor = M.copy()
        minor.row_del(i)
        minor.col_del(j)
        mval = nice(minor.det(method='berkowitz')) if minor.rows > 0 else sp.Integer(1)
        s = (-1) ** (i + j)
        A_ij = simp(s * mval)
        sign_m = row(msup(paren(row(mo('−'), mn(1))), mn(i + j + 2)))
        note = ''
        if minor.rows == 2:
            note_m = row(mo('='), _prod_mml([minor[0, 0], minor[1, 1]]), mo('−'), _prod_mml([minor[0, 1], minor[1, 0]]))
        else:
            note_m = ''
        blocks.append(MATH(msub(mi('A'), mn('%d%d' % (i + 1, j + 1))), mo('='), sign_m, mo('·'),
                           mat(minor, delim='||'), mo('='), mn('+1') if s > 0 else row(mo('−'), mn(1)), mo('·'),
                           paren(ms(mval)) if is_neg(mval) or mval.is_Add else ms(mval), mo('='), ms(A_ij)))
        total += a * A_ij
        summ.append((a, A_ij))
    val = nice(total)
    expr_parts = []
    for t, (a, A_ij) in enumerate(summ):
        if t:
            expr_parts.append(mo('+'))
        expr_parts.append(row(msp(a), mo('·'), msp(A_ij)))
    blocks.append(MATH(lab, mo('='), row(*expr_parts) if expr_parts else mn(0), mo('='), ms(val)))
    if any(minor_n > 2 for minor_n in [n - 1]):
        blocks.insert(1, TEXT('Миноры порядка %d вычисляем по правилу треугольников.' % (n - 1)) if n == 4 else None)
    st.add('Разложение по %s %d' % ('строке' if kind == 'строка' else 'столбцу', k + 1), *blocks,
           topic='det_expand')
    return val


def det_gauss(M, st, lab):
    E = Elim(M, mode='det').run(canonical=False)
    st.add('Приводим к треугольному виду',
           TEXT('Используем свойство 9 (Сᵢ → Сᵢ + k·Сⱼ не меняет определитель) и свойство 3 '
                '(перестановка строк меняет знак).'), MATH(lab, mo('='), mat(M, delim='||')),
           topic='det_gauss')
    sub = Steps()
    E.to_steps(sub, show_start=False)
    for it in sub.items:
        it['blocks'] = [dict(b, v=b['v'].replace('<mo fence="true" stretchy="true" form="prefix">(</mo>',
                                                    '<mo fence="true" stretchy="true" form="prefix">|</mo>')
                             .replace('<mo fence="true" stretchy="true" form="postfix">)</mo>',
                                      '<mo fence="true" stretchy="true" form="postfix">|</mo>'))
                        if b['t'] == 'math' else b for b in it['blocks']]
        it['topic'] = 'det_gauss'
        st.add(it['title'], *it['blocks'], topic='det_gauss')
    T = E.matrix()
    n = M.rows
    diag = [T[i, i] for i in range(n)]
    swaps = E.sign
    val = nice(swaps * sp.Mul(*diag))
    blocks = [TEXT('Матрица треугольная — по свойству 10 определитель равен произведению диагональных элементов' +
                   (', а из-за нечётного числа перестановок строк меняем знак.' if swaps < 0 else '.')),
              MATH(lab, mo('='), row(mo('−')) if swaps < 0 else mt(''), _prod_mml(diag), mo('='), ms(val))]
    st.add('Произведение диагонали', *blocks, topic='det_props')
    return val


def det_explain(M, st, name='A', method=None, show_matrix=True, line=None):
    M = sp.Matrix(M)
    n = M.rows
    if n != M.cols:
        raise LAError('Определитель есть только у квадратной матрицы (а здесь %d×%d).' % M.shape)
    lab = _lab(name)
    if show_matrix and (n >= 4 or line is not None or method in ('gauss', 'expand')):
        st.add('Определитель %d-го порядка' % n, MATH(lab, mo('='), mat(M, delim='||')), topic='det_def')
        show_matrix = False
    if n == 1:
        return M[0, 0]
    if method is None and property_zero(M, st, lab, show_matrix):
        return sp.Integer(0)
    if line is not None:
        return det_expand(M, st, lab, line[0], line[1])
    if n == 2:
        return det2(M, st, lab, show=show_matrix)
    if method == 'gauss':
        return det_gauss(M, st, lab)
    if method == 'expand':
        kind, k, _ = _best_line(M)
        return det_expand(M, st, lab, kind, k)
    if n == 3:
        kind, k, zeros = _best_line(M)
        if method != 'triangles' and zeros >= 2:
            return det_expand(M, st, lab, kind, k)
        return det3_triangles(M, st, lab, show_matrix)
    ll = _letter_line(M)
    if ll:
        return det_expand(M, st, lab, ll[0], ll[1])
    kind, k, zeros = _best_line(M)
    if zeros >= n - 1 or M.free_symbols:
        return det_expand(M, st, lab, kind, k)
    return det_gauss(M, st, lab)


def det_brief(ev, node, M):
    if ev.steps is None or ev.shapes_only:
        return nice(M.det())
    return det_explain(M, ev.steps, name=_short(node) if node[0] == 'name' else 'A')


def det_command(out, M, method=None, line=None, equation=None, name='A'):
    M = sp.Matrix(M)
    out.pod('Матрица', MATH(mat(M, delim='||')), plain=mat_plain(M))
    st = Steps()
    val = det_explain(M, st, name=name, method=method, line=line, show_matrix=False)
    if equation is not None:
        rhs = equation
        syms = sorted((val - rhs).free_symbols, key=lambda s: s.name)
        if not syms:
            ok = iszero(val - rhs)
            out.pod('Ответ', TEXT('Равенство %s.' % ('верно' if ok else 'неверно')))
            out.steps(st)
            return
        v = syms[0]
        eq = sp.expand(val - rhs)
        roots = sp.solve(eq, v)
        st.add('Решаем уравнение', MATH(ms(eq), mo('='), mn(0)),
               TEXT('Корни: ' + (', '.join('%s = %s' % (v, plain(r)) for r in roots) if roots else 'нет')),
               topic='det_23')
        out.pod('Ответ', *[MATH(ms(v), mo('='), ms(r)) for r in roots] if roots else [TEXT('Корней нет')],
                plain='; '.join('%s = %s' % (v, plain(r)) for r in roots))
        out.steps(st)
        return roots
    out.pod('Ответ', MATH(row(mi('det'), SP, mi(name)), mo('='), ms(val)), plain=plain(val))
    out.steps(st)
    return val






_FACT = re.compile(r'a\s*_?\s*\{?\s*([0-9a-zA-Z])\s*,?\s*([0-9a-zA-Z])\s*\}?')


def inversions(seq):
    return [(seq[p], seq[q]) for p in range(len(seq)) for q in range(p + 1, len(seq)) if seq[p] > seq[q]]


def member_command(out, text):
    want = None
    if re.search(r'минус|со\s+знаком\s*[-−]|знаком\s+минус|\(-\)|"-"', text):
        want = -1
    elif re.search(r'плюс|со\s+знаком\s*\+', text):
        want = 1
    body = re.sub(r'(со\s+)?знак\w*\s*(минус|плюс|[-+−])?', ' ', text)
    facts = _FACT.findall(body)
    if len(facts) < 2:
        raise LAError('Запишите множители так: «член a43 a21 a35 a12 a54».')
    n = len(facts)
    st = Steps()
    out.pod('Член определителя', TEXT(' · '.join('a%s%s' % (sub_digits(r) if r.isdigit() else r,
                                                            sub_digits(c) if c.isdigit() else c) for r, c in facts)
                                      + '   (определитель %d-го порядка)' % n))
    letters = sorted({x for f in facts for x in f if not x.isdigit()})
    rows_known = [int(r) for r, c in facts if r.isdigit()]
    cols_known = [int(c) for r, c in facts if c.isdigit()]
    full = set(range(1, n + 1))
    st.add('Что такое член определителя',
           TEXT('Каждый член определителя %d-го порядка — произведение %d элементов, взятых по одному из каждой '
                'строки и каждого столбца. Знак члена: (−1)^r(J), где J — перестановка номеров столбцов, '
                'когда множители упорядочены по номерам строк, r(J) — число инверсий.' % (n, n)),
           topic='det_def')
    if not letters:
        if sorted(rows_known) != list(range(1, n + 1)) or sorted(cols_known) != list(range(1, n + 1)):
            st.add('Проверка', TEXT('Номера строк или столбцов повторяются — это произведение не является '
                                    'членом определителя.'), topic='det_def')
            out.pod('Ответ', TEXT('Не является членом определителя.'))
            out.steps(st)
            return
        _sign_steps(st, out, [(int(r), int(c)) for r, c in facts], n)
        return

    miss_r = sorted(full - set(rows_known))
    miss_c = sorted(full - set(cols_known))
    slots = [(k, pos) for k, f in enumerate(facts) for pos in (0, 1) if not f[pos].isdigit()]
    st.add('Недостающие номера',
           TEXT('Номера строк, которых не хватает: %s; номера столбцов: %s. Неизвестные %s должны их занять.'
                % (', '.join(map(str, miss_r)) or '—', ', '.join(map(str, miss_c)) or '—', ', '.join(letters))),
           topic='det_def')
    rows = []
    good = []
    for vals in itertools.product(range(1, n + 1), repeat=len(letters)):
        sub = dict(zip(letters, vals))
        pairs = [(int(r) if r.isdigit() else sub[r], int(c) if c.isdigit() else sub[c]) for r, c in facts]
        if sorted(p[0] for p in pairs) != list(range(1, n + 1)) or sorted(p[1] for p in pairs) != list(range(1, n + 1)):
            continue
        J = [c for _, c in sorted(pairs)]
        inv = len(inversions(J))
        sgn = 1 if inv % 2 == 0 else -1
        rows.append([', '.join('%s = %d' % kv for kv in sub.items()), '(' + ' '.join(map(str, J)) + ')',
                     str(inv), '+' if sgn > 0 else '−'])
        if want is None or sgn == want:
            good.append((sub, J, inv, sgn))
    st.add('Перебираем варианты', TABLE(['Индексы', 'J (по строкам)', 'r(J)', 'Знак'], rows), topic='det_def')
    if not good:
        out.pod('Ответ', TEXT('Подходящих значений нет.'))
    else:
        out.pod('Ответ', *[TEXT('%s: J = (%s), инверсий %d, знак %s'
                                % (', '.join('%s = %d' % kv for kv in sub.items()), ' '.join(map(str, J)), inv,
                                   '«+»' if sgn > 0 else '«−»')) for sub, J, inv, sgn in good],
                plain='; '.join(', '.join('%s = %d' % kv for kv in g[0].items()) for g in good))
    out.steps(st)


def _sign_steps(st, out, pairs, n):
    srt = sorted(pairs)
    J = [c for _, c in srt]
    st.add('Упорядочиваем по номерам строк',
           TEXT(' · '.join('a%s%s' % (sub_digits(r), sub_digits(c)) for r, c in srt)),
           TEXT('Номера столбцов образуют перестановку J = (%s).' % ' '.join(map(str, J))), topic='det_def')
    inv = inversions(J)
    st.add('Считаем инверсии',
           TEXT('Инверсия — пара, где большее число стоит левее меньшего: ' +
                (', '.join('(%d, %d)' % p for p in inv) if inv else 'таких пар нет') + '.'),
           TEXT('r(J) = %d — перестановка %s.' % (len(inv), 'чётная' if len(inv) % 2 == 0 else 'нечётная')),
           topic='det_def')
    sgn = '+' if len(inv) % 2 == 0 else '−'
    out.pod('Ответ', TEXT('Член входит в определитель со знаком «%s» (r(J) = %d).' % (sgn, len(inv))),
            plain=sgn)
    out.steps(st)






def inverse_explain(M, st, method=None, name='A', check=True):
    M = sp.Matrix(M)
    n = M.rows
    if n != M.cols:
        raise LAError('Обратная матрица бывает только у квадратной матрицы (а здесь %d×%d).' % M.shape)
    method = method or ('adj' if n <= 3 else 'gauss')
    nm = name_mml(name) if re.fullmatch(r'[A-Za-z][A-Za-z0-9]*', name) else mi('A')
    inv_lab = msup(nm, row(mo('−'), mn(1)))
    if method == 'gauss':
        st.add('Метод Гаусса: (A | E)',
               TEXT('Приписываем справа единичную матрицу и элементарными преобразованиями строк '
                    'получаем слева E. Тогда справа окажется A⁻¹.'),
               MATH(paren(row(nm, mo('|'), mi('E'))), mo('='), mat(M.row_join(sp.eye(n)), bar=n)),
               topic='inv_gauss')
        E = Elim(M.row_join(sp.eye(n)), ncoef=n, bar=n, mode='system').run(canonical=True)
        E.to_steps(st, show_start=False)
        if len(E.pivots) < n:
            st.add('Матрица вырожденная', TEXT('Слева получилась нулевая строка — det A = 0, обратной матрицы '
                                               'не существует.'), topic='inv_gauss')
            return None
        inv = E.matrix()[:, n:]
        st.add('Читаем ответ', TEXT('Слева стоит E — значит справа A⁻¹.'), MATH(inv_lab, mo('='), mat(inv)),
               topic='inv_gauss')
    else:
        st.add('Существует ли обратная?', TEXT('Обратная матрица существует только при det A ≠ 0.'),
               topic='inv_def')
        d = det_explain(M, st, name=name if len(name) <= 3 else 'A', show_matrix=True)
        d = nice(d)
        if iszero(d):
            st.add('Матрица вырожденная', TEXT('det A = 0 — матрица вырожденная, обратной не существует.'),
                   topic='inv_def')
            return None
        cof = sp.zeros(n, n)
        blocks = [TEXT('Алгебраические дополнения Aᵢⱼ = (−1)^(i+j)·Mᵢⱼ, где минор Mᵢⱼ — определитель '
                       'без i-й строки и j-го столбца.')]
        for i in range(n):
            for j in range(n):
                minor = M.copy()
                minor.row_del(i)
                minor.col_del(j)
                mv = nice(minor.det()) if minor.rows else sp.Integer(1)
                cof[i, j] = simp((-1) ** (i + j) * mv)
                sgn = mo('+') if (i + j) % 2 == 0 else mo('−')
                if minor.rows == 1:
                    blocks.append(MATH(msub(mi('A'), mn('%d%d' % (i + 1, j + 1))), mo('='), sgn,
                                       msp(minor[0, 0]), mo('='), ms(cof[i, j])))
                elif minor.rows == 2:
                    blocks.append(MATH(msub(mi('A'), mn('%d%d' % (i + 1, j + 1))), mo('='), sgn,
                                       mat(minor, delim='||')))
                    blocks.append(MATH(mo('='), sgn,
                                       paren(row(_prod_mml([minor[0, 0], minor[1, 1]]), mo('−'),
                                                 _prod_mml([minor[0, 1], minor[1, 0]]))),
                                       mo('='), ms(cof[i, j])))
                else:
                    blocks.append(MATH(msub(mi('A'), mn('%d%d' % (i + 1, j + 1))), mo('='), sgn,
                                       mat(minor, delim='||'), mo('='), ms(cof[i, j])))
        st.add('Алгебраические дополнения', *blocks, topic='det_expand')
        adj = cof.T
        st.add('Присоединённая матрица %s*' % (name if len(name) <= 3 else 'A'),
               TEXT('Записываем дополнения транспонированно: дополнения элементов i-й строки A ставим '
                    'в i-й столбец A*.'),
               MATH(msup(nm, mo('*')), mo('='), mat(adj)), topic='inv_adj')
        inv = (adj / d).applyfunc(lambda x: simp(sp.factor(x)) if x.free_symbols else simp(x))
        if inv.free_symbols and inv.has(sp.sin, sp.cos):
            inv = inv.applyfunc(sp.trigsimp)
        nn = name if len(name) <= 3 else 'A'
        st.add('%s⁻¹ = %s* / det %s' % (nn, nn, nn),
               MATH(inv_lab, mo('='), mfrac(mn(1), ms(d)), mo('·'), mat(adj), mo('='), mat(inv)),
               topic='inv_adj')
    if check:
        P = (M * inv).applyfunc(lambda x: sp.trigsimp(sp.simplify(x)) if x.free_symbols else simp(x))
        ok = P == sp.eye(n)
        st.add('Проверка', MATH(nm, mo('·'), inv_lab, mo('='), mat(P), mt('  ✓' if ok else '')),
               TEXT('Получилась единичная матрица — обратная найдена верно.' if ok else ''), topic='inv_def')
    return inv


def inverse_brief(ev, node, M):
    if M.rows != M.cols:
        raise Undefined('обратная бывает только у квадратной матрицы, а здесь %d×%d' % M.shape)
    if ev.steps is None or ev.shapes_only:
        if iszero(M.det()):
            raise LAError('Матрица вырожденная (det = 0) — обратной не существует.')
        return sp.ImmutableMatrix(M.inv().applyfunc(simp))
    inv = inverse_explain(M, ev.steps, name=_short(node) if node[0] == 'name' else 'A', check=False)
    if inv is None:
        raise LAError('Матрица %s вырожденная (det = 0) — обратной не существует.' % _short(node))
    return sp.ImmutableMatrix(inv)


def inverse_command(out, M, method=None, name='A'):
    M = sp.Matrix(M)
    out.pod('Матрица', MATH(name_mml(name), mo('='), mat(M)), plain=mat_plain(M))
    st = Steps()
    inv = inverse_explain(M, st, method=method, name=name)
    if inv is None:
        out.pod('Ответ', TEXT('Матрица вырожденная (det = 0) — обратной не существует.'),
                plain='не существует')
    else:
        out.pod('Обратная матрица', MATH(msup(name_mml(name), row(mo('−'), mn(1))), mo('='), mat(inv)),
                plain=mat_plain(inv))
    out.steps(st)
    if inv is not None and M.rows <= 3 and not M.free_symbols:
        other = 'gauss' if (method or ('adj' if M.rows <= 3 else 'gauss')) == 'adj' else 'adj'
        st2 = Steps()
        inverse_explain(M, st2, method=other, name=name, check=False)
        out.steps(st2, title='Другой способ: ' + ('метод Гаусса (A|E)' if other == 'gauss' else 'присоединённая матрица'))
        out.pods[-1]['open'] = False
    return inv






def _pow_lab(nb, k):
    base = node_mml(nb, None, 4)
    return msup(base, mn(k))


def explain_power(ev, nb, A, e):
    A = sp.Matrix(A)
    if ev.steps is None or ev.shapes_only or e == 1:
        return sp.ImmutableMatrix((A ** e).applyfunc(simp))
    st = ev.steps
    if e <= 4:
        cur = A
        for k in range(2, e + 1):
            nxt = (cur * A).applyfunc(simp)
            blocks = [TEXT('%s = %s · %s (строка на столбец).' % (_short(nb) + sup_digits(k),
                                                                  _short(nb) + (sup_digits(k - 1) if k > 2 else ''),
                                                                  _short(nb)))]
            if A.rows <= 3:
                entries = [[_dot(cur.row(i), A.col(j)) for j in range(A.cols)] for i in range(A.rows)]
                blocks.append(MATH(_pow_lab(nb, k), mo('='), mat(entries, cell=lambda x: x)))
                blocks.append(MATH(mo('='), mat(nxt)))
            else:
                blocks.append(MATH(_pow_lab(nb, k), mo('='), mat(nxt)))
            st.add('Степень %d' % k, *blocks, topic='mat_pow')
            cur = nxt
        return sp.ImmutableMatrix(cur)
    A2 = (A * A).applyfunc(simp)
    A3 = (A2 * A).applyfunc(simp)
    st.add('Первые степени', TEXT('Вычислим A² и A³ и поищем закономерность.'),
           MATH(_pow_lab(nb, 2), mo('='), mat(A2)), MATH(_pow_lab(nb, 3), mo('='), mat(A3)), topic='mat_pow')
    n = sp.Symbol('n', integer=True, positive=True)
    P = soft(lambda: sp.Matrix(A) ** n, 4.0)
    if P is not None:
        P = P.applyfunc(lambda x: sp.simplify(x))
        good = not P.has(sp.Piecewise) and len(str(P)) < 400 and \
            all(iszero(x) for x in (P.subs(n, 2) - A2)) and all(iszero(x) for x in (P.subs(n, 3) - A3))
        if good:
            res = P.subs(n, e).applyfunc(simp)
            st.add('Общая формула', TEXT('Закономерность (проверяется по индукции: Aⁿ⁺¹ = Aⁿ·A):'),
                   MATH(msup(node_mml(nb, None, 4), mi('n')), mo('='), mat(P)),
                   TEXT('Подставляем n = %d.' % e), MATH(_pow_lab(nb, e), mo('='), mat(res)), topic='mat_pow')
            return sp.ImmutableMatrix(res)

    blocks = [TEXT('Возводим в степень последовательным возведением в квадрат: %d = %s.'
                   % (e, ' + '.join(str(1 << b) for b in range(e.bit_length()) if e >> b & 1)))]
    res = sp.eye(A.rows)
    cur = A
    k = 1
    while k <= e:
        if e & k:
            res = (res * cur).applyfunc(simp)
        if k * 2 <= e:
            cur = (cur * cur).applyfunc(simp)
            blocks.append(MATH(_pow_lab(nb, k * 2), mo('='), mat(cur)))
        k *= 2
    blocks.append(MATH(_pow_lab(nb, e), mo('='), mat(res)))
    st.add('Степень %d' % e, *blocks, topic='mat_pow')
    return sp.ImmutableMatrix(res)


def _dot(r, c):
    parts = []
    for j in range(len(r)):
        if j:
            parts.append(mo('+'))
        parts.append(row(msp(r[j]), mo('·'), msp(c[j])))
    return row(*parts)


def explain_power_symbolic(ev, nb, A, ex):
    A = sp.Matrix(A)
    n = sp.Symbol('n', integer=True, positive=True)
    P = soft(lambda: A ** n, 6.0)
    if P is None:
        raise LAError('Не удалось найти общую формулу для степени этой матрицы.')
    P = P.applyfunc(sp.simplify)
    res = P.subs(n, ex).applyfunc(simp)
    if ev.steps is not None and not ev.shapes_only:
        A2 = (A * A).applyfunc(simp)
        A3 = (A2 * A).applyfunc(simp)
        st = ev.steps
        st.add('Первые степени', TEXT('Найдём A² и A³ и заметим закономерность.'),
               MATH(_pow_lab(nb, 2), mo('='), mat(A2)), MATH(_pow_lab(nb, 3), mo('='), mat(A3)), topic='mat_pow')
        st.add('Гипотеза', MATH(msup(node_mml(nb, None, 4), ms(ex)), mo('='), mat(res)), topic='mat_pow')
        Pn1 = P.subs(n, n + 1).applyfunc(sp.simplify)
        PA = (P * A).applyfunc(sp.simplify)
        ok = all(iszero(x) for x in (Pn1 - PA))
        st.add('Доказательство по индукции',
               TEXT('База: при n = 1 формула даёт A. Шаг: предположим, формула верна для n; тогда '
                    'Aⁿ⁺¹ = Aⁿ·A:'),
               MATH(msup(node_mml(nb, None, 4), row(mi('n'), mo('+'), mn(1))), mo('='), mat(P), mo('·'), mat(A),
                    mo('='), mat(PA)),
               TEXT('Это совпадает с формулой при n + 1' + (' ✓' if ok else '.')), topic='mat_pow')
    return sp.ImmutableMatrix(res)


def explain_poly_of_matrix(ev, fname, var, body, arg, A):
    A = sp.Matrix(A)
    if A.rows != A.cols:
        raise Undefined('многочлен можно вычислить только от квадратной матрицы')
    P = sp.Poly(sp.expand(body), var)
    terms = sorted(P.terms(), key=lambda t: -t[0][0])
    n = A.rows
    st = ev.steps
    an = node_mml(arg, None, 4)
    if st is not None:
        parts = []
        for (k,), c in terms:
            neg = is_neg(c)
            a = -c if neg else c
            if parts or neg:
                parts.append(mo('−' if neg else '+'))
            coef = [] if a == 1 else [ms(a)]
            if k == 0:
                parts.append(row(*(coef + [mi('E')])))
            elif k == 1:
                parts.append(row(*(coef + [an])))
            else:
                parts.append(row(*(coef + [msup(an, mn(k))])))
        st.add('Подставляем матрицу в многочлен',
               TEXT('x заменяем на матрицу, а свободный член умножаем на единичную матрицу E того же порядка.'),
               MATH(mi(fname), paren(an), mo('='), *parts), topic='mat_pow')
    total = sp.zeros(n, n)
    term_vals = []
    for (k,), c in terms:
        if k == 0:
            Mk = sp.eye(n)
        elif k == 1:
            Mk = A
        else:
            Mk = sp.Matrix(explain_power(ev, arg, A, k))
        term_vals.append((c, k, Mk))
        total += c * Mk
    total = total.applyfunc(simp)
    if st is not None:
        parts = []
        for t, (c, k, Mk) in enumerate(term_vals):
            neg = is_neg(c)
            a = -c if neg else c
            if t or neg:
                parts.append(mo('−' if neg else '+'))
            parts.append(row(*(([ms(a), mo('·')] if a != 1 else []) + [mat(Mk)])))
        st.add('Складываем', MATH(mi(fname), paren(an), mo('='), *parts), MATH(mo('='), mat(total)),
               topic='mat_lin')
    return sp.ImmutableMatrix(total)






def elementary_kind(M):
    n = M.rows
    if n != M.cols:
        return None
    E = sp.eye(n)
    D = M - E
    nz = [(i, j) for i in range(n) for j in range(n) if not iszero(D[i, j])]
    if len(nz) == 1 and nz[0][0] == nz[0][1]:
        i = nz[0][0]
        if iszero(M[i, i]):
            return None
        return 'умножение строки %d на %s: С%s → %s·С%s' % (i + 1, plain(M[i, i]), sub_digits(i + 1),
                                                         plain(M[i, i]), sub_digits(i + 1))
    if len(nz) == 1:
        i, j = nz[0]
        return 'прибавление к строке %d строки %d, умноженной на %s: С%s → С%s + %s·С%s' % (
            i + 1, j + 1, plain(M[i, j]), sub_digits(i + 1), sub_digits(i + 1), plain(M[i, j]), sub_digits(j + 1))
    if len(nz) == 4:
        rows_ = sorted({i for i, _ in nz})
        if len(rows_) == 2:
            i, j = rows_
            P = sp.eye(n)
            P.row_swap(i, j)
            if P == M:
                return 'перестановка строк %d и %d: С%s ↔ С%s' % (i + 1, j + 1, sub_digits(i + 1), sub_digits(j + 1))
    return None


def type_table(M):
    M = sp.Matrix(M)
    m, n = M.shape
    sq = m == n
    yes = lambda b: '✓ да' if b else '✗ нет'
    rows = [['Размер', '%d × %d' % (m, n)], ['Квадратная', yes(sq)],
            ['Нулевая', yes(all(iszero(x) for x in M))]]
    if sq:
        diag = all(iszero(M[i, j]) for i in range(n) for j in range(n) if i != j)
        upper = all(iszero(M[i, j]) for i in range(n) for j in range(n) if i > j)
        lower = all(iszero(M[i, j]) for i in range(n) for j in range(n) if i < j)
        scalar = diag and len({simp(M[i, i]) for i in range(n)}) == 1
        rows += [['Единичная (E)', yes(M == sp.eye(n))], ['Диагональная', yes(diag)], ['Скалярная', yes(scalar)],
                 ['Верхняя треугольная', yes(upper)], ['Нижняя треугольная', yes(lower)],
                 ['Симметричная (Aᵀ = A)', yes(M == M.T)]]
        ek = elementary_kind(M)
        rows.append(['Элементарная', ('✓ ' + ek) if ek else '✗ нет'])
        det = simp(M.det())
        rows.append(['Определитель', plain(det)])
        rows.append(['Обратимая', yes(not iszero(det))])
    rows.append(['Ранг', str(M.rank(simplify=True))])
    return rows


def type_command(out, mats):
    st = Steps()
    for k, (name, M) in enumerate(mats):
        out.pod('Матрица ' + name if name else 'Матрица', MATH(name_mml(name) if name else mt(''), mo('=') if name else mt(''), mat(M)),
                TABLE(['Свойство', 'Ответ'], type_table(M)), plain=mat_plain(M))
    st.add('Определения', TEXT('Диагональная — вне главной диагонали нули; скалярная — диагональная с равными '
                               'элементами; верхняя (нижняя) треугольная — нули ниже (выше) главной диагонали.'),
           topic='mat_def')
    st.add('Элементарная матрица', TEXT('Получается из E одним элементарным преобразованием строк: умножением '
                                        'строки на число ≠ 0, перестановкой двух строк или прибавлением строки, '
                                        'умноженной на число.'), topic='elem_matrix')
    out.steps(st, title='Как проверяли')
    if out.pods and len(mats) == 1:
        pass






class NC:
    """Сумма слов: {слово (кортеж (буква, ±1)): коэффициент}."""

    def __init__(self, terms=None):
        self.t = {}
        for w, c in (terms or {}).items():
            self._add(w, c)

    def _add(self, w, c):
        c = sp.nsimplify(c)
        self.t[w] = self.t.get(w, 0) + c
        if self.t[w] == 0:
            del self.t[w]

    @staticmethod
    def atom(name, p=1):
        return NC({((name, p),): 1}) if name != 'E' else NC({(): 1})

    def __add__(self, o):
        r = NC(dict(self.t))
        for w, c in o.t.items():
            r._add(w, c)
        return r

    def scale(self, k):
        return NC({w: c * k for w, c in self.t.items()})

    def __mul__(self, o):
        r = NC()
        for w1, c1 in self.t.items():
            for w2, c2 in o.t.items():
                r._add(reduce_word(w1 + w2), c1 * c2)
        return r

    def single(self):
        return len(self.t) == 1


def reduce_word(w):
    out = []
    for x in w:
        if out and out[-1][0] == x[0] and out[-1][1] == -x[1]:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def word_text(w, sums):
    if not w:
        return 'E'
    s = ''
    for name, p in w:
        base = name if not name.startswith('#') else '(' + nc_text(sums[name], sums) + ')'
        s += base + ('⁻¹' if p < 0 else '')
    return s


def nc_text(x, sums):
    if not x.t:
        return 'O'
    parts = []
    for j, (w, c) in enumerate(sorted(x.t.items(), key=lambda kv: (len(kv[0]), kv[0]))):
        neg = c < 0
        a = -c if neg else c
        coef = '' if a == 1 else str(a)
        txt = coef + word_text(w, sums) if (w or a == 1) else str(a)
        if not w and a != 1:
            txt = str(a) + 'E'
        parts.append(('− ' if neg else ('+ ' if j else '')) + txt)
    return ' '.join(parts).strip()


class NCParser:
    def __init__(self, text, log):
        from la_parse import tokenize
        self.toks = tokenize(text)
        self.i = 0
        self.sums = {}
        self.log = log

    def peek(self):
        return self.toks[self.i][1] if self.i < len(self.toks) else None

    def take(self):
        self.i += 1
        return self.toks[self.i - 1]

    def parse(self):
        e = self.expr()
        if self.i < len(self.toks):
            raise LAError('Не понимаю «%s».' % self.peek())
        return e

    def expr(self):
        sign = 1
        if self.peek() == '-':
            self.take()
            sign = -1
        x = self.term().scale(sign)
        while self.peek() in ('+', '-'):
            s = 1 if self.take()[1] == '+' else -1
            x = x + self.term().scale(s)
        return x

    def term(self):
        x = self.factor()
        while self.peek() is not None and (self.peek() == '*' or self.peek() == '(' or
                                           self.toks[self.i][0] in ('id', 'num')):
            if self.peek() == '*':
                self.take()
            x = x * self.factor()
        return x

    def factor(self):
        k, v, _ = self.take()
        if k == 'num':
            base = NC({(): sp.Rational(v)})
        elif v == '(':
            inner = self.expr()
            if self.peek() != ')':
                raise LAError('Не хватает «)».')
            self.take()
            base = inner
        elif k == 'id':
            low = v.lower()
            if low in ('обрмат', 'inv') and self.peek() == '(':
                self.take()
                inner = self.expr()
                self.take()
                base = self.inverse(inner)
                return self.post(base)
            if low in ('трмат',):
                raise LAError('Упрощение с транспонированием пока не поддерживается.')
            letters = list(v)
            base = NC({(): 1})
            for ch in letters:
                if not ch.isupper():
                    raise LAError('В упрощении матричных выражений используйте заглавные буквы (A, B, C…).')
                base = base * NC.atom(ch)
        else:
            raise LAError('Не понимаю «%s».' % v)
        return self.post(base)

    def post(self, base):
        while self.peek() in ('^',) or (self.i < len(self.toks) and self.toks[self.i][0] == 'sup'):
            if self.peek() == '^':
                self.take()
                neg = False
                if self.peek() == '-':
                    self.take()
                    neg = True
                k, v, _ = self.take()
                if v == '(':
                    if self.peek() == '-':
                        self.take()
                        neg = True
                    v = self.take()[1]
                    self.take()
                p = int(v)
            else:
                s = self.take()[1]
                neg = s.startswith('⁻')
                p = int(''.join({'¹': '1', '²': '2', '³': '3'}.get(c, '') for c in s) or 1)
            r = NC({(): 1})
            for _ in range(p):
                r = r * base
            base = self.inverse(r) if neg else r
        return base

    def inverse(self, x):
        if x.single():
            (w, c), = x.t.items()
            if not w:
                return NC({(): 1 / c})
            inv = tuple((n, -p) for n, p in reversed(w))
            if len(w) > 1:
                self.log.append('(%s)⁻¹ = %s — обратная к произведению равна произведению обратных '
                                'в обратном порядке' % (word_text(w, self.sums), word_text(inv, self.sums)))
            elif w[0][1] < 0:
                self.log.append('(%s)⁻¹ = %s' % (word_text(w, self.sums), word_text(inv, self.sums)))
            return NC({inv: 1 / c})
        key = '#%d' % (len(self.sums) + 1)
        for k2, v2 in self.sums.items():
            if v2.t == x.t:
                key = k2
                break
        self.sums[key] = x
        return NC({((key, -1),): 1})


def _factor_sums(x, sums, log):
    """Ищем группы P·S·S⁻¹ / S⁻¹·S·Q, где S — сумма под обратной: заменяем на E."""
    changed = True
    while changed:
        changed = False
        for key, S in sums.items():

            for side in ('right', 'left'):
                groups = {}
                for w, c in x.t.items():
                    for pos, a in enumerate(w):
                        if a == (key, -1):
                            pre, post = (w[:pos], w[pos + 1:])
                            if side == 'right':
                                groups.setdefault(post, []).append((pre, c, w))
                            else:
                                groups.setdefault(pre, []).append((post, c, w))
                for keyw, items in groups.items():
                    inner = NC()
                    for part, c, w in items:
                        inner._add(part, c)

                    ratio = None
                    ok = set(inner.t) == set(S.t) and inner.t
                    if ok:
                        for w2 in S.t:
                            r = inner.t[w2] / S.t[w2]
                            if ratio is None:
                                ratio = r
                            elif r != ratio:
                                ok = False
                                break
                    if ok:
                        y = NC(dict(x.t))
                        for part, c, w in items:
                            y._add(w, -c)
                        y._add(keyw, ratio)
                        log.append('%s(%s)⁻¹ = E — сумма перед обратной совпадает с ней самой'
                                   % ('(' + nc_text(inner, sums) + ')·' if side == 'right' else '',
                                      nc_text(S, sums)) if side == 'right' else
                                   '(%s)⁻¹·(%s) = E' % (nc_text(S, sums), nc_text(inner, sums)))
                        x = y
                        changed = True
                        break
                if changed:
                    break
            if changed:
                break
    return x


def simplify_command(out, text):
    log = []
    p = NCParser(text, log)
    x = p.parse()
    st = Steps()
    out.pod('Выражение', TEXT(text.strip()))
    if log:
        st.add('Обратные матрицы', *[TEXT(s) for s in log], topic='inv_def')
    raw = nc_text(x, p.sums)
    st.add('Раскрываем скобки и сокращаем',
           TEXT('Умножение матриц ассоциативно, поэтому скобки в произведении можно убрать. Соседние '
                'множители X·X⁻¹ и X⁻¹·X дают E и исчезают.'),
           FORMULA('= ' + raw), topic='inv_def')
    log2 = []
    y = _factor_sums(x, p.sums, log2)
    if log2:
        st.add('Группируем', *[TEXT(s) for s in log2], FORMULA('= ' + nc_text(y, p.sums)), topic='inv_def')
    res = nc_text(y, p.sums)
    out.pod('Ответ', FORMULA(res), plain=res)
    out.steps(st)
