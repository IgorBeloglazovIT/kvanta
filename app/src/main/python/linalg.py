
"""
Раздел «Линейная алгебра» Кванты: распознавание запросов и маршрутизация.

handle(запрос) → la_fmt.Out с карточками или None, если запрос не про линейную
алгебру / комплексные числа (тогда его обрабатывает обычный движок).

Обозначения (согласованы с пользователем):
    трмат(A) — транспонирование (также A^T, Aᵀ)
    обрмат(A) — обратная матрица (также A^-1, A⁻¹)
    опр(A), det(A), |A| — определитель;  ранг(A) — ранг;  E — единичная матрица
    С₂ → С₂ − 2·С₁ — запись элементарных преобразований строк (Ст — столбцов)
    Aᵢⱼ = (−1)^(i+j)·Mᵢⱼ — алгебраическое дополнение, Mᵢⱼ — минор
"""
import re

import sympy as sp

import la_theory
from la_fmt import (LAError, Steps, Out, MATH, TEXT, FORMULA, TABLE, mat, vec, ms, mi, mn, mo, mt, row,
                    msub, msup, paren, SP, plain, mat_plain, name_mml, sub_digits, soft)
from la_parse import (parse_expr, statements, Evaluator, node_mml, is_mat, Undefined, Eye, simp, LAMBDA,
                      split_top, tokenize, _short)
import la_gauss as G
import la_det as D
import la_complex as CXM






def _r(p):
    return re.compile(p, re.I | re.S)


_PREFIX = _r(r'^(?:вычисли(?:те)?|посчитай(?:те)?|найди(?:те)?|найти|реши(?:те)?|решить|определи|приведи|'
             r'исследуй|проверь|выясни|представь|запиши)\s+')

_MAT_HINT = _r(r'\[\s*\[|\[\s*-?\d+(?:\s+-?\d+)+\s*;|трмат|обрмат|\bопр\s*\(|\bранг\s*\(|\bdet\s*\(|ᵀ|⁻¹|\^\s*T\b|'
               r'(?:^|[;\n])\s*[A-Z][A-Za-z0-9]*\s*[=:]\s*[\[\(\d]')
_CX_I = re.compile(r'(?:(?<![A-Za-zА-Яа-яЁё_])i(?![A-Za-zА-Яа-яЁё_]))|(?<=\d)i\b|сопр|\bарг\b|\bArg\b')

CMDS = [
    ('theory', _r(r'^(?:теория|подробнее)\s*:?\s*(?P<b>.*)$')),
    ('fsr', _r(r'^(?:найди\s+)?(?:систем\w*\s+)?(?:фср|фундаментальн\w*\s+систем\w*\s+решений)\s*(?:систем\w*)?\s*:?\s*(?P<b>.+)$')),
    ('gauss', _r(r'^(?:систем\w*\s+)?(?:метод(?:ом)?\s+)?гаусс\w*\s*(?:систем\w*)?\s*:?\s*(?P<b>.+)$')),
    ('cramer', _r(r'^(?:систем\w*\s+)?(?:метод(?:ом)?\s+)?крамер\w*\s*(?:систем\w*)?\s*:?\s*(?P<b>.+)$')),
    ('gauss', _r(r'^систем\w*\s*:?\s*(?P<b>.+=.+)$')),
    ('canon', _r(r'^(?:канон\w*|ступенчат\w*)(?:\s+вид\w*)?(?:\s+матриц\w*)?\s*:?\s*(?P<b>.+)$')),
    ('rank', _r(r'^(?:ранг|rank|rg)\b\s*(?:матриц\w*)?\s*(?P<m>(?:методом\s+)?(?:окаймля\w*\s+)?минор\w*|'
                r'(?:методом\s+)?(?:элемент\w*\s+преобразован\w*|гаусс\w*))?\s*:?\s*(?P<b>.+)$')),
    ('det', _r(r'^(?:опр(?:еделитель)?|det|детерминант)\b\s*(?:матриц\w*)?\s*'
               r'(?P<m>(?:по\s+)?(?:правилу\s+)?треугольник\w*|сарр\w*|(?:разложением|разложение|раскрой)?\s*по\s+'
               r'(?:\d+)?[-\s]*(?:\w+\s+)?(?:строк\w*|столбц\w*)\s*\d*|(?:методом\s+)?гаусс\w*|(?:приведением\s+к\s+)?'
               r'треугольн\w*\s+вид\w*|разложени\w*)?\s*:?\s*(?P<b>.+)$')),
    ('inv', _r(r'^(?:обр(?:атн\w*)?(?:\s+матриц\w*)?|обрмат|inv)\b\s*(?P<m>(?:методом\s+)?гаусс\w*|'
               r'(?:через\s+)?(?:элемент\w*\s+преобразован\w*)|(?:через\s+)?(?:присоед\w*|союзн\w*|алгебраическ\w*\s+'
               r'дополнен\w*)(?:\s+матриц\w*)?)?\s*:?\s*(?P<b>.+)$')),
    ('member', _r(r'^(?:член|знак\s+члена|слагаемое)\b\s*(?:определителя\s*)?:?\s*(?P<b>.+)$')),
    ('type', _r(r'^(?:тип|вид|какие\s+из\s+матриц|свойства)\b\s*(?:матриц\w*)?\s*:?\s*(?P<b>.+)$')),
    ('dep', _r(r'^(?:(?:линейн\w*\s+)?(?:не)?зависим\w*|лин\w*\s+завис\w*)\s*(?:ли)?\s*(?:векторы|систем\w*\s+векторов)?\s*:?\s*(?P<b>.+)$')),
    ('leontief', _r(r'^(?:модель\s+)?леонтьев\w*\s*:?\s*(?P<b>.+)$')),
    ('family', _r(r'^все\s+матрицы\s*(?P<b>.+)$')),
    ('simplify', _r(r'^(?:упрости(?:ть)?|упрощение)\s+(?P<b>.+)$')),
    ('trigform', _r(r'^(?:триг(?:онометрическ\w*)?(?:\s+форм\w*)?|показательн\w*\s+форм\w*|в\s+тригонометрическ\w*\s+'
                    r'форм\w*)\s*:?\s*(?P<b>.+)$')),
    ('roots', _r(r'^(?:все\s+)?корни\s+(?P<n>\d+)[-\s]*(?:й|ой|ей)?\s*степени\s+из\s+(?P<b>.+)$')),
]


def handle(q):
    """Запрос → Out или None (не наш запрос)."""
    s = (q or '').strip().rstrip('?').strip()
    if not s:
        return None
    s = _PREFIX.sub('', s, count=1)
    fam = re.search(r'все\s+матриц\w*', s, re.I)
    if fam and fam.start() > 0:
        s = 'все матрицы ' + (s[:fam.start()] + ' ' + s[fam.end():]).strip()
    s = re.sub(r'^матриц\w*\s*:?\s*(?=[A-Z]\s*=)', '', s)
    for kind, pat in CMDS:
        m = pat.match(s)
        if not m:
            continue
        body = m.group('b').strip()
        if kind == 'simplify' and not _nc_like(body):
            return None
        if kind == 'det' and not _matrixish(body):
            return None
        if kind in ('rank', 'inv', 'canon', 'type') and not _matrixish(body):
            return None
        out = Out()
        globals()['cmd_' + kind](out, body, m)
        return out
    m = re.search(r'кор\s*\[\s*(\d+)\s*\]\s*\((.+)\)\s*$', s)
    if m and s.strip().startswith(('кор', 'корни')):
        out = Out()
        CXM.roots_command(out, int(m.group(1)), _scalar(m.group(2)))
        return out
    if _MAT_HINT.search(s):
        return generic(s)
    if _CX_I.search(s):
        try:
            return generic(s, complex_only=True)
        except (LAError, Undefined):
            return None
        except Exception:
            return None
    if '=' in s and re.search(r'(?<![A-Za-z])z(?![A-Za-z])', s) and not re.search(r'[<>≤≥]', s):
        try:
            return generic(s, complex_only=True)
        except Exception:
            return None
    return None


def _nc_like(body):
    """Выражение из заглавных букв с обратными — для некоммутативного упрощения."""
    if not re.search(r'\^\s*\(?\s*-\s*1|⁻¹|обрмат', body):
        return False
    letters = re.sub(r'обрмат|inv', '', body)
    return not re.search(r'[a-zа-я]', letters) and re.search(r'[A-Z]', letters) is not None


def _matrixish(body):
    return bool(re.search(r'\[|\(|[A-Z]', body))


def _scalar(text):
    st = None
    v = Evaluator({}, {}).scalar_of(parse_expr(text))
    return simp(v)






def build_env(text, steps=None):
    """Разбирает определения. Возвращает (env, funcs, inputs MathML, exprs, eqs, shapes_only)."""
    env, funcs = {}, {}
    inputs = []
    exprs = []
    eqs = []
    shapes_only = False
    cx = CXM.CX(steps) if steps is not None else None
    for st in statements(text):
        kind = st[0]
        if kind == 'shape':
            _, name, m, n = st
            low = name[0].lower()
            env[name] = sp.ImmutableMatrix(m, n, lambda i, j: sp.Symbol('%s%d%d' % (low, i + 1, j + 1)))
            inputs.append(MATH(name_mml(name), mo(':'), mt(' %d×%d' % (m, n))))
            shapes_only = True
        elif kind == 'fdef':
            _, f, x, body = st
            xs = sp.Symbol(x)
            val = Evaluator({}, {}).scalar_of(parse_expr(body))
            val = val.subs(sp.Symbol(x), xs)
            funcs[f] = (xs, val)
            inputs.append(MATH(mi(f), paren(mi(x)), mo('='), ms(val)))
        elif kind == 'def':
            _, name, body = st
            node = parse_expr(body, env.keys(), funcs.keys())
            literal = _is_literal(node)
            ev = Evaluator(env, funcs, steps=None if literal else steps, complex_hook=None if literal else cx)
            val = ev.ev(node)
            if isinstance(val, Eye):
                raise LAError('Определение %s = E: укажите размер явно.' % name)
            env[name] = val
            inputs.append(MATH(name_mml(name), mo('='), node_mml(node) if not literal else _val_mml(val)))
            if not literal:
                exprs.append(('defval', name, node, val))
        elif kind == 'expr':
            exprs.append(('expr', st[1]))
        elif kind == 'eq':
            eqs.append((st[1], st[2]))
    return env, funcs, inputs, exprs, eqs, shapes_only


def _is_literal(node):
    k = node[0]
    if k in ('mat', 'num', 'sym'):
        return k != 'mat' or all(_is_literal(x) for r in node[1] for x in r)
    if k == 'add' and len(node[1]) == 1 and node[1][0][1][0] == 'num':
        return True
    return False


def _val_mml(v):
    if is_mat(v):
        return mat(v)
    if isinstance(v, sp.Basic) and v.is_number and not v.is_real:
        return CXM.cx_mml(v)
    return ms(v)


def _val_plain(v):
    if is_mat(v):
        return mat_plain(v)
    if isinstance(v, sp.Basic) and v.is_number and not v.is_real:
        return CXM.cx_plain(v)
    return plain(v)


def _get_matrices(body):
    """Матрицы из текста команды: литерал, имя или определения A = …"""
    env, funcs, inputs, exprs, eqs, _ = build_env(body)
    mats = []
    for e in exprs:
        if e[0] == 'expr':
            node = parse_expr(e[1], env.keys(), funcs.keys())
            v = Evaluator(env, funcs).ev(node)
            name = e[1].strip() if re.fullmatch(r'[A-Za-z]\w*', e[1].strip()) else ''
            if is_mat(v):
                mats.append((name, sp.Matrix(v), node))
        elif e[0] == 'defval' and is_mat(e[3]):
            mats.append((e[1], sp.Matrix(e[3]), e[2]))
    if not mats:
        mats = [(k, sp.Matrix(v), ('name', k)) for k, v in env.items() if is_mat(v)]
    return mats


def _one_matrix(body):
    mats = _get_matrices(body)
    if not mats:
        raise LAError('Не нашёл матрицу. Запишите её как [[1, 2], [3, 4]].')
    return mats[-1]






def cmd_theory(out, body, m):
    key = la_theory.find_topic(body) if body else None
    if not key:
        out.pod('Темы линейной алгебры', {'t': 'examples', 'v': la_theory.index_examples()})
        return
    out.pods = la_theory.theory_pods(key)
    out.theory = True


def cmd_gauss(out, body, m):
    G.gauss_command(out, body)


def cmd_fsr(out, body, m):
    G.gauss_command(out, body, homogeneous=True)


def cmd_cramer(out, body, m):
    G.cramer_command(out, body)


def cmd_canon(out, body, m):
    if body.strip().startswith('[') or body.strip().startswith('('):
        node = parse_expr(body)
        M = Evaluator({}, {}).ev(node)
        bar = node[2] if node[0] == 'mat' and len(node) > 2 else None
        G.canonical_command(out, M, bar=bar)
        return
    if '=' in body and not re.match(r'^\s*[A-Z]\w*\s*=', body):
        A, b, vars_, params, rels = G.parse_system(body)
        G.solve_system_out(out, A, b, vars_, params)
        return
    name, M, node = _one_matrix(body)
    G.canonical_command(out, M)


def cmd_rank(out, body, m):
    meth = (m.group('m') or '').lower()
    name, M, node = _one_matrix(body)
    G.rank_command(out, M, method='minors' if 'минор' in meth else 'gauss')


def cmd_det(out, body, m):
    meth = (m.group('m') or '').lower()
    method, line = None, None
    if 'треуг' in meth and 'вид' not in meth or 'сарр' in meth:
        method = 'triangles'
    elif 'гаусс' in meth or 'вид' in meth:
        method = 'gauss'
    elif 'по' in meth:
        num = re.search(r'(\d+)', meth)
        k = int(num.group(1)) - 1 if num else 0
        line = ('строка' if 'строк' in meth else 'столбец', k)
    elif 'разлож' in meth:
        method = 'expand'
    eq = None
    if '=' in body and not re.match(r'^\s*[A-Z]\w*\s*=', body):
        left, right = body.rsplit('=', 1)
        if '[' not in right:
            body, eq = left, _scalar(right)
    name, M, node = _one_matrix(body)
    if line and line[1] >= M.rows:
        raise LAError('В матрице только %d строк(и).' % M.rows)
    D.det_command(out, M, method=method, line=line, equation=eq, name=name or 'A')


def cmd_inv(out, body, m):
    meth = (m.group('m') or '').lower()
    method = 'gauss' if ('гаусс' in meth or 'элемент' in meth) else ('adj' if meth else None)
    name, M, node = _one_matrix(body)
    D.inverse_command(out, M, method=method, name=name or 'A')


def cmd_member(out, body, m):
    D.member_command(out, body)


def cmd_type(out, body, m):
    mats = [(n, M) for n, M, _ in _get_matrices(body)]
    if not mats:
        raise LAError('Не нашёл матриц.')
    D.type_command(out, mats)


def cmd_dep(out, body, m):
    env, funcs, inputs, exprs, eqs, _ = build_env(body)
    vecs = []
    for e in exprs:
        if e[0] == 'expr':
            v = Evaluator(env, funcs).ev(parse_expr(e[1], env.keys()))
            if is_mat(v):
                vecs.append(v if v.cols == 1 else v.T)
    if not vecs:
        vecs = [v if v.cols == 1 else v.T for v in env.values() if is_mat(v)]
    if len(vecs) < 2:
        raise LAError('Перечислите векторы через запятую: (1, 1, 1), (1, −1, 2), …')
    G.dependence_command(out, vecs)


def cmd_leontief(out, body, m):
    env, funcs, inputs, exprs, eqs, _ = build_env(body)
    C = env.get('C') or env.get('A')
    d = env.get('d') or env.get('D') or env.get('y') or env.get('b')
    if C is None or d is None:
        raise LAError('Задайте матрицу потребления и спрос: «леонтьев C = [[…]]; d = (…)».')
    G.leontief_command(out, C, d if d.cols == 1 else d.T)


def cmd_family(out, body, m):
    size = re.search(r'(\d+)\s*[xх×*]\s*(\d+)', body)
    rest = re.sub(r'(?:размера\s*)?\d+\s*[xх×*]\s*\d+', ' ', body)
    rest = re.sub(r'\bX\s*:|такие\s*,?\s*что|для\s+которых|удовлетворяющие(?:\s+условию)?|\bчто\b', ' ', rest)
    rest = re.sub(r'^[\s:,]+', '', rest).strip()
    matrix_family(out, rest, int(size.group(1)) if size else None)


def cmd_simplify(out, body, m):
    D.simplify_command(out, body)


def cmd_trigform(out, body, m):
    CXM.trig_command(out, body)


def cmd_roots(out, body, m):
    CXM.roots_command(out, int(m.group('n')), _scalar(body))






def generic(text, complex_only=False):
    st = Steps()
    env, funcs, inputs, exprs, eqs, shapes_only = build_env(text, st)
    out = Out()
    if eqs:
        if len(eqs) > 1:
            raise LAError('Одно уравнение за раз, пожалуйста.')
        l, r = eqs[0]
        return equation(out, env, funcs, inputs, l, r, st)
    if not exprs:
        if inputs:
            out.pod('Ввод', *inputs)
            return out
        raise LAError('Пустой запрос.')
    cx = CXM.CX(st)
    ev = Evaluator(env, funcs, steps=st, shapes_only=shapes_only, complex_hook=cx)
    results = []
    for e in exprs:
        if e[0] == 'defval':
            results.append((name_mml(e[1]), e[3], None, e[1]))
            continue
        node = parse_expr(e[1], env.keys(), funcs.keys())
        if node[0] == 'mat' and len(exprs) == 1 and not env:
            return None
        if complex_only and node[0] in ('mat',):
            return None
        inputs.append(MATH(node_mml(node)))
        try:
            v = ev.ev(node)
            if isinstance(v, Eye):
                raise Undefined('размер единичной матрицы E не определён')
            if complex_only and (is_mat(v) or not (isinstance(v, sp.Basic) and v.is_number)):
                return None
            results.append((node_mml(node), v, None, _short(node)))
        except Undefined as u:
            if complex_only:
                return None
            results.append((node_mml(node), None, str(u), _short(node)))
    if len(results) == 1 and not inputs[:-1] and results[0][1] is not None and not is_mat(results[0][1]) \
            and not complex_only and not (results[0][1].is_number and not results[0][1].is_real):

        if not re.search(r'опр|det|ранг|rank|\|', text):
            return None
    out.pod('Ввод', *inputs)
    blocks = []
    plains = []
    for lhs, v, err, short in results:
        if err:
            blocks.append(MATH(lhs, mt('  — не определено')))
            blocks.append(TEXT('Причина: ' + err + '.'))
            plains.append(short + ': не определено')
        elif shapes_only and is_mat(v):
            blocks.append(MATH(lhs, mt('  — определено, размер %d×%d' % v.shape)))
            plains.append('%s: %d×%d' % (short, v.shape[0], v.shape[1]))
        else:
            blocks.append(MATH(lhs, mo('='), _val_mml(v)))
            plains.append(_val_plain(v))
    out.pod('Ответ', *blocks, plain='\n'.join(plains))
    if len(results) == 1 and results[0][1] is not None and not is_mat(results[0][1]):
        v = results[0][1]
        if v.is_number and not v.is_real:
            CXM.complex_summary(out, v, with_main=False)
    if shapes_only:
        st.add('Правила', TEXT('Сумма определена для матриц одинакового размера; произведение AB — когда число '
                               'столбцов A равно числу строк B (результат: строк как у A, столбцов как у B).'),
               topic='mat_mult')
    out.steps(st)
    return out






def _has_X(text):
    return re.search(r'(?<![A-Za-z])X(?![a-z])', text) is not None


def equation(out, env, funcs, inputs, l, r, st):
    text = l + '=' + r
    if _has_X(text) and 'X' not in env:
        return matrix_equation(out, env, funcs, inputs, l, r, st)
    nl = parse_expr(l, env.keys(), funcs.keys())
    nr = parse_expr(r, env.keys(), funcs.keys())
    ev = Evaluator(env, funcs)
    L = ev.ev(nl)
    R = ev.ev(nr)
    if is_mat(L) or is_mat(R):
        if not (is_mat(L) and is_mat(R)) or L.shape != R.shape:
            raise LAError('Слева и справа матрицы разного размера.')
        eqs = [e for e in (sp.Matrix(L) - sp.Matrix(R)) if not G.iszero(e)]
        syms = sorted(set().union(*[e.free_symbols for e in eqs]) if eqs else set(), key=lambda s: s.name)
        out.pod('Уравнение', *inputs, MATH(node_mml(nl), mo('='), node_mml(nr)))
        st.add('Поэлементное равенство', TEXT('Матрицы равны, когда равны все соответствующие элементы.'),
               MATH(mat(L), mo('='), mat(R)), topic='mat_def')
        sol = sp.solve(eqs, syms, dict=True) if syms else []
        if not sol:
            out.pod('Ответ', TEXT('Решений нет.' if eqs else 'Равенство верно при любых значениях.'))
        else:
            out.pod('Ответ', *[TEXT(', '.join('%s = %s' % (k, plain(v)) for k, v in s.items())) for s in sol])
        out.steps(st)
        return out

    var = None
    syms = (L - R).free_symbols
    for cand in ('z', 'w', 'x', 'y', 't'):
        for s in syms:
            if s.name == cand:
                var = s
                break
        if var:
            break
    if var is None:
        if not syms:
            return None
        var = sorted(syms, key=lambda s: s.name)[0]
    CXM.equation_command(out, L, R, var, shown=row(node_mml(nl), mo('='), node_mml(nr)))
    return out


def matrix_equation(out, env, funcs, inputs, l, r, st):
    names = set(env.keys()) | {'X'}
    nl = parse_expr(l, names, funcs.keys())
    nr = parse_expr(r, names, funcs.keys())
    if _contains(nr, 'X') and not _contains(nl, 'X'):
        nl, nr = nr, nl
    out.pod('Матричное уравнение', *inputs, MATH(node_mml(nl), mo('='), node_mml(nr)))
    factors = list(nl[1]) if nl[0] == 'mul' else [nl]
    xs = [k for k, f in enumerate(factors) if f == ('name', 'X')]
    simple = len(xs) == 1 and not _contains(nr, 'X') and \
        all(not _contains(f, 'X') for k, f in enumerate(factors) if k != xs[0])
    if not simple:
        size = None
        for v in env.values():
            if is_mat(v) and v.rows == v.cols:
                size = v.rows
                break
        return family_solve(out, env, funcs, nl, nr, size or 2, st)
    k = xs[0]
    ev = Evaluator(env, funcs)
    left = factors[:k]
    right = factors[k + 1:]
    C = sp.Matrix(ev.ev(nr))
    A = sp.Matrix(_prod(ev, left)) if left else None
    B = sp.Matrix(_prod(ev, right)) if right else None
    for M_, nm in ((A, 'слева'), (B, 'справа')):
        if M_ is not None and M_.rows != M_.cols:
            raise LAError('Матрица %s от X не квадратная — используйте метод Гаусса для системы.' % nm)
    if A is not None and B is None:
        n = A.rows
        st.add('Метод: (A | C) → (E | X)',
               TEXT('Уравнение AX = C. Если A обратима, X = A⁻¹C. Удобно сразу привести (A | C) к виду (E | X) '
                    'элементарными преобразованиями строк — это то же, что умножить слева на A⁻¹.'),
               MATH(paren(row(mi('A'), mo('|'), mi('C'))), mo('='), mat(A.row_join(C), bar=n)), topic='mat_eq')
        E = G.Elim(A.row_join(C), ncoef=n, bar=n, mode='system').run(canonical=True)
        E.to_steps(st, show_start=False)
        if len(E.pivots) < n:
            st.add('A вырожденная', TEXT('Слева нет единичной матрицы: det A = 0. Решаем поэлементно.'),
                   topic='mat_eq')
            return family_solve(out, env, funcs, nl, nr, (A.cols, C.cols), st)
        X = E.matrix()[:, n:]
        st.add('Ответ', TEXT('Слева получилась E — справа стоит X.'), MATH(mi('X'), mo('='), mat(X)), topic='mat_eq')
    else:
        parts = []
        if A is not None:
            Ai = D.inverse_explain(A, st, name='A', check=False)
            if Ai is None:
                raise LAError('Левый множитель вырожденный — однозначно выразить X нельзя.')
        Bi = D.inverse_explain(B, st, name='B', check=False)
        if Bi is None:
            raise LAError('Правый множитель вырожденный (det = 0) — однозначно выразить X нельзя.')
        if A is not None:
            X = (Ai * C * Bi).applyfunc(simp)
            st.add('X = A⁻¹·C·B⁻¹', TEXT('Умножаем уравнение AXB = C слева на A⁻¹ и справа на B⁻¹.'),
                   MATH(mi('X'), mo('='), mat(Ai), mo('·'), mat(C), mo('·'), mat(Bi), mo('='), mat(X)), topic='mat_eq')
        else:
            X = (C * Bi).applyfunc(simp)
            st.add('X = C·B⁻¹', TEXT('Умножаем уравнение XB = C справа на B⁻¹ (порядок важен!).'),
                   MATH(mi('X'), mo('='), mat(C), mo('·'), mat(Bi), mo('='), mat(X)), topic='mat_eq')
    env2 = dict(env)
    env2['X'] = sp.ImmutableMatrix(X)
    chk = Evaluator(env2, funcs).ev(nl)
    ok = all(G.iszero(x) for x in (sp.Matrix(chk) - C))
    st.add('Проверка', MATH(node_mml(nl), mo('='), mat(chk), mt('  ✓' if ok else '')), topic='mat_eq')
    out.pod('Ответ', MATH(mi('X'), mo('='), mat(X)), plain=mat_plain(X))
    out.steps(st)
    return out


def _contains(node, name):
    if isinstance(node, tuple):
        if node == ('name', name):
            return True
        return any(_contains(x, name) for x in node[1:])
    if isinstance(node, list):
        return any(_contains(x, name) for x in node)
    return False


def _prod(ev, factors):
    v = None
    for f in factors:
        x = ev.ev(f)
        v = x if v is None else (v * x if not isinstance(x, Eye) else v)
    return v


def matrix_family(out, text, n):
    env, funcs, inputs, exprs, eqs, _ = build_env(text)
    if not eqs:
        raise LAError('Запишите условие, например: «все матрицы 2x2: X^2 = 0».')
    l, r = eqs[0]
    names = set(env.keys()) | {'X'}
    nl = parse_expr(l, names, funcs.keys())
    nr = parse_expr(r, names, funcs.keys())
    if n is None:
        n = next((v.rows for v in env.values() if is_mat(v) and v.rows == v.cols), 2)
    out.pod('Условие', *inputs, MATH(node_mml(nl), mo('='), node_mml(nr)), TEXT('X — матрица %d×%d' % (n, n)))
    return family_solve(out, env, funcs, nl, nr, n, Steps())


def family_solve(out, env, funcs, nl, nr, size, st):
    if isinstance(size, tuple):
        m, n = size
    else:
        m = n = size
    if m == 2 and n == 2:
        syms = sp.symbols('a b c d')
        X = sp.Matrix([[syms[0], syms[1]], [syms[2], syms[3]]])
    else:
        X = sp.Matrix(m, n, lambda i, j: sp.Symbol('x%d%d' % (i + 1, j + 1)))
        syms = list(X)
    env2 = dict(env)
    env2['X'] = sp.ImmutableMatrix(X)
    st.add('Неизвестная матрица', TEXT('Записываем X с неизвестными элементами.'), MATH(mi('X'), mo('='), mat(X)),
           topic='mat_def')
    ev = Evaluator(env2, funcs, steps=st)
    L = ev.ev(nl)
    R = ev.ev(nr)
    if isinstance(R, Eye):
        R = R.of(L.rows)
    if not is_mat(R) and R == 0:
        R = sp.zeros(*L.shape)
    if not is_mat(R):
        R = sp.eye(L.rows) * R
    Dm = (sp.Matrix(L) - sp.Matrix(R)).applyfunc(sp.expand)
    eqs = [e for e in Dm if e != 0]
    st.add('Поэлементные уравнения', TEXT('Приравниваем соответствующие элементы матриц.'),
           *[MATH(ms(e), mo('='), mn(0)) for e in eqs], topic='mat_def')
    sols = soft(lambda: _solve_cases(eqs, list(syms)), 15.0)
    if sols is None:
        raise LAError('Не удалось решить систему для элементов X.')
    if not sols:
        out.pod('Ответ', TEXT('Таких матриц нет.'))
        out.steps(st)
        return out
    blocks = []
    for s, conds in sols:
        Xs = X.subs(s).applyfunc(simp)
        free = sorted(Xs.free_symbols, key=lambda t: t.name)
        tail = ''
        if free:
            tail = ' — ' + ', '.join(str(f) for f in free) + ' любые' + (
                ' (' + ', '.join('%s ≠ 0' % plain(c) for c in conds) + ')' if conds else '')
        blocks.append(MATH(mi('X'), mo('='), mat(Xs), mt(tail)))
    sols = [s for s, _ in sols]
    st.add('Решаем систему', *blocks, topic='mat_mult')
    out.pod('Ответ', *blocks, plain='; '.join(mat_plain(X.subs(s)) for s in sols))
    if m == n == 2 and nr == ('num', sp.Integer(0)) and nl == ('pow', ('name', 'X'), ('num', sp.Integer(2))):
        out.pod('Описание', TEXT('Иначе говоря, X² = O ровно для матриц с a + d = 0 и ad − bc = 0 '
                                 '(след и определитель равны нулю), например X = [[0, 1], [0, 0]].'))
    out.steps(st)
    return out


def _dens(sol):
    out = []
    for v in sol.values():
        den = sp.fraction(sp.together(v))[1]
        for f in sp.factor_list(den)[1]:
            if f[0].free_symbols and f[0] not in out:
                out.append(f[0])
    return out


def _solve_cases(eqs, syms, depth=0):
    """sp.solve + разбор случаев «знаменатель = 0», которые solve теряет; без дублей."""
    base = sp.solve(eqs, syms, dict=True)
    res = []
    for s in base:
        dens = _dens(s)
        res.append((s, dens))
        if depth < 2:
            for dd in dens:
                for v in sp.solve(dd, list(dd.free_symbols)[:1], dict=True):
                    sub_eqs = [sp.expand(e.subs(v)) for e in eqs]
                    sub_eqs = [e for e in sub_eqs if e != 0]
                    rest = [x for x in syms if x not in v]
                    for s2, d2 in (_solve_cases(sub_eqs, rest, depth + 1) if sub_eqs else [({}, [])]):
                        full = dict(v)
                        full.update({k: val.subs(v) for k, val in s2.items()})
                        res.append((full, d2))

    def X_of(s):
        return sp.Matrix([sp.Symbol(str(x)) for x in syms]).subs({sp.Symbol(str(k)): v for k, v in s.items()})
    keep = []
    for i, (s, c) in enumerate(res):
        Xi = sp.Matrix([x for x in syms]).subs(s)
        dup = False
        for j, (t, ct) in enumerate(res):
            if i == j:
                continue
            Xj = sp.Matrix([x for x in syms]).subs(t)
            free = sorted(Xj.free_symbols, key=lambda z: z.name)
            diff = [e for e in (Xj - Xi) if sp.simplify(e) != 0]
            if not diff:
                if j < i:
                    dup = True
                    break
                continue
            if len(Xj.free_symbols) <= len(Xi.free_symbols):
                continue
            ren = {f: sp.Symbol('_' + f.name) for f in free}
            m = sp.solve([e.xreplace(ren) for e in (Xj - Xi)], list(ren.values()), dict=True)
            for mm in m:
                if all(sp.simplify(cd.xreplace(ren).subs(mm)) != 0 for cd in ct):
                    dup = True
                    break
            if dup:
                break
        if not dup:
            keep.append((s, c))
    return keep
