
"""
Решатель тригонометрических уравнений Кванты.

Идея: уравнение F(x) = 0, где x входит только в sin, cos, tg, ctg от аргументов
вида n·g·x + d (n — целые), сводится заменой t = g·x к многочлену от S = sin t и
C = cos t. Многочлен раскладывается на множители, и каждый множитель решается
школьным методом:

    • только sin t или только cos t  → алгебраическое уравнение относительно sin/cos;
    • sin² → 1 − cos² (или наоборот) → уравнение относительно одной функции;
    • однородное (или сводимое к нему через 1 = sin² + cos²) → уравнение для tg t;
    • a·sin t + b·cos t = c          → метод вспомогательного угла;
    • иначе — выражаем sin через cos (общий метод, всегда работает).

Все корни хранятся как углы t по модулю 2π, поэтому легко исключать точки вне ОДЗ,
убирать повторы и собирать красивые серии (πk/2, ±π/3 + 2πk, (−1)^k·π/6 + πk).
Каждый корень проверяется подстановкой в исходное уравнение.
"""
from fractions import Fraction

import mpmath as mp
import sympy as sp

S, C = sp.symbols('S C')
U = sp.Symbol('u')
K = sp.Symbol('k', integer=True)
TWO_PI = 2 * sp.pi
EPS = 1e-9


class NotTrig(Exception):
    """Уравнение не подходит для тригонометрического метода."""






def num(e, prec=40):
    """Комплексное значение выражения с повышенной точностью."""
    with mp.workdps(prec + 10):
        return mp.mpc(complex(sp.N(e, prec))) if not isinstance(e, (int, float)) else mp.mpc(e)


def as_real(e):
    """Действительное значение или None."""
    try:
        z = sp.N(e, 40)
        re_, im_ = z.as_real_imag()
        if abs(float(im_)) > 1e-20:
            return None
        return float(re_)
    except Exception:
        return None


def _precision(e):
    """Сколько верных знаков у числа (для Float — его точность, для точных — много)."""
    fl = list(e.atoms(sp.Float)) if isinstance(e, sp.Basic) else []
    if not fl:
        return 50
    return min(int(f._prec * 0.30103) for f in fl)


def rational_pi(theta):
    """Если θ = π·p/q с небольшим q — вернуть точное π·p/q, иначе None."""
    try:
        digits = _precision(theta)
        tol = mp.mpf(10) ** -(min(35, digits - 6))
        if digits < 20:
            return None
        with mp.workdps(60):
            val = mp.mpf(str(sp.N(theta / sp.pi, 55).as_real_imag()[0]))
            fr = Fraction(str(mp.nstr(val, 50))).limit_denominator(720)
            if abs(val - mp.mpf(fr.numerator) / fr.denominator) < tol:
                return sp.pi * sp.Rational(fr.numerator, fr.denominator)
    except Exception:
        pass
    return None


def via_atan(theta):
    """θ = arctg(r) + nπ с рациональным r (например π/2 − arctg(4/3) = arctg(3/4))."""
    try:
        with mp.workdps(50):
            th = mp.mpf(str(sp.N(theta, 50).as_real_imag()[0]))
            tv = mp.tan(th)
            if abs(tv) > 1e6:
                return None
            fr = Fraction(str(mp.nstr(tv, 45))).limit_denominator(10 ** 6)
            if abs(tv - mp.mpf(fr.numerator) / fr.denominator) > mp.mpf('1e-30'):
                return None
            r = sp.Rational(fr.numerator, fr.denominator)
            n = int(mp.nint((th - mp.atan(mp.mpf(fr.numerator) / fr.denominator)) / mp.pi))
            return sp.atan(r) + n * sp.pi
    except Exception:
        return None


def nice(theta):
    """Самая простая запись угла: π·p/q, короткое точное выражение или число."""
    r = rational_pi(theta)
    if r is not None:
        return r
    if not isinstance(theta, sp.Float) and theta.has(sp.atan, sp.asin, sp.acos):
        alt = via_atan(theta)
        if alt is not None and sp.count_ops(alt) < sp.count_ops(theta):
            return alt
    if isinstance(theta, sp.Float):
        return sp.Float(theta, 15)
    t2 = theta
    try:
        if sp.count_ops(theta) > 6:
            t2 = sp.nsimplify(sp.simplify(theta))
    except Exception:
        pass
    if sp.count_ops(t2) > 14 or t2.has(sp.I) or t2.has(sp.CRootOf):
        return sp.Float(sp.N(theta, 15), 15)
    return t2


def nice_value(a):
    """Значение функции: точное, если короткое, иначе число."""
    if isinstance(a, sp.Float):
        return a
    try:
        a2 = sp.nsimplify(sp.radsimp(sp.simplify(a)))
    except Exception:
        a2 = a
    if a2.has(sp.I) or a2.has(sp.CRootOf) or sp.count_ops(a2) > 14:
        try:
            return sp.Float(sp.N(a, 35).as_real_imag()[0], 32)
        except Exception:
            return a
    return a2


def mod2pi(x):
    """Численное значение угла в [0, 2π)."""
    v = float(x) % (2 * mp.pi)
    return 0.0 if abs(v - 2 * mp.pi) < 1e-10 else float(v)


def norm_angle(theta):
    """Красивый представитель угла в (−π, π] (для π·p/q), иначе как есть."""
    r = rational_pi(theta)
    if r is None:
        return theta
    q = r / sp.pi
    q = q - 2 * sp.floor((q + 1) / 2)
    if q == -1:
        q = sp.Integer(1)
    return sp.pi * q


class Angle:
    """Корень по модулю 2π: точное выражение + численное значение в [0, 2π)."""

    def __init__(self, expr):
        self.e = norm_angle(nice(expr))
        self.n = mod2pi(sp.N(self.e, 30))

    def same(self, other):
        d = abs(self.n - other.n)
        return d < EPS or abs(d - 2 * float(mp.pi)) < EPS

    def simple(self):
        """Чем меньше, тем «красивее» (для выбора представителя серии)."""
        rational = rational_pi(self.e) is not None
        return (0 if rational else 1, sp.count_ops(self.e), abs(float(sp.N(self.e))))


def dedupe(angles):
    out = []
    for a in angles:
        if not any(a.same(b) for b in out):
            out.append(a)
    return out






def simple_angles(kind, a):
    """Углы (mod 2π) — решения уравнения kind(t) = a."""
    av = as_real(a)
    if av is None:
        return []
    if kind in ('sin', 'cos') and abs(av) > 1 + 1e-12:
        return []
    is_float = isinstance(a, sp.Float)
    if kind in ('sin', 'cos') and abs(abs(av) - 1) < 1e-14:
        a = sp.Integer(1) if av > 0 else sp.Integer(-1)
        is_float = False
    if is_float:
        with mp.workdps(30):
            x = mp.mpf(str(sp.N(a, 30).as_real_imag()[0]))
            if abs(x) > 1 and kind != 'tan':
                x = mp.sign(x)
            if kind == 'sin':
                b = mp.asin(x); vals = [b, mp.pi - b]
            elif kind == 'cos':
                b = mp.acos(x); vals = [b, -b]
            else:
                b = mp.atan(x); vals = [b, b + mp.pi]
        return dedupe([Angle(sp.Float(mp.nstr(v, 32), 32)) for v in vals])
    if kind == 'sin':
        b = sp.asin(a); vals = [b, sp.pi - b]
    elif kind == 'cos':
        b = sp.acos(a); vals = [b, -b]
    else:
        b = sp.atan(a); vals = [b, b + sp.pi]
    return dedupe([Angle(v) for v in vals])






TRIG = (sp.sin, sp.cos, sp.tan, sp.cot, sp.sec, sp.csc)


def scale(expr, v):
    """Общий множитель g аргументов (все аргументы = n·g·v + d, n ∈ ℤ) или None."""
    fs = [f for f in expr.atoms(*TRIG) if f.has(v)]
    if not fs:
        return None
    if expr.xreplace({f: sp.Dummy() for f in fs}).has(v):
        return None
    coeffs = []
    for f in fs:
        arg = sp.expand(f.args[0])
        c = sp.diff(arg, v)
        if c.has(v) or c == 0 or (arg - c * v).has(v):
            return None
        coeffs.append(sp.nsimplify(c))
    base = abs(coeffs[0])
    ratios = [sp.nsimplify(abs(c) / base) for c in coeffs]
    if not all(r.is_Rational for r in ratios):
        return None
    from functools import reduce
    gp = reduce(sp.igcd, [r.p for r in ratios])
    gq = reduce(sp.ilcm, [r.q for r in ratios])
    return sp.simplify(base * sp.Rational(gp, gq))


def _sin_cos_n(n):
    """sin(n·t), cos(n·t) как многочлены от S, C (формулы Чебышёва)."""
    if n == 0:
        return sp.Integer(0), sp.Integer(1)
    sign = 1 if n > 0 else -1
    m = abs(n)
    c = sp.chebyshevt_poly(m, C)
    s = S * sp.chebyshevu_poly(m - 1, C)
    return sign * s, c


def to_sc(expr, v, g):
    """Выражение → рациональная функция от S, C (t = g·v)."""
    rep = {}
    for f in expr.atoms(*TRIG):
        if not f.has(v):
            continue
        arg = sp.expand(f.args[0])
        n = sp.nsimplify(sp.diff(arg, v) / g)
        d = sp.simplify(arg - sp.diff(arg, v) * v)
        if not n.is_Integer:
            raise NotTrig()
        sn, cn = _sin_cos_n(int(n))
        sd, cd = sp.sin(d), sp.cos(d)
        s_full = sp.expand(sn * cd + cn * sd)
        c_full = sp.expand(cn * cd - sn * sd)
        rep[f] = {sp.sin: s_full, sp.cos: c_full, sp.tan: s_full / c_full,
                  sp.cot: c_full / s_full, sp.sec: 1 / c_full, sp.csc: 1 / s_full}[f.func]
    e = expr.xreplace(rep)
    if e.has(v):
        raise NotTrig()
    num_, den_ = sp.fraction(sp.together(sp.expand(e)))
    num_, den_ = sp.expand(num_), sp.expand(den_)
    for p in (num_, den_):
        if not p.is_polynomial(S, C):
            raise NotTrig()
    return num_, den_


def factors(p):
    """Неприводимые множители многочлена от S, C (с учётом радикалов в коэффициентах)."""
    if p == 0:
        return []
    algs = sorted({a for a in p.atoms(sp.Pow) if a.exp.is_Rational and not a.exp.is_Integer
                   and a.base.is_Rational}, key=sp.default_sort_key)
    try:
        if algs:
            _, fl = sp.factor_list(p, S, C, extension=algs)
        else:
            _, fl = sp.factor_list(p, S, C)
    except Exception:
        _, fl = sp.factor_list(p, S, C)
    out = []
    for f, _m in fl:
        f = sp.expand(f)
        if f.has(S) or f.has(C):
            out.append(f)
    return out






def real_roots(p, u):
    """Действительные корни p(u): точные, где возможно, иначе числа (30 знаков)."""
    p = sp.expand(p)
    if not p.has(u):
        return []
    poly = sp.Poly(p, u)
    out = []
    try:
        rs = sp.roots(poly)
    except Exception:
        rs = {}
    if sum(rs.values()) == poly.degree():
        for r in rs:
            rv = as_real(r)
            if rv is None:
                continue
            out.append(nice_value(r))
    else:
        try:
            nr = poly.nroots(n=30, maxsteps=200)
        except Exception:
            nr = []
        for r in nr:
            if abs(sp.im(r)) < 1e-20:
                out.append(sp.Float(sp.re(r), 30))

    res = []
    for r in out:
        if all(abs(as_real(r) - as_real(q)) > 1e-12 for q in res):
            res.append(r)
    return sorted(res, key=lambda r: as_real(r))






def _degrees(f):
    P = sp.Poly(f, S, C)
    return P, [sum(m) for m in P.monoms()]


def _only_even(P, idx):
    return all(m[idx] % 2 == 0 for m in P.monoms())


def solve_factor(f, steps, depth=0):
    """Углы t (mod 2π), обращающие множитель f(S, C) в ноль; шаги — в steps."""
    P, degs = _degrees(f)
    if depth > 3:
        return general(f, steps)
    has_s, has_c = f.has(S), f.has(C)


    if has_s and not has_c:
        return by_values('sin', f.subs(S, U), steps)
    if has_c and not has_s:
        return by_values('cos', f.subs(C, U), steps)


    if len(set(degs)) == 1:
        return homogeneous(f, max(degs), steps)


    if _only_even(P, 0):
        g = sp.expand(f.subs(S ** 2, 1 - C ** 2).subs(S, sp.sqrt(1 - C ** 2)))
        if not g.has(S):
            steps.append(('text', 'Заменим sin² на 1 − cos²:'))
            steps.append(('eq', g, 0))
            return by_values('cos', g.subs(C, U), steps)
    if _only_even(P, 1):
        g = sp.expand(f.subs(C ** 2, 1 - S ** 2).subs(C, sp.sqrt(1 - S ** 2)))
        if not g.has(C):
            steps.append(('text', 'Заменим cos² на 1 − sin²:'))
            steps.append(('eq', g, 0))
            return by_values('sin', g.subs(S, U), steps)


    n = max(degs)
    if len({d % 2 for d in degs}) == 1:
        h = sp.expand(sum(coef * S ** m[0] * C ** m[1] * (S ** 2 + C ** 2) ** ((n - sum(m)) // 2)
                          for m, coef in zip(P.monoms(), P.coeffs())))
        if h == 0:
            return None
        steps.append(('text', 'Заменим 1 = sin² + cos² и получим однородное уравнение:'))
        steps.append(('eq', h, 0))
        angles = []
        for g in factors(h):
            Pg, dg = _degrees(g)
            if len(set(dg)) == 1:
                angles += homogeneous(g, dg[0], steps)
            else:
                angles += solve_factor(g, steps, depth + 1)
        return angles


    if n == 1:
        return auxiliary(P, steps)


    return general(f, steps)


def by_values(kind, p, steps):
    """p(u) = 0, u = sin t / cos t / tg t."""
    rs = real_roots(p, U)
    deg = sp.Poly(p, U).degree()
    if deg >= 2:
        name = {2: 'Квадратное', 3: 'Кубическое'}.get(deg, 'Алгебраическое')
        steps.append(('text', '%s уравнение относительно %s t:' % (name, {'sin': 'sin', 'cos': 'cos', 'tan': 'tg'}[kind])))
        steps.append(('poly', kind, p))
    angles = []
    for r in rs:
        steps.append(('simple', kind, r))
        angles += simple_angles(kind, r)
    if not rs:
        steps.append(('text', 'Действительных корней нет.'))
    return angles


def homogeneous(f, n, steps):
    """Однородное степени n: делим на cosⁿ t (cos t = 0 не корень) → уравнение для tg t."""
    p = sp.expand(f.subs({S: U, C: 1}))
    angles = []
    if sp.Poly(p, U).degree() < n:
        steps.append(('simple', 'cos', sp.Integer(0)))
        angles += simple_angles('cos', sp.Integer(0))
    if n == 1:
        steps.append(('text', 'Однородное уравнение 1-й степени: делим на cos t ≠ 0.'))
    else:
        steps.append(('text', 'Однородное уравнение %d-й степени: делим на cos%s t ≠ 0.' %
                      (n, '²³⁴⁵⁶'[n - 2] if n <= 6 else '^%d' % n)))
    if sp.Poly(p, U).degree() >= 2:
        steps.append(('poly', 'tan', p))
    rs = real_roots(p, U)
    for r in rs:
        steps.append(('simple', 'tan', r))
        angles += simple_angles('tan', r)
    if not rs and not angles:
        steps.append(('text', 'Действительных корней нет.'))
    return angles


def auxiliary(P, steps):
    """a·sin t + b·cos t + d = 0 — метод вспомогательного угла."""
    a = P.coeff_monomial(S)
    b = P.coeff_monomial(C)
    d = -P.coeff_monomial(1)
    R = sp.sqrt(sp.nsimplify(a ** 2 + b ** 2))
    phi = nice(sp.atan2(b, a))
    rhs = nice_value(sp.nsimplify(d / R))
    steps.append(('aux', a, b, d, R, phi, rhs))
    angles = []
    for th in simple_angles('sin', rhs):
        angles.append(Angle(th.e - phi))
    if not angles:
        steps.append(('text', '|%s| > 1, решений нет.' % sp.sstr(rhs)))
    return dedupe(angles)


def general(f, steps):
    """Общий метод: f = A(cos) + sin·B(cos); sin = −A/B, возводим в квадрат."""
    g = sp.expand(f)

    while sp.Poly(g, S).degree() >= 2:
        g = sp.expand(sp.rem(sp.Poly(g, S), sp.Poly(S ** 2 + C ** 2 - 1, S)).as_expr())
    A = sp.expand(g.coeff(S, 0))
    B = sp.expand(g.coeff(S, 1))
    steps.append(('text', 'Выразим sin t через cos t и возведём в квадрат (лишние корни отсеем проверкой).'))
    Q = sp.expand(A ** 2 - B ** 2 * (1 - C ** 2))
    angles = []
    for r in real_roots(Q.subs(C, U), U):
        rv = as_real(r)
        if rv is None or abs(rv) > 1 + 1e-12:
            continue
        Bv = as_real(B.subs(C, r))
        if Bv is not None and abs(Bv) > 1e-12:
            sv = as_real(-A.subs(C, r) / B.subs(C, r))
            if sv is None or abs(sv * sv + rv * rv - 1) > 1e-8:
                continue
            for th in simple_angles('cos', r):
                if (float(mp.sin(th.n)) >= 0) == (sv >= 0) or abs(sv) < 1e-12:
                    angles.append(th)
        else:
            angles += simple_angles('cos', r)

    ok = []
    for th in dedupe(angles):
        val = complex(sp.N(f.subs({S: sp.sin(th.e), C: sp.cos(th.e)}), 30))
        if abs(val) < 1e-9:
            ok.append(th)
    return ok






class Family:
    """Серия t = base + step·k (или ±base, или (−1)^k·base + πk)."""

    def __init__(self, base, step, kind='plain'):
        self.base, self.step, self.kind = base, step, kind

    def values(self, kk):
        if self.kind == 'pm':
            return [self.base + self.step * kk, -self.base + self.step * kk]
        if self.kind == 'alt':
            return [(-1) ** kk * self.base + self.step * kk]
        return [self.base + self.step * kk]


def group(angles):
    """Углы mod 2π → серии: прогрессии с шагом 2π/m, затем объединение ±θ."""
    left = list(angles)
    fams = []
    for m in range(len(left), 0, -1):
        if len(left) < m:
            continue
        i = 0
        while i < len(left):
            a = left[i]
            members = [a]
            for j in range(1, m):
                target = (a.n + 2 * float(mp.pi) * j / m) % (2 * float(mp.pi))
                hit = next((b for b in left if b not in members and
                            min(abs(b.n - target), 2 * float(mp.pi) - abs(b.n - target)) < EPS), None)
                if hit is None:
                    break
                members.append(hit)
            if len(members) == m:
                rep = min(members, key=lambda x: x.simple())
                step = TWO_PI / m
                base = rep.e

                bn = float(sp.N(base))
                stn = float(sp.N(step))
                shift = round(bn / stn)
                if rational_pi(base) is not None:
                    base = sp.nsimplify(base - shift * step)
                    if float(sp.N(base)) < 0 and abs(float(sp.N(base + step))) <= abs(float(sp.N(base))) + 1e-12:
                        base = base + step
                fams.append(Family(sp.simplify(base), step))
                left = [b for b in left if b not in members]
            else:
                i += 1

    out = []
    used = set()
    for i, f in enumerate(fams):
        if i in used:
            continue
        partner = None
        for j in range(i + 1, len(fams)):
            g = fams[j]
            if j in used or g.step != f.step:
                continue
            s = float(sp.N(f.base + g.base)) % float(sp.N(f.step))
            if min(s, float(sp.N(f.step)) - s) < EPS and abs(float(sp.N(f.base))) > EPS:
                partner = j
                break
        if partner is not None:
            used.add(partner)
            b = f.base if float(sp.N(f.base)) > 0 else fams[partner].base
            if float(sp.N(b)) < 0:
                b = -b
            out.append(Family(b, f.step, 'pm'))
        else:
            out.append(f)
    out.sort(key=lambda f: (float(sp.N(f.step)) * -1, abs(float(sp.N(f.base)))))
    return out


def alt_form(fams):
    """Пара серий θ + 2πk и π − θ + 2πk → (−1)^k·θ + πk (школьная запись для синуса)."""
    singles = [f for f in fams if f.kind == 'plain' and f.step == TWO_PI]
    for i, f in enumerate(singles):
        for g in singles[i + 1:]:
            s = (float(sp.N(f.base + g.base)) - float(mp.pi)) % (2 * float(mp.pi))
            if min(s, 2 * float(mp.pi) - s) < EPS:
                th = f.base if abs(float(sp.N(f.base))) <= float(mp.pi) / 2 + EPS else g.base
                if abs(float(sp.N(th))) <= float(mp.pi) / 2 + EPS:
                    return (f, g, Family(th, sp.pi, 'alt'))
    return None






class TrigSolution:
    def __init__(self):
        self.steps = []
        self.families = []
        self.alt = None
        self.all_real = False
        self.excluded = []
        self.domain = []
        self.g = 1
        self.period = None


def solve(expr, v):
    """Решить expr = 0 относительно v. Вернёт TrigSolution или None."""
    g = scale(expr, v)
    if g is None:
        return None
    try:
        numr, den = to_sc(expr, v, g)
    except NotTrig:
        return None
    sol = TrigSolution()
    sol.g = g
    sol.period = TWO_PI / g
    t = sp.Symbol('t') if g != 1 else v
    sol.tvar = t

    if g != 1:
        sol.steps.append(('subst', t, g * v))


    excl = []
    den_f = factors(den)
    if den_f:
        sol.domain = den_f
        sol.steps.append(('domain', den_f))
        for df in den_f:
            sub = []
            excl += solve_factor(df, sub)
        excl = dedupe(excl)

    reduced = sp.expand(sp.rem(sp.Poly(numr, S), sp.Poly(S ** 2 + C ** 2 - 1, S)).as_expr())
    if reduced == 0:
        sol.steps.append(('text', 'После замены sin² + cos² = 1 уравнение превращается в тождество.'))
        sol.all_real = True
        sol.excluded = group(excl)
        return sol

    sol.steps.append(('text', 'Выразим всё через sin %s и cos %s:' % (t, t)))
    sol.steps.append(('eq', numr, 0))
    fs = factors(numr)
    if len(fs) > 1:
        sol.steps.append(('text', 'Разложим на множители:'))
        sol.steps.append(('eq', sp.Mul(*fs, evaluate=False), 0))
    angles = []
    if len(fs) == 1 and sp.Poly(numr, S, C).total_degree() == sp.Poly(fs[0], S, C).total_degree():
        fs = [numr]
    for f in fs:
        if len(fs) > 1:
            sol.steps.append(('factor', f))
        res = solve_factor(f, sol.steps)
        if res is None:
            return None
        angles += res
    angles = dedupe(angles)


    removed = [a for a in angles if any(a.same(b) for b in excl)]
    angles = [a for a in angles if not any(a.same(b) for b in excl)]
    if removed:
        sol.steps.append(('removed', group(removed)))


    good = []
    f_num = sp.lambdify(v, expr, 'mpmath')
    with mp.workdps(30):
        for a in angles:
            ok = True
            for kk in (0, 1, -2):
                x = sp.N((a.e + TWO_PI * kk) / g, 30)
                try:
                    val = f_num(mp.mpf(str(x)))
                    if abs(val) > 1e-8 * (1 + abs(complex(x))):
                        ok = False
                except (ZeroDivisionError, ValueError):
                    ok = False
                except Exception:
                    ok = False
            if ok:
                good.append(a)
    fams_t = group(good)
    sol.alt_t = alt_form(fams_t)
    if g != 1:
        sol.steps.append(('back', t, g * v))


    def conv(f):
        return Family(sp.simplify(f.base / g), sp.simplify(f.step / g), f.kind)
    sol.families = [conv(f) for f in fams_t]
    if sol.alt_t:
        a, b, alt = sol.alt_t
        sol.alt = (conv(a), conv(b), conv(alt))
    return sol


def roots_in(sol, a, b, limit=60):
    """Все корни на отрезке [a, b] (точные значения, по возрастанию)."""
    av, bv = float(sp.N(a)), float(sp.N(b))
    out = []
    for f in sol.families:
        st = float(sp.N(f.step))
        bases = [f.base, -f.base] if f.kind == 'pm' else [f.base]
        for base in bases:
            bn = float(sp.N(base))
            k0 = int(mp.ceil((av - bn) / st - 1e-9))
            k1 = int(mp.floor((bv - bn) / st + 1e-9))
            for kk in range(k0, k1 + 1):
                x = sp.nsimplify(base + f.step * kk) if rational_pi(base) is not None else base + f.step * kk
                xv = float(sp.N(x))
                if av - 1e-9 <= xv <= bv + 1e-9 and all(abs(xv - float(sp.N(y))) > 1e-9 for y in out):
                    out.append(sp.simplify(x))
                if len(out) > limit:
                    break
    return sorted(out, key=lambda x: float(sp.N(x)))
