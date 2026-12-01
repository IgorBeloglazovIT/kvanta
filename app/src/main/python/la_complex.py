
"""
Комплексные числа в «Кванте» (лекция 1, семинары 1–2): алгебраическая форма с пошаговым
умножением и делением (через сопряжённое), степени iⁿ, модуль и главный аргумент
по формуле семинара, тригонометрическая и показательная формы, формула Муавра,
все корни n-й степени, уравнения над ℂ (квадратные с комплексным дискриминантом,
двучленные, со сдвигом, биквадратные) и разложение на множители над ℝ.
"""
import sympy as sp

import trig
from la_fmt import (LAError, Steps, Out, MATH, TEXT, FORMULA, TABLE, ms, msp, mi, mn, mo, mt, row, msub, msup,
                    mfrac, msqrt, paren, fence, SP, plain, is_neg, sub_digits, soft)
from la_parse import simp

I = sp.I


def ab(z):
    z = sp.expand(sp.radsimp(sp.sympify(z)))
    a, b = z.as_real_imag()
    return simp(a), simp(b)


def bi_mml(b):
    """b·i без знака (b > 0)."""
    if b == 1:
        return mi('i')
    if b.is_Rational and not b.is_Integer:
        return row(ms(b), mi('i'))
    return row(msp(b), mi('i'))


def cx_mml(a, b=None):
    """a + bi в MathML."""
    if b is None:
        a, b = ab(a)
    if b == 0:
        return ms(a)
    nb = is_neg(b)
    babs = -b if nb else b
    if a == 0:
        return row(mo('−'), bi_mml(babs)) if nb else bi_mml(babs)
    return row(ms(a), mo('−' if nb else '+'), bi_mml(babs))


def cx_plain(z):
    a, b = ab(z)
    if b == 0:
        return plain(a)
    bt = '' if abs(b) == 1 and b.is_Integer else plain(abs(b) if b.is_real else b)
    if b.is_Add:
        bt = '(' + plain(b) + ')'
    if a == 0:
        return ('−' if is_neg(b) else '') + bt + 'i'
    return '%s %s %si' % (plain(a), '−' if is_neg(b) else '+', bt if not (bt and bt.startswith('-')) else bt[1:])


def pmml(z):
    """Комплексное число в скобках (для произведений)."""
    a, b = ab(z)
    if b == 0:
        return msp(a)
    if a == 0 and not is_neg(b):
        return bi_mml(b)
    return paren(cx_mml(a, b))


def cx_point(z, lab):
    a, b = ab(z)
    return {'re': float(a), 'im': float(b), 'lab': lab}






def modulus(z):
    a, b = ab(z)
    q = sp.expand(a * a + b * b)
    if q.has(sp.sin, sp.cos):
        q = sp.trigsimp(q)
    return simp(sp.sqrtdenest(sp.sqrt(q)))


def angle_mml(phi):
    """Угол: сначала часть с π, потом остальное (π − арктнг 4/3)."""
    phi = sp.sympify(phi)
    if phi.is_Add:
        pi_part = [t for t in phi.args if (t / sp.pi).is_Rational]
        rest = [t for t in phi.args if t not in pi_part]
        if pi_part and rest:
            parts = [ms(sp.Add(*pi_part))]
            for t in rest:
                parts += [mo('−') if is_neg(t) else mo('+'), ms(-t if is_neg(t) else t)]
            return row(*parts)
    return ms(phi)


def nice_angle(phi, a, b):
    """Пытаемся записать угол как дробь π."""
    phi = sp.simplify(phi)
    if (phi / sp.pi).is_Rational:
        return phi
    r = trig.rational_pi(phi) if phi.is_number else None
    if r is not None:
        return r
    try:
        val = float(sp.atan2(b, a))
        fr = sp.nsimplify(val / float(sp.pi), tolerance=1e-12, rational=True)
        if fr.q <= 48:
            return fr * sp.pi
    except Exception:
        pass
    return phi


def arg_explain(z):
    """Главный аргумент по формуле семинара: (значение, текст случая, MathML-строки)."""
    a, b = ab(z)
    if a == 0 and b == 0:
        raise LAError('У числа 0 аргумент не определён.')
    if a == 0:
        phi = sp.pi / 2 if b > 0 else -sp.pi / 2
        case = 'a = 0, b %s 0, поэтому Arg z = %s.' % ('>' if b > 0 else '<', plain(phi))
        lines = [MATH(mi('Arg'), SP, mi('z'), mo('='), ms(phi))]
        return phi, case, lines
    t = sp.atan(simp(b / a))
    if a > 0:
        phi = t
        case = 'a > 0, поэтому Arg z = arctg(b/a).'
        expr = row(mi('арктнг'), paren(mfrac(ms(b), ms(a))))
    elif b >= 0:
        phi = sp.pi + t
        case = 'a < 0, b ≥ 0, поэтому Arg z = π + arctg(b/a).'
        expr = row(mi('π'), mo('+'), mi('арктнг'), paren(mfrac(ms(b), ms(a))))
    else:
        phi = -sp.pi + t
        case = 'a < 0, b < 0, поэтому Arg z = −π + arctg(b/a).'
        expr = row(mo('−'), mi('π'), mo('+'), mi('арктнг'), paren(mfrac(ms(b), ms(a))))
    phi = nice_angle(phi, a, b)
    lines = [MATH(mi('Arg'), SP, mi('z'), mo('='), expr, mo('='), angle_mml(phi))]
    if not (phi / sp.pi).is_Rational:
        lines.append(TEXT('≈ %.6g рад' % float(phi)))
    return phi, case, lines


def trig_mml(r, phi):
    """r(cos φ + i sin φ)."""
    a = paren(angle_mml(phi)) if phi.is_Add else angle_mml(phi)
    inner = row(mi('кос'), SP, a, mo('+'), mi('i'), SP, mi('син'), SP, a)
    if r == 1:
        return inner
    return row(msp(r), paren(inner))


def exp_mml(r, phi):
    e = msup(mi('e'), mn(0))
    if phi != 0:
        if phi.is_Add:
            e = msup(mi('e'), row(mi('i'), paren(angle_mml(phi))))
        else:
            e = msup(mi('e'), row(mi('i'), ms(phi)) if not is_neg(phi) else row(mo('−'), mi('i'), ms(-phi)))
    return e if r == 1 else row(msp(r), e)


def reduce_angle(phi):
    """Угол → промежуток (−π; π]."""
    k = sp.floor((phi + sp.pi) / (2 * sp.pi))
    res = simp(phi - 2 * sp.pi * k)
    if res == -sp.pi:
        res = sp.pi
    return res


def cs_value(r, phi):
    """r·(cos φ + i sin φ) в алгебраической форме (если считается точно)."""
    return simp(sp.expand(r * (sp.cos(phi) + I * sp.sin(phi))))






class CX:
    def __init__(self, steps):
        self.st = steps

    def add(self, node, vals, total):
        if self.st is None or len(vals) < 2:
            return
        from la_parse import node_mml
        a, b = ab(total)
        if all(sp.im(v).is_zero for _, v, _ in vals):
            return
        self.st.add('Сумма', TEXT('Складываем отдельно действительные и мнимые части.'),
                    MATH(node_mml(node), mo('='), cx_mml(a, b)), topic='cx_alg')

    def mul(self, na, nb, x, y):
        from la_parse import node_mml
        a, b = ab(x)
        c, d = ab(y)
        res = simp(sp.expand(x * y))
        if self.st is not None:
            lhs = row(pmml(x), mo('·'), pmml(y))
            if b == 0 or d == 0:
                k, (p, q) = (a, (c, d)) if b == 0 else (c, (a, b))
                self.st.add('Умножение на действительное число', TEXT('Умножаем на %s обе части числа.' % plain(k)),
                            MATH(lhs, mo('='), cx_mml(res)), topic='cx_alg')
            else:
                t1, t2, t3, t4 = simp(a * c), simp(a * d), simp(b * c), simp(b * d)
                exp_terms = row(ms(t1), _sgn(t2), _abs_i(t2), _sgn(t3), _abs_i(t3), _sgn(t4),
                                row(msp(abs_(t4)) if abs_(t4) != 1 else mt(''), msup(mi('i'), mn(2))))
                self.st.add('Умножение', TEXT('Раскрываем скобки как у многочленов и заменяем i² = −1.'),
                            MATH(lhs, mo('='), exp_terms),
                            MATH(mo('='), paren(row(ms(t1), mo('−' if not is_neg(t4) else '+'), msp(abs_(t4)))),
                                 mo('+'), paren(row(ms(t2), mo('+') if not is_neg(t3) else mo('−'), msp(abs_(t3)))),
                                 mi('i'), mo('='), cx_mml(res)), topic='cx_alg')
        return res

    def div(self, na, nb, x, y):
        a, b = ab(x)
        c, d = ab(y)
        conj = simp(c - d * I)
        num = simp(sp.expand(x * conj))
        den = simp(c * c + d * d)
        res = simp(sp.expand(num / den))
        if self.st is not None:
            self.st.add('Деление', TEXT('Умножаем числитель и знаменатель на число, сопряжённое к знаменателю: '
                                        '%s. В знаменателе получится |w|² = c² + d².' % cx_plain(conj)),
                        MATH(mfrac(cx_mml(a, b), cx_mml(c, d)), mo('='),
                             mfrac(row(pmml(x), mo('·'), pmml(conj)), row(pmml(y), mo('·'), pmml(conj))), mo('='),
                             mfrac(cx_mml(num), row(msup(msp(c), mn(2)), mo('+'), msup(msp(d), mn(2)))), mo('='),
                             mfrac(cx_mml(num), ms(den)), mo('='), cx_mml(res)), topic='cx_conj')
        return res

    def pow(self, nb, z, e):
        a, b = ab(z)
        res = simp(sp.expand(z ** e))
        if self.st is None:
            return res
        if a == 0 and abs(b) == 1:
            k = e % 4
            self.st.add('Степень мнимой единицы',
                        TEXT('Степени i повторяются с периодом 4: i¹ = i, i² = −1, i³ = −i, i⁴ = 1. '
                             '%d при делении на 4 даёт остаток %d.' % (e, k)),
                        MATH(msup(pmml(z), mn(e)) if e >= 0 else msup(pmml(z), ms(e)), mo('='),
                             cx_mml(res)), topic='cx_alg')
            return res
        if 2 <= e <= 3:
            if e == 2:
                self.st.add('Квадрат', TEXT('(a + bi)² = a² + 2abi + b²i² = (a² − b²) + 2ab·i.'),
                            MATH(msup(pmml(z), mn(2)), mo('='), msup(msp(a), mn(2)), mo('+'),
                                 row(mn(2), mo('·'), msp(a), mo('·'), msp(b), mi('i')), mo('+'),
                                 row(msup(msp(b), mn(2)), msup(mi('i'), mn(2))), mo('='), cx_mml(res)), topic='cx_alg')
            else:
                sq = simp(sp.expand(z * z))
                self.st.add('Куб', TEXT('Сначала квадрат, потом ещё раз умножаем на число.'),
                            MATH(msup(pmml(z), mn(2)), mo('='), cx_mml(sq)),
                            MATH(msup(pmml(z), mn(3)), mo('='), pmml(sq), mo('·'), pmml(z), mo('='), cx_mml(res)),
                            topic='cx_alg')
            return res
        neg = e < 0
        n = abs(e)
        r = modulus(z)
        phi, case, lines = arg_explain(z)
        rn = simp(r ** n)
        ang = simp(n * phi)
        red = reduce_angle(ang)
        val = cs_value(rn, red)
        blocks = [TEXT('Для степени удобна тригонометрическая форма и формула Муавра: '
                       'zⁿ = rⁿ(cos nφ + i sin nφ).'),
                  MATH(mi('r'), mo('='), mo('|'), mi('z'), mo('|'), mo('='), ms(r)),
                  TEXT(case), *lines,
                  MATH(msup(pmml(z), mn(n)), mo('='), trig_mml(rn, ang))]
        if red != ang:
            blocks.append(TEXT('Отбрасываем полные обороты: %s = %s + 2π·%s.' % (plain(ang), plain(red),
                                                                               plain(simp((ang - red) / (2 * sp.pi))))))
            blocks.append(MATH(mo('='), trig_mml(rn, red)))
        blocks.append(MATH(mo('='), cx_mml(val)))
        if neg:
            res = simp(sp.expand(1 / val))
            blocks.append(TEXT('Отрицательная степень: z⁻ⁿ = 1/zⁿ.'))
            blocks.append(MATH(mo('='), mfrac(mn(1), pmml(val)), mo('='), cx_mml(res)))
        self.st.add('Степень по формуле Муавра', *blocks, topic='moivre')
        return res

    def euler(self, ex):
        a, b = ab(ex)
        res = simp(sp.expand(sp.exp(a) * (sp.cos(b) + I * sp.sin(b))))
        if self.st is not None:
            base = row(mi('кос'), SP, msp(b), mo('+'), mi('i'), SP, mi('син'), SP, msp(b))
            pre = [] if a == 0 else [msup(mi('e'), ms(a)), mo('·')]
            self.st.add('Формула Эйлера', TEXT('e^(iφ) = cos φ + i sin φ.'),
                        MATH(msup(mi('e'), cx_mml(a, b)), mo('='), *pre, paren(base) if pre else base,
                             mo('='), cx_mml(res)), topic='cx_exp')
        return res

    def conj(self, node, z):
        a, b = ab(z)
        res = simp(a - b * I)
        if self.st is not None:
            self.st.add('Сопряжённое', TEXT('У сопряжённого числа меняется знак мнимой части.'),
                        MATH('<mover>%s<mo>‾</mo></mover>' % paren(cx_mml(a, b)), mo('='), cx_mml(res)),
                        topic='cx_conj')
        return res

    def arg(self, node, z):
        phi, case, lines = arg_explain(z)
        if self.st is not None:
            self.st.add('Главный аргумент', TEXT(case), *lines, topic='cx_trig')
        return phi

    def modulus(self, node, z):
        a, b = ab(z)
        r = modulus(z)
        if self.st is not None:
            self.st.add('Модуль', MATH(mo('|'), cx_mml(a, b), mo('|'), mo('='),
                                       msqrt(row(msup(msp(a), mn(2)), mo('+'), msup(msp(b), mn(2)))), mo('='), ms(r)),
                        topic='cx_trig')
        return r


def _sgn(v):
    return mo('−') if is_neg(v) else mo('+')


def abs_(v):
    return -v if is_neg(v) else v


def _abs_i(v):
    v = abs_(v)
    return mi('i') if v == 1 else row(msp(v), mi('i'))






def complex_summary(out, z, title='Ответ', with_main=True, label='z'):
    a, b = ab(z)
    if with_main:
        out.pod(title, MATH(cx_mml(a, b)), plain=cx_plain(z))
    if a == 0 and b == 0:
        return
    r = modulus(z)
    phi, case, lines = arg_explain(z)
    out.pod('Действительная и мнимая части', MATH(mi('Re'), SP, mi(label), mo('='), ms(a), mo(','), SP,
                                                  mi('Im'), SP, mi(label), mo('='), ms(b)))
    st = Steps()
    st.add('Модуль', MATH(mi('r'), mo('='), mo('|'), mi(label), mo('|'), mo('='),
                          msqrt(row(msup(msp(a), mn(2)), mo('+'), msup(msp(b), mn(2)))), mo('='), ms(r)),
           topic='cx_trig')
    st.add('Главный аргумент', TEXT(case), *lines, topic='cx_trig')
    st.add('Тригонометрическая и показательная формы',
           MATH(mi(label), mo('='), trig_mml(r, phi)), MATH(mi(label), mo('='), exp_mml(r, phi)), topic='cx_exp')
    out.pod('Тригонометрическая форма', MATH(mi(label), mo('='), trig_mml(r, phi)),
            MATH(mi(label), mo('='), exp_mml(r, phi)),
            plain='%s(cos(%s) + i·sin(%s))' % (plain(r), plain(phi), plain(phi)))
    out.pod('На комплексной плоскости', cplane([cx_point(z, label)], vectors=True, angle=float(phi)))
    out.steps(st, title='Модуль и аргумент')
    out.pods[-1]['open'] = False


def cplane(points, polygon=False, vectors=False, circle=None, angle=None):
    return {'t': 'cplane', 'pts': points, 'poly': polygon, 'vec': vectors, 'circle': circle, 'angle': angle}


def trig_command(out, z_node_text):
    from la_parse import parse_expr, Evaluator
    st = Steps()
    ev = Evaluator({}, {}, steps=st, complex_hook=CX(st))
    z = ev.scalar_of(parse_expr(z_node_text))
    z = simp(z)
    if not z.is_number:
        raise LAError('Нужно конкретное комплексное число.')
    out.pod('Комплексное число', MATH(mi('z'), mo('='), cx_mml(z)), plain=cx_plain(z))
    out.steps(st, title='Вычисление числа') if len(st) else None
    a, b = ab(z)
    r = modulus(z)
    phi, case, lines = arg_explain(z)
    st2 = Steps()
    st2.add('Модуль', TEXT('Модуль — расстояние от начала координат до точки (a; b).'),
            MATH(mi('r'), mo('='), msqrt(row(msup(msp(a), mn(2)), mo('+'), msup(msp(b), mn(2)))), mo('='), ms(r)),
            topic='cx_trig')
    st2.add('Главный аргумент', TEXT('Точка (%s; %s). %s' % (plain(a), plain(b), case)), *lines, topic='cx_trig')
    st2.add('Записываем форму', TEXT('z = r(cos φ + i sin φ) и, по формуле Эйлера, z = r·e^(iφ).'),
            MATH(mi('z'), mo('='), trig_mml(r, phi)), MATH(mi('z'), mo('='), exp_mml(r, phi)), topic='cx_exp')
    out.pod('Тригонометрическая форма', MATH(mi('z'), mo('='), trig_mml(r, phi)),
            plain='%s(cos(%s) + i·sin(%s))' % (plain(r), plain(phi), plain(phi)))
    out.pod('Показательная форма', MATH(mi('z'), mo('='), exp_mml(r, phi)))
    out.pod('На комплексной плоскости', cplane([cx_point(z, 'z')], vectors=True, angle=float(phi)))
    out.steps(st2)






def roots_steps(st, z, n, var='w', start=0):
    r = modulus(z)
    phi, case, lines = arg_explain(z)
    st.add('Тригонометрическая форма числа', MATH(mi('r'), mo('='), ms(r)), TEXT(case), *lines,
           MATH(mi('z'), mo('='), trig_mml(r, phi)), topic='cx_trig')
    rr = simp(sp.root(r, n)) if r != 1 else sp.Integer(1)
    rr = simp(sp.sqrtdenest(rr))
    st.add('Формула корней',
           TEXT('Корней n-й степени ровно n = %d. Их модуль ⁿ√r = %s, аргументы (φ + 2πk)/n, k = 0, …, %d.'
                % (n, plain(rr), n - 1)),
           MATH(msub(mi(var), mi('k')), mo('='), row('<mroot>%s%s</mroot>' % (ms(r), mn(n)) if r != 1 else mt('')),
                paren(row(mi('кос'), SP, mfrac(row(ms(phi), mo('+'), mn(2), mi('π'), mi('k')), mn(n)), mo('+'),
                          mi('i'), SP, mi('син'), SP, mfrac(row(ms(phi), mo('+'), mn(2), mi('π'), mi('k')), mn(n))))),
           topic='cx_roots')
    roots = []
    blocks = []
    for k in range(n):
        ang = reduce_angle(simp((phi + 2 * sp.pi * k) / n))
        val = cs_value(rr, ang)
        short = len(str(val)) < 60 and not val.has(sp.cos, sp.sin)
        lab = msub(mi(var), mn(k + start))
        pre = [mt('k = %d:  ' % k)] if start else []
        blocks.append(MATH(*pre, lab, mo('='), trig_mml(rr, ang), *([mo('='), cx_mml(val)] if short else
                                                                    [mo('≈'), mt(_approx(val))])))
        roots.append(val)
    st.add('Перебираем k', *blocks, topic='cx_roots')
    return roots, rr, phi


def _approx(v):
    a, b = ab(v)
    fa, fb = float(a), float(b)
    s = '%.4f' % fa
    s += (' − %.4fi' % -fb) if fb < 0 else (' + %.4fi' % fb)
    return s.replace('.', ',')


def roots_command(out, n, z):
    n = int(n)
    if n < 2:
        raise LAError('Степень корня должна быть не меньше 2.')
    z = simp(z)
    out.pod('Ввод', MATH('<mroot>%s%s</mroot>' % (pmml(z), mn(n))), plain='кор[%d](%s)' % (n, cx_plain(z)))
    st = Steps()
    roots, rr, phi = roots_steps(st, z, n)
    out.pod('Все корни', *[MATH(msub(mi('w'), mn(k)), mo('='), cx_mml(w)) if len(str(w)) < 60 else
                           MATH(msub(mi('w'), mn(k)), mo('≈'), mt(_approx(w))) for k, w in enumerate(roots)],
            plain='; '.join(cx_plain(w) for w in roots))
    out.pod('На комплексной плоскости',
            cplane([cx_point(w, 'w' + sub_digits(k)) for k, w in enumerate(roots)], polygon=True,
                   circle=float(rr)),
            TEXT('Корни — вершины правильного %d-угольника на окружности радиуса %s.' % (n, plain(rr))))
    out.steps(st)






def csqrt_steps(st, D, title='Квадратный корень из дискриминанта'):
    """√D для комплексного D через (x + iy)² = D."""
    p, q = ab(D)
    if q == 0:
        if p >= 0:
            return simp(sp.sqrt(p))
        s = simp(sp.sqrt(-p))
        st.add(title, TEXT('D < 0, поэтому √D = i·√|D|.'), MATH(msqrt(ms(D)), mo('='), cx_mml(0, s)), topic='cx_eq')
        return simp(I * s)
    x, y = sp.symbols('x y', real=True)

    m = modulus(D)
    x2 = simp((p + m) / 2)
    xv = simp(sp.sqrtdenest(sp.sqrt(x2)))
    yv = simp(q / (2 * xv))
    w = simp(xv + I * yv)
    st.add(title,
           TEXT('Ищем √D в виде x + iy: (x + iy)² = x² − y² + 2xyi = D. Приравниваем части и используем '
                'x² + y² = |D|.'),
           MATH(row('<mo stretchy="true" fence="true" form="prefix">{</mo>',
                    '<mtable columnalign="left"><mtr><mtd>%s</mtd></mtr><mtr><mtd>%s</mtd></mtr><mtr><mtd>%s</mtd></mtr></mtable>'
                    % (row(msup(mi('x'), mn(2)), mo('−'), msup(mi('y'), mn(2)), mo('='), ms(p)),
                       row(mn(2), mi('x'), mi('y'), mo('='), ms(q)),
                       row(msup(mi('x'), mn(2)), mo('+'), msup(mi('y'), mn(2)), mo('='), ms(m))))),
           MATH(msup(mi('x'), mn(2)), mo('='), ms(x2), mo(','), SP, mi('x'), mo('='), ms(xv), mo(','), SP,
                mi('y'), mo('='), mfrac(ms(q), row(mn(2), mi('x'))), mo('='), ms(yv)),
           MATH(msqrt(mi('D')), mo('='), mo('±'), paren(cx_mml(w))), topic='cx_eq')
    return w


def quadratic_steps(st, a, b, c, var='z'):
    D = simp(sp.expand(b * b - 4 * a * c))
    st.add('Дискриминант', MATH(mi('D'), mo('='), msup(pmml(b), mn(2)), mo('−'), mn(4), mo('·'), pmml(a), mo('·'),
                                pmml(c), mo('='), cx_mml(D)), topic='cx_eq')
    s = csqrt_steps(st, D)
    z1 = simp(sp.expand((-b + s) / (2 * a)))
    z2 = simp(sp.expand((-b - s) / (2 * a)))
    st.add('Корни', MATH(msub(mi(var), mn('1,2')), mo('='), mfrac(row(mo('−'), pmml(b), mo('±'), pmml(s)),
                                                                   row(mn(2), mo('·'), pmml(a)) if a != 1 else mn(2))),
           MATH(msub(mi(var), mn(1)), mo('='), cx_mml(z1), mo(','), SP, msub(mi(var), mn(2)), mo('='), cx_mml(z2)),
           topic='cx_eq')
    return [z1, z2]


def equation_command(out, lhs, rhs, var, shown=None):
    expr = sp.expand(lhs - rhs)
    try:
        P = sp.Poly(expr, var)
    except sp.PolynomialError:
        raise LAError('Решаю только алгебраические (многочленные) уравнения над ℂ.')
    n = P.degree()
    if n < 1:
        raise LAError('Нет неизвестной в уравнении.')
    out.pod('Уравнение', MATH(shown) if shown else MATH(ms(lhs), mo('='), ms(rhs)),
            plain='%s = %s' % (plain(lhs), plain(rhs)))
    st = Steps()
    co = [simp(c) for c in P.all_coeffs()]
    lead = co[0]
    roots = []
    vn = str(var)
    zeros_mid = all(c == 0 for c in co[1:-1])
    if n == 1:
        roots = [simp(sp.expand(-co[1] / co[0]))]
        st.add('Линейное уравнение', MATH(mi(vn), mo('='), mfrac(ms(-co[1]), ms(co[0])), mo('='), cx_mml(roots[0])),
               topic='cx_conj')
    elif n == 2:
        st.add('Квадратное уравнение', TEXT('az² + bz + c = 0 с a = %s, b = %s, c = %s. Формула корней та же, что '
                                            'и для действительных чисел.' % (cx_plain(co[0]), cx_plain(co[1]),
                                                                             cx_plain(co[2]))), topic='cx_eq')
        roots = quadratic_steps(st, co[0], co[1], co[2], vn)
    elif zeros_mid:
        w = simp(sp.expand(-co[-1] / lead))
        st.add('Двучленное уравнение', TEXT('Переносим свободный член: %s%s = %s. Значит, %s — корни %d-й степени '
                                            'из числа %s.' % (vn, _sup(n), cx_plain(w), vn, n, cx_plain(w))),
               topic='cx_roots')
        roots, _, _ = roots_steps(st, w, n, var=vn, start=1)
    else:
        u = sp.Symbol('u')
        s = simp(co[1] / (n * lead))
        Q = sp.Poly(sp.expand(expr.subs(var, u - s)), u)
        qc = Q.all_coeffs()
        if all(c == 0 for c in qc[1:-1]) and s != 0:
            w = simp(sp.expand(-qc[-1] / qc[0]))
            st.add('Замена', TEXT('Левая часть — это (%s + %s)%s + const. Обозначим u = %s + %s, тогда u%s = %s.'
                                  % (vn, cx_plain(s), _sup(n), vn, cx_plain(s), _sup(n), cx_plain(w))),
                   topic='cx_roots')
            us, _, _ = roots_steps(st, w, n, var='u', start=1)
            roots = [simp(sp.expand(x - s)) for x in us]
            st.add('Возвращаемся к %s' % vn, TEXT('%s = u − %s.' % (vn, cx_plain(s))),
                   *[MATH(msub(mi(vn), mn(k + 1)), mo('='), cx_mml(r)) for k, r in enumerate(roots)], topic='cx_roots')
        elif n == 4 and co[1] == 0 and co[3] == 0:
            t = sp.Symbol('t')
            st.add('Биквадратное уравнение', TEXT('Замена t = %s² сводит уравнение к квадратному: '
                                                  '%s·t² + %s·t + %s = 0.' % (vn, cx_plain(co[0]), cx_plain(co[2]),
                                                                              cx_plain(co[4]))), topic='cx_eq')
            ts = quadratic_steps(st, co[0], co[2], co[4], 't')
            roots = []
            for k, tv in enumerate(ts):
                sq = csqrt_steps(st, tv, title='%s² = %s' % (vn, cx_plain(tv)))
                roots += [simp(sq), simp(-sq)]
            st.add('Все корни', *[MATH(msub(mi(vn), mn(k + 1)), mo('='), cx_mml(r)) for k, r in enumerate(roots)],
                   topic='cx_eq')
        else:
            rd = soft(lambda: sp.roots(P), 6.0) or {}
            roots = []
            for r, m in rd.items():
                roots += [simp(r)] * m
            if len(roots) < n:
                roots = [sp.nsimplify(r) for r in sp.Poly(expr, var).nroots(n=15)]
            fac = sp.factor(expr, extension=None) if all(c.is_real for c in co) else sp.factor(expr, gaussian=True)
            st.add('Разложение на множители', MATH(ms(expr), mo('='), ms(fac)),
                   TEXT('Корни находим из каждого множителя.'), topic='cx_eq')
            st.add('Корни', *[MATH(msub(mi(vn), mn(k + 1)), mo('='), cx_mml(r)) for k, r in enumerate(roots)],
                   topic='cx_eq')
    out.pod('Корни', *[MATH(msub(mi(vn), mn(k + 1)), mo('='), cx_mml(r)) if len(str(r)) < 80 else
                       MATH(msub(mi(vn), mn(k + 1)), mo('≈'), mt(_approx(r))) for k, r in enumerate(roots)],
            plain='; '.join(cx_plain(r) for r in roots))
    if all(c.is_real for c in co) and any(not sp.im(r).is_zero for r in roots) and n >= 2:
        fac = real_factor(co, var, roots)
        if fac is not None and fac.count('<mo fence') > 2:
            st.add('Разложение над ℝ', TEXT('Коэффициенты действительные, поэтому невещественные корни идут '
                                            'парами z и z̄, а (x − z)(x − z̄) = x² − 2·Re z·x + |z|².'),
                   MATH(ms(sp.expand(expr / lead) * lead), mo('='), fac), topic='cx_eq')
            out.pod('Разложение на множители над ℝ', MATH(ms(sp.expand(expr)), mo('='), fac))
    out.pod('На комплексной плоскости', cplane([cx_point(r, vn + sub_digits(k + 1)) for k, r in enumerate(roots)],
                                                polygon=zeros_mid and n > 2))
    out.steps(st)


def _sup(n):
    from la_fmt import sup_digits
    return sup_digits(n)


def real_factor(co, var, roots):
    lead = co[0]
    used = [False] * len(roots)
    parts = []
    for i, r in enumerate(roots):
        if used[i]:
            continue
        used[i] = True
        a, b = ab(r)
        if b == 0:
            parts.append(paren(ms(sp.collect(sp.expand(var - r), var))))
            continue
        for j in range(i + 1, len(roots)):
            if not used[j] and sp.simplify(roots[j] - (a - b * I)) == 0:
                used[j] = True
                break
        q = sp.collect(sp.expand(var ** 2 - 2 * a * var + a * a + b * b), var)
        parts.append(paren(ms(q)))
    pre = [] if lead == 1 else [ms(lead)]
    return row(*(pre + parts))
