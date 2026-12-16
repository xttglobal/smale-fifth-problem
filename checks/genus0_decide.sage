# genus0_decide.sage -- exact test cases for steps D5-D6 of algorithm D (Part I of the paper, section 3).
#
# Input per test: f in Z[x,y] absolutely irreducible of genus 0 together with a birational parametrisation
# (P, Q) in Q(T)^2, x = P(T), y = Q(T).  (D5's search is not implemented; P, Q are written by hand or taken
# from a pencil of lines through a rational point.)  The script runs D6 exactly as written, and reports
# n, the case, YES/NO, and for YES an integer point (u, v, t, x, y) re-verified by substitution into f.
#
# Stand-in, called (H3) below, for the decision of a binary quadratic equation with a congruence
# condition (in the paper, Theorem B): PARI qfbsolve(Q, k, 3) (all solutions of the binary quadratic form
# Q(u,v) = k up to SO(Q)(Z), primitive and imprimitive) closed under SO(Q)(Z) = {+-eps^j} (eps from
# quadunit, or the finite unit group for definite forms); a class condition (u,v) = (u0,v0) mod M is decided
# by walking each orbit modulo M until it returns to its start.  This is neither Lagarias's algorithm nor the procedure of Theorem B.
#
# Modes for the k-range:
#   literal : exactly as D6 is written (k up to R1, resp. R = max(R1,R2); all classes mod M_k).
#   tight   : |c1| |k|^e <= R1 (the inequality the completeness proof in Section 4 actually uses).
#   div     : c1 k^e divides R1 (Lemma 2.6 (ii)'s proof gives B(u,v) | R for coprime (u,v)).
# Each mode is run when its work is under a cap; the modes that run must agree.
#
# Control: independent brute force (all integer points with |x| <= X), plus deliberate failing controls.
# Run:  sage genus0_decide.sage      (single core, a few minutes)

import sys, time
from math import gcd as igcd, isqrt

ZT = PolynomialRing(QQ, 'T'); T = ZT.gen(); FT = ZT.fraction_field()
RX = PolynomialRing(QQ, 'x,y'); x, y = RX.gens()
RU = PolynomialRing(ZZ, 'u,v'); u, v = RU.gens()
Z1 = PolynomialRing(ZZ, 'z'); z = Z1.gen()

CAP = 3 * 10**6          # cap on enumeration steps per mode
CAP_QF = 10**5           # cap on the number of qfbsolve calls (non-split case)

# ---------------------------------------------------------------- forms and resultants (Lemma 2.6)
def forms(Pf):
    """Coprime integer binary forms A, B of degree m = deg P with P(u/v) = A(u,v)/B(u,v)."""
    Pf = FT(Pf)
    num, den = Pf.numerator(), Pf.denominator()
    m = max(num.degree(), den.degree())
    A = sum(QQ(c) * u**i * v**(m - i) for i, c in enumerate(num.list()))
    B = sum(QQ(c) * v**(m - i) * u**i for i, c in enumerate(den.list()))
    RQ = RU.change_ring(QQ)
    A, B = RQ(A), RQ(B)
    L = lcm([c.denominator() for c in A.coefficients() + B.coefficients()])
    A, B = A * L, B * L
    g = gcd([ZZ(c) for c in A.coefficients() + B.coefficients()])
    return RU(A / g), RU(B / g), m

def coeffs(F, m):
    """[a_0..a_m] with F = sum a_i u^i v^(m-i)."""
    return [ZZ(F.coefficient({u: i, v: m - i})) if F != 0 else 0 for i in range(m + 1)]

def res_forms(A, B, m):
    """Homogeneous (Sylvester) resultant of two binary forms of degree m."""
    a = coeffs(A, m)[::-1]; b = coeffs(B, m)[::-1]   # leading (u^m) first
    S = matrix(ZZ, 2 * m, 2 * m)
    for i in range(m):
        for j in range(m + 1):
            S[i, i + j] = a[j]; S[m + i, i + j] = b[j]
    return S.det()

def ev(cl, U, V):
    """Evaluate the form with coefficient list cl (cl[i] for u^i v^(m-i)) at integers U, V."""
    m = len(cl) - 1
    return sum(cl[i] * U**i * V**(m - i) for i in range(m + 1))

# ---------------------------------------------------------------- the (H3) stand-in
def unit_group_gen(a, b, c):
    """Generator(s) of SO(Q)(Z) for primitive Q = (a,b,c), as 2x2 integer matrices acting on column (u,v)."""
    D = b * b - 4 * a * c
    def aut(t, w):
        Mx = matrix(ZZ, [[(t - b * w) // 2, -c * w], [a * w, (t + b * w) // 2]])
        G = matrix(QQ, [[a, b / 2], [b / 2, c]])
        assert Mx.det() == 1 and Mx.transpose() * G * Mx == G
        return Mx
    if D > 0:
        e = pari.quadunit(D)
        a0, b0 = ZZ(e.real()), ZZ(e.imag())     # e = a0 + b0*w, w = quadgen(D)
        t, w = (2 * a0, b0) if D % 4 == 0 else (2 * a0 + b0, b0)
        if (t * t - D * w * w) // 4 == -1:      # norm -1: square it
            t, w = (t * t + D * w * w) // 2, t * w
        assert (t * t - D * w * w) == 4
        return aut(t, w), False
    if D == -3: return aut(1, 1), True
    if D == -4: return aut(0, 1), True
    return matrix(ZZ, [[-1, 0], [0, -1]]), True

def qf_reps(a, b, c, k):
    """All solutions of a u^2 + b u v + c v^2 = k up to SO(Q)(Z) (PARI qfbsolve, flag 3)."""
    r = pari.qfbsolve(pari.Qfb(a, b, c), k, 3)
    return [(ZZ(s[0]), ZZ(s[1])) for s in r]

def orbit_residues(Mx, finite, w0, M):
    """Residues mod M of the SO(Q)(Z)-orbit of w0; yields (residue, word) with word = (sign, j)."""
    out = []
    m00, m01, m10, m11 = [int(z_) % M for z_ in Mx.list()]
    s0 = (int(w0[0]) % M, int(w0[1]) % M); s = s0; j = 0
    while True:
        out.append((s, (1, j))); out.append((((-s[0]) % M, (-s[1]) % M), (-1, j)))
        s = ((m00 * s[0] + m01 * s[1]) % M, (m10 * s[0] + m11 * s[1]) % M); j += 1
        if s == s0: break
        if j > 10**7: raise RuntimeError("orbit too long")
    return out

def orbit_point(Mx, w0, word):
    sg, j = word
    w = (Mx ** j) * vector(ZZ, w0)
    return (sg * w[0], sg * w[1])

# ---------------------------------------------------------------- D6
def D6(f, P, Q, mode, control=None):
    A, B, m = forms(P); A2, B2, m2 = forms(Q)
    R1 = abs(res_forms(A, B, m)); R2 = abs(res_forms(A2, B2, m2))
    if control == 'R=1': R1 = R2 = 1            # deliberate error: bound on |B(u,v)| replaced by 1
    fac = (B * B2).factor()
    irr = [RU(g) for g, e in fac if RU(g).degree() > 0]
    Phi = prod(irr); n = Phi.degree()
    cA, cB, cA2, cB2 = coeffs(A, m), coeffs(B, m), coeffs(A2, m2), coeffs(B2, m2)
    info = dict(m=m, m2=m2, R1=R1, R2=R2, Phi=Phi, n=n, A=A, B=B, A2=A2, B2=B2)
    def mult(F, g):
        e = 0
        while F != 0 and g.divides(F): F = F // g; e += 1
        return e, F
    def ok(U, V):
        b1 = ev(cB, U, V); b2 = ev(cB2, U, V)
        if control == 'nodiv': return b1 != 0 and b2 != 0     # deliberate error: divisibility dropped
        return b1 != 0 and b2 != 0 and ev(cA, U, V) % b1 == 0 and ev(cA2, U, V) % b2 == 0
    def divisors_k(c, e, R):
        """k != 0 with c k^e | R."""
        ks = [k for k in ZZ(R).divisors() if R % (c * k**e) == 0]
        return sorted(set(ks + [-k for k in ks]), key=abs)
    def kbound(c, e, R):
        """largest K >= 0 with |c| K^e <= R (literal mode: K = R)."""
        if mode == 'literal': return R
        return ZZ(R // abs(c)).nth_root(e, truncate_mode=True)[0] if abs(c) <= R else 0
    def krange(c, e, R):
        if mode in ('literal', 'tight'):
            K = kbound(c, e, R)
            if 2 * K > CAP: return None
            return [s * k for k in range(1, K + 1) for s in (1, -1)]
        return divisors_k(abs(c), e, R)

    if n >= 3:
        info['case'] = 'n>=3'; return None, info
    if n == 1:
        l = irr[0]; al, be = ZZ(l.coefficient({u: 1, v: 0})), ZZ(l.coefficient({u: 0, v: 1}))
        e1, c1 = mult(B, l); e2, c2 = mult(B2, l)
        c1, c2 = ZZ(c1), ZZ(c2)
        info.update(case='n=1', l=l, e=e1, e2=e2, c1=c1, c2=c2)
        g_, s_, t_ = xgcd(al, be); assert g_ == 1
        ks = krange(c1, e1, R1)
        if ks is None: info['work'] = 2 * kbound(c1, e1, R1); return 'skipped', info
        work = sum(lcm(abs(c1 * k**e1), abs(c2 * k**e2)) for k in ks)
        info['work'] = work
        if work > CAP: return 'skipped', info
        for k in ks:
            uk, vk = s_ * k, t_ * k
            Mk = lcm(abs(c1 * k**e1), abs(c2 * k**e2))
            for j in range(Mk):
                U, V = uk + be * j, vk - al * j
                if ok(U, V):
                    info['k'] = k; return (U, V), info
        return None, info
    if all(g.degree() == 1 for g in irr):                 # n = 2 split
        l1, l2 = irr
        e1, r = mult(B, l1); e2, c1 = mult(r, l2)
        f1, r = mult(B2, l1); f2, c2 = mult(r, l2)
        c1, c2 = ZZ(c1), ZZ(c2)
        info.update(case='n=2 split', l1=l1, l2=l2, e=(e1, e2), e2=(f1, f2), c1=c1, c2=c2)
        Mat = matrix(QQ, [[l1.coefficient({u: 1, v: 0}), l1.coefficient({u: 0, v: 1})],
                          [l2.coefficient({u: 1, v: 0}), l2.coefficient({u: 0, v: 1})]])
        Mi = Mat.inverse()
        def side(i):
            # bound k_i with the form in which the factor occurs (B if e_i >= 1, else B')
            ei, fi = (e1, f1) if i == 0 else (e2, f2)
            if mode == 'literal':
                return max(R1, R2), (lambda: [s * k for k in range(1, max(R1, R2) + 1) for s in (1, -1)])
            if mode == 'tight':
                K = kbound(c1, ei, R1) if ei >= 1 else kbound(c2, fi, R2)
                return K, (lambda: [s * k for k in range(1, K + 1) for s in (1, -1)])
            L = krange(c1, ei, R1) if ei >= 1 else krange(c2, fi, R2)
            return len(L) // 2, (lambda: L)
        (n1, g1), (n2, g2) = side(0), side(1)
        info['work'] = 4 * n1 * n2
        if info['work'] > CAP: return 'skipped', info
        K1, K2 = g1(), g2()
        for k1 in K1:
            for k2 in K2:
                w = Mi * vector(QQ, [k1, k2])
                if w[0].denominator() == 1 and w[1].denominator() == 1:
                    U, V = ZZ(w[0]), ZZ(w[1])
                    if ok(U, V):
                        info['k'] = (k1, k2); return (U, V), info
        return None, info
    # n = 2 non-split
    N = irr[0]
    a, b, c = [ZZ(N.coefficient({u: 2 - i, v: i})) for i in range(3)]
    e1, c1 = mult(B, N); e2, c2 = mult(B2, N)
    c1, c2 = ZZ(c1), ZZ(c2)
    Mx, finite = unit_group_gen(a, b, c)
    info.update(case='n=2 non-split', N=N, disc=b * b - 4 * a * c, e=e1, e2=e2, c1=c1, c2=c2)
    if mode == 'literal':     # k = 1, -1, 2, -2, ..., R1 (lazily: R1 may be large; work is capped below)
        ks = (s_ * k for k in range(1, R1 + 1) for s_ in (1, -1))
    else:
        ks = krange(c1, e1, R1)
    if ks is None or (mode != 'literal' and len(ks) > CAP_QF):
        info['work'] = len(ks) if ks else 2 * kbound(c1, e1, R1); return 'skipped', info
    work = 0
    for k in ks:
        Mk = lcm(abs(c1 * k**e1), abs(c2 * k**e2))
        reps = qf_reps(a, b, c, k)
        if not reps: continue          # N = k has no solution: (H3) answers no for every class
        if mode == 'literal':
            # literal mode is run while the classes enumerated so far stay under CAP
            work += Mk**2
            if work > CAP: info['work'] = 'over %d (classes, reached at k=%s)' % (CAP, k); return 'skipped', info
        # residues mod M_k of all solutions of N = k  (H3 stand-in)
        res = {}
        for w0 in reps:
            for s, word in orbit_residues(Mx, finite, w0, Mk):
                res.setdefault(s, (w0, word))
        if mode == 'literal':
            # exactly as written: every class (u0, v0) mod M_k satisfying the two divisibilities, then (H3)
            for u0 in range(Mk):
                for v0 in range(Mk):
                    if control == 'nodiv' or (ev(cA, u0, v0) % (c1 * k**e1) == 0 and ev(cA2, u0, v0) % (c2 * k**e2) == 0):
                        if (u0, v0) in res:
                            w0, word = res[(u0, v0)]
                            U, V = orbit_point(Mx, w0, word)
                            assert (U - u0) % Mk == 0 and (V - v0) % Mk == 0
                            info['k'] = k; info['class'] = (u0, v0, Mk, (U - u0) // Mk, (V - v0) // Mk)
                            return (U, V), info
        else:
            # same predicate, enumerated from the solution side
            for (u0, v0), (w0, word) in sorted(res.items()):
                if control == 'nodiv' or (ev(cA, u0, v0) % (c1 * k**e1) == 0 and ev(cA2, u0, v0) % (c2 * k**e2) == 0):
                    U, V = orbit_point(Mx, w0, word)
                    info['k'] = k; info['class'] = (u0, v0, Mk, (U - u0) // Mk, (V - v0) // Mk)
                    return (U, V), info
    return None, info

# ---------------------------------------------------------------- D3 (Lemma 2.3), auxiliary
def D3(f):
    """Lemma 2.3: all (a,b) in Z^2 with R1(a) = 0 and f(a,b) = 0, R1 = Res_y(f, df/dx)."""
    R1 = f.resultant(f.derivative(x), y)
    assert R1 != 0
    R1 = R1.univariate_polynomial()
    pts = []
    for a_ in R1.roots(ring=ZZ, multiplicities=False):
        g = f.subs(x=a_).univariate_polynomial()
        pts += [(a_, b_) for b_ in g.roots(ring=ZZ, multiplicities=False)]
    return pts

# ---------------------------------------------------------------- brute force (independent control)
def brute(f, X):
    """Integer points of f with |x| <= X (first one found), by integer roots of f(a, y) for each a."""
    Px = PolynomialRing(QQ, 'X'); Pw = PolynomialRing(QQ, 'w')
    cl = [Px(f.coefficient({y: i}).univariate_polynomial()) if f.coefficient({y: i}) != 0 else Px(0)
          for i in range(f.degree(y) + 1)]
    for a_ in range(-X, X + 1):
        g = Pw([c_(a_) for c_ in cl])
        assert g != 0
        r = g.roots(ring=ZZ, multiplicities=False)
        if r: return [(a_, r[0])]
    return []

def brute_conic(a2, b2, c, X):
    """x, y with a2 x^2 + b2 y^2 = c, |x| <= X (diagonal conic, b2 != 0)."""
    for X_ in range(0, X + 1):
        r = c - a2 * X_ * X_
        if r % b2 == 0:
            q = r // b2
            if q >= 0:
                s = isqrt(q)
                if s * s == q: return [(X_, s)]
    return []

# ---------------------------------------------------------------- checks of the input (Lemma 2.5 etc.)
def implicit(P, Q):
    """Primitive irreducible f with f(P,Q)=0, from Res_T."""
    S2 = PolynomialRing(QQ, 'x,y,T'); X_, Y_, TT = S2.gens()
    P, Q = FT(P), FT(Q)
    g1 = P.denominator()(TT) * X_ - P.numerator()(TT)
    g2 = Q.denominator()(TT) * Y_ - Q.numerator()(TT)
    r = g1.resultant(g2, TT)
    r = RX(r)
    for g, e in r.factor():
        if g.degree() > 0 and g(P, Q) == 0:
            g = g * lcm([cc.denominator() for cc in g.coefficients()])
            g = g / gcd([ZZ(cc) for cc in g.coefficients()])
            return RX(g)

def check_input(f, P, Q):
    P, Q = FT(P), FT(Q)
    vanishes = (f(P, Q) == 0)
    irr = (len(f.factor()) == 1 and f.factor()[0][1] == 1)
    degP = max(P.numerator().degree(), P.denominator().degree())
    degQ = max(Q.numerator().degree(), Q.denominator().degree())
    dx, dy = f.degree(x), f.degree(y)
    biratl = (degP == dy and degQ == dx)
    # a non-singular rational point (Lemma 2.2 => absolutely irreducible)
    nonsing = False
    for t0 in range(-5, 6):
        try:
            p0, q0 = P(t0), Q(t0)
        except ZeroDivisionError:
            continue
        if f.derivative(x)(p0, q0) != 0 or f.derivative(y)(p0, q0) != 0:
            nonsing = True; break
    return dict(vanishes=vanishes, irreducible_Q=irr, degP=degP, degQ=degQ, dx=dx, dy=dy,
                birational_by_L25=biratl, nonsingular_rational_point=nonsing)

def genus(f):
    return Curve(f).genus()

# ---------------------------------------------------------------- driver
RESULTS = []

def run(name, f, P, Q, X=2000, conic=None, expect=None, modes=('literal', 'tight', 'div'), want_genus=True,
        skip_input_check=False, control=None):
    t0 = time.time()
    f = RX(f)
    print("=" * 100); print("TEST", name); print("  f =", f)
    print("  P =", FT(P), "   Q =", FT(Q))
    chk = check_input(f, P, Q)
    print("  input:", chk, (" genus = %s" % genus(f)) if want_genus else "")
    answers = {}; xs_found = None
    for md in modes:
        sol, info = D6(f, P, Q, md, control)
        if sol == 'skipped':
            print("  [%s] skipped: work %s > cap" % (md, info['work'])); continue
        line = "  [%s] n=%s case=%s R1=%s R2=%s Phi=%s" % (md, info['n'], info['case'], info['R1'], info['R2'],
                                                         info['Phi'])
        for kk in ('e', 'e2', 'c1', 'c2', 'disc'):
            if kk in info: line += " %s=%s" % (kk, info[kk])
        print(line)
        if sol is None:
            answers[md] = 'NO'; print("  [%s] D6: NO" % md)
        else:
            U, V = sol
            xa = ZZ(ev(coeffs(info['A'], info['m']), U, V)) / ZZ(ev(coeffs(info['B'], info['m']), U, V))
            ya = ZZ(ev(coeffs(info['A2'], info['m2']), U, V)) / ZZ(ev(coeffs(info['B2'], info['m2']), U, V))
            tt = 'oo' if V == 0 else QQ(U) / QQ(V)
            good = xa in ZZ and ya in ZZ and f(xa, ya) == 0
            if not good:
                assert control is not None, "D6 point fails substitution"
                answers[md] = 'YES(invalid)'
                print("  [%s] D6: YES but the point (x,y)=(%s,%s) at (u,v)=(%s,%s) is NOT an integer point: "
                      "re-verification by substitution rejects it" % (md, xa, ya, U, V))
                continue
            if V != 0:
                assert FT(P)(tt) == xa and FT(Q)(tt) == ya
            answers[md] = 'YES'; xs_found = xa
            sx = str(xa) if len(str(xa)) < 60 else "%s...(%d digits)" % (str(xa)[:20], len(str(abs(xa))))
            sy = str(ya) if len(str(ya)) < 60 else "%s...(%d digits)" % (str(ya)[:20], len(str(abs(ya))))
            print("  [%s] D6: YES  k=%s class=%s  (u,v)=(%s,%s) t=%s  (x,y)=(%s,%s)  f(x,y)=0 verified"
                  % (md, info.get('k'), info.get('class'), U if len(str(U)) < 40 else '<%d digits>' % len(str(U)),
                     V if len(str(V)) < 40 else '<%d digits>' % len(str(V)),
                     tt if len(str(tt)) < 40 else '<big>', sx, sy))
    d3 = D3(f)
    print("  D3 (Lemma 2.3) integer points with R1(a)=0:", d3)
    if conic: bf = brute_conic(conic[0], conic[1], conic[2], X)
    else: bf = brute(f, X)
    print("  brute force |x| <= %d:" % X, bf[:3] if bf else "none")
    vals = set(answers.values())
    consistent = len(vals) <= 1
    d6 = vals.pop() if len(vals) == 1 else 'INCONSISTENT'
    overall = 'YES' if (d6 == 'YES' or d3) else d6
    agree = ((not bf) or overall == 'YES') and 'invalid' not in d6
    verdict = "agree" if (agree and consistent) else "DISAGREE"
    if 'invalid' in d6: verdict += " (D6 output rejected by substitution)"
    if overall == 'YES' and not bf and d6 == 'YES':
        assert abs(xs_found) > X, "brute force missed a point inside its box"
        verdict += " (D6 point has |x| > %d, outside the brute-force box)" % X
    if expect is not None and overall != expect: verdict += " [expected %s]" % expect
    print("  => D6 %s, D3 %s, D3+D6 %s; modes consistent: %s; brute force: %s; %s   (%.1fs)"
          % (d6, 'YES' if d3 else 'NO', overall, consistent, 'YES' if bf else 'none in box', verdict, time.time() - t0))
    RESULTS.append((name, d6, overall, bool(bf), verdict))
    sys.stdout.flush()
    return overall, verdict

def conic_param(fc, x0, y0):
    """Pencil of lines through the rational point (x0,y0) of the conic fc: x = x0 + s, y = y0 + T s."""
    S2 = PolynomialRing(FT, 'ss'); ss = S2.gen()
    g = S2(RX(fc)(x0 + ss, y0 + T * ss))
    assert g[0] == 0
    sT = -g[1] / g[2]
    return x0 + sT, y0 + T * sT

if not globals().get('_NOMAIN'):
    tests = sys.argv[1:]
    def want(n): return not tests or n in tests

    # 1. one place at infinity, polynomial parametrisation
    if want('1a'):
        run('1a  y = x^3 - 2x + 1', y - (x**3 - 2 * x + 1), T, T**3 - 2 * T + 1, expect='YES')
    if want('1b'):
        P, Q = (T**2 - T) / 2, (T**3 + T) / 3
        run('1b  x=(T^2-T)/2, y=(T^3+T)/3 (non-integral coefficients)', implicit(P, Q), P, Q, X=3000, expect='YES')
    if want('1c'):
        run('1c  (y - x^2)^2 - x^5 = 0  [P=T^2, Q=T^4+T^5]', (y - x**2)**2 - x**5, T**2, T**4 + T**5, expect='YES')
    # 2. one place at infinity, congruence obstruction
    if want('2a'):
        P, Q = (T**2 + 1) / 2, T**3 / 2
        run('2a  x=(T^2+1)/2, y=T^3/2 (no integer points)', implicit(P, Q), P, Q, X=3000, expect='NO')
    if want('2b'):
        P, Q = (T**2 + T + 1) / 3, (T**3 + 2) / 3     # T^2+T+1 = 0 mod 3 iff T = 1 mod 3; T^3+2 = 0 mod 3 iff T = 1 mod 3
        run('2b  x=(T^2+T+1)/3, y=(T^3+2)/3 (points exist only at T=1 mod 3)', implicit(P, Q), P, Q, X=3000)
    if want('2c'):
        P, Q = (T**2 + T + 1) / 3, (T**3 + 1) / 3     # first needs T=1 mod 3, second T=2 mod 3
        run('2c  x=(T^2+T+1)/3, y=(T^3+1)/3 (no integer points)', implicit(P, Q), P, Q, X=3000, expect='NO')
    # 3. two rational places at infinity
    if want('3a'):
        run('3a  xy = 6', x * y - 6, T, 6 / T, expect='YES')
    if want('3b'):
        run('3b  (x-1)(y+2) = 5', (x - 1) * (y + 2) - 5, T + 1, 5 / T - 2, expect='YES')
    if want('3c'):
        run('3c  (2x+1)(2y+1) = 2', (2 * x + 1) * (2 * y + 1) - 2, (T - 1) / 2, (2 / T - 1) / 2, expect='NO')
    if want('3d'):
        run('3d  (2x+1)(2y+1) = 3', (2 * x + 1) * (2 * y + 1) - 3, (T - 1) / 2, (3 / T - 1) / 2, expect='YES')
    # 4. two conjugate real places (Pell type)
    if want('4a'):
        fc = x**2 - 61 * y**2 - 1; P, Q = conic_param(fc, 1, 0)
        run('4a  x^2 - 61y^2 = 1', fc, P, Q, conic=(1, -61, 1), X=10**6, expect='YES')
    if want('4b'):
        fc = x**2 - 61 * y**2 + 1; P, Q = conic_param(fc, 29718, 3805)
        run('4b  x^2 - 61y^2 = -1 (param through (29718,3805))', fc, P, Q, conic=(1, -61, -1), X=10**6, expect='YES')
    if want('4b2'):
        fc = x**2 - 61 * y**2 + 1; P, Q = conic_param(fc, QQ(5) / 6, QQ(1) / 6)
        run('4b2 x^2 - 61y^2 = -1 (param through (5/6,1/6))', fc, P, Q, conic=(1, -61, -1), X=10**6, expect='YES')
    if want('4c'):
        fc = x**2 - 34 * y**2 + 1; P, Q = conic_param(fc, QQ(3) / 5, QQ(1) / 5)
        run('4c  x^2 - 34y^2 = -1 (rational points, no integer points)', fc, P, Q, conic=(1, -34, -1), X=10**6,
            expect='NO')
    if want('4d'):
        fc = x**2 - 17 * y**2 - 2; P, Q = conic_param(fc, QQ(5) / 2, QQ(1) / 2)
        run('4d  x^2 - 17y^2 = 2 (rational points, no integer points)', fc, P, Q, conic=(1, -17, 2), X=10**6,
            expect='NO')
    if want('4e'):
        fc = x**2 - 109 * y**2 + 1; P, Q = conic_param(fc, QQ(10) / 3, QQ(1) / 3)
        run('4e  x^2 - 109y^2 = -1 (fundamental x = 8890182 > 10^6)', fc, P, Q, conic=(1, -109, -1), X=10**6,
            expect='YES')
    if want('4f'):
        fc = x**2 - 1621 * y**2 + 1; P, Q = conic_param(fc, QQ(39) / 10, QQ(1) / 10)
        run('4f  x^2 - 1621y^2 = -1 (fundamental x has 38 digits)', fc, P, Q, conic=(1, -1621, -1), X=10**6,
            expect='YES')
    if want('4g'):
        fc = x**2 - 61 * y**2 - 1; P0, Q0 = conic_param(fc, 1, 0)
        P, Q = P0 + Q0**2 + 3, Q0**3 - P0
        S3 = PolynomialRing(QQ, 'X,Y,yy'); X_, Y_, yy = S3.gens()
        r = ((X_ - yy**2 - 3)**2 - 61 * yy**2 - 1).resultant(Y_ - yy**3 + (X_ - yy**2 - 3), yy)
        fimg = RX(r.subs(yy=0)(x, y, 0))
        fimg = fimg / gcd([ZZ(cc) for cc in fimg.coefficients()])
        print("image curve: factors over Q:", [(g.degree(), e) for g, e in fimg.factor()])
        run('4g  image of x^2-61y^2=1 under (x,y) -> (x+y^2+3, y^3-x)', fimg, P, Q, X=300, expect='YES')
    # 5. two conjugate imaginary places
    if want('5a'):
        fc = x**2 + y**2 - 25; P, Q = conic_param(fc, 5, 0)
        run('5a  x^2 + y^2 = 25', fc, P, Q, conic=(1, 1, 25), X=10**4, expect='YES')
    if want('5b'):
        fc = 2 * x**2 + 2 * y**2 - 1; P, Q = conic_param(fc, QQ(1) / 2, QQ(1) / 2)
        run('5b  2x^2 + 2y^2 = 1 (rational points, no integer points)', fc, P, Q, conic=(2, 2, 1), X=10**4, expect='NO')
    if want('5c'):
        fc = x**2 + 7 * y**2 - 2; P, Q = conic_param(fc, QQ(1) / 2, QQ(1) / 2)
        run('5c  x^2 + 7y^2 = 2 (rational points, no integer points)', fc, P, Q, conic=(1, 7, 2), X=10**4, expect='NO')
    if want('5d'):
        fc = x**2 + 3 * y**2 - 7; P, Q = conic_param(fc, 2, 1)
        run('5d  x^2 + 3y^2 = 7 (disc -12 order)', fc, P, Q, conic=(1, 3, 7), X=10**4, expect='YES')
    if want('5e'):
        fc = x**2 + y**2 - 25; P, Q = conic_param(fc, QQ(7) / 5, QQ(24) / 5)
        run('5e  x^2 + y^2 = 25 (param through (7/5,24/5))', fc, P, Q, conic=(1, 1, 25), X=10**4, expect='YES')
    if want('5f'):
        fc = x**2 + x * y + y**2 - 7; P, Q = conic_param(fc, 1, 2)
        run('5f  x^2 + xy + y^2 = 7 (disc -3, unit group of order 6)', fc, P, Q, X=300, expect='YES')
    if want('4h'):
        fc = x**2 - 2 * y**2 - 7; P, Q = conic_param(fc, 3, 1)
        run('4h  x^2 - 2y^2 = 7', fc, P, Q, conic=(1, -2, 7), X=10**4, expect='YES')
    # 6. binomial curves, Lemma 2.8 Case 2
    if want('6a'):
        # alpha x^p = beta y^q, alpha=2, beta=3, p=3, q=2; v p - u q = 1, v in [0,q): v=1, u=1
        al, be, p, q = 2, 3, 3, 2; vv = 1; uu = 1; assert vv * p - uu * q == 1
        run('6a  2x^3 = 3y^2', al * x**p - be * y**q, QQ(be / al)**vv * T**q, QQ(be / al)**uu * T**p, expect='YES')
    if want('6b'):
        # alpha x^p y^q = beta, alpha=1, beta=72, p=2, q=3; v p + u q = 1: v=2, u=-1
        al, be, p, q = 1, 72, 2, 3; vv = 2; uu = -1; assert vv * p + uu * q == 1
        run('6b  x^2 y^3 = 72', al * x**p * y**q - be, QQ(be / al)**vv * T**q, QQ(be / al)**uu * T**(-p), expect='YES')
    if want('6c'):
        al, be, p, q = 1, 5, 2, 3; vv = 2; uu = -1
        run('6c  x^2 y^3 = 5 (no integer points)', al * x**p * y**q - be, QQ(be / al)**vv * T**q,
            QQ(be / al)**uu * T**(-p), expect='NO')

    # ------------------------------------------------------------ self-test of the (H3) stand-in
    if want('H3'):
        print("=" * 100); print("TEST H3  stand-in for (H3): residues mod M of {N(u,v) = k} vs. a direct box search")
        t0 = time.time(); nchk = 0
        for (a_, b_, c_) in [(1, 0, 1), (1, 1, 1), (1, 0, 3), (2, 2, 3), (1, 0, 7), (3, 1, 5),
                             (1, 0, -61), (1, 0, -2), (2, 0, -1), (1, 1, -1), (61, 0, -1), (3, 1, -5)]:
            Mx, finite = unit_group_gen(a_, b_, c_)
            Dd = b_ * b_ - 4 * a_ * c_
            Bx = 40 if Dd < 0 else 400
            box = {}
            for U in range(-Bx, Bx + 1):
                for V in range(-Bx, Bx + 1):
                    val = a_ * U * U + b_ * U * V + c_ * V * V
                    if val != 0 and abs(val) <= 60: box.setdefault(val, []).append((U, V))
            for k in range(-60, 61):
                if k == 0: continue
                reps = qf_reps(a_, b_, c_, k)
                for M in (1, 2, 3, 4, 6, 9, 10, 12):
                    res = {}
                    for w0 in reps:
                        for s0, word in orbit_residues(Mx, finite, w0, M): res.setdefault(s0, (w0, word))
                    boxres = {(U % M, V % M) for (U, V) in box.get(k, [])}
                    for s0, (w0, word) in res.items():      # every orbit residue is realised by an exact solution
                        U, V = orbit_point(Mx, w0, word)
                        assert a_ * U * U + b_ * U * V + c_ * V * V == k and (U % M, V % M) == s0
                    if Dd < 0:
                        # definite: the smallest eigenvalue of each form here is >= 1/2, so |k| <= 60 forces |u|,|v| <= 11 < 40
                        assert boxres == set(res), (a_, b_, c_, k, M)
                    else:
                        assert boxres <= set(res), (a_, b_, c_, k, M)
                    nchk += 1
        print("  %d (form, k, M) triples: orbit residues realised exactly; equal to box residues (definite), "
              "contain box residues (indefinite)   (%.1fs)" % (nchk, time.time() - t0))
        RESULTS.append(('H3  stand-in self-test', 'pass', '-', True, 'agree'))

    # ------------------------------------------------------------ controls that must fail
    if want('C1'):
        # non-birational parametrisation: (P(T^2), Q(T^2)) for x^2 - 61 y^2 = -1 through (5/6, 1/6)
        fc = x**2 - 61 * y**2 + 1; P, Q = conic_param(fc, QQ(5) / 6, QQ(1) / 6)
        print("\nCONTROL C1 (must fail): non-birational parametrisation T -> T^2 composed")
        run('C1  x^2 - 61y^2 = -1 with (P(T^2), Q(T^2))', fc, P(T**2), Q(T**2), conic=(1, -61, -1), X=10**6,
            expect='YES', modes=('div',))
    if want('C2'):
        print("\nCONTROL C2 (must fail): D6 with the divisibility tests B|A, B'|A' dropped")
        P, Q = (T**2 + 1) / 2, T**3 / 2
        run('C2a 2a without divisibility tests', implicit(P, Q), P, Q, X=3000, expect='NO', control='nodiv')
        fc = 2 * x**2 + 2 * y**2 - 1; P, Q = conic_param(fc, QQ(1) / 2, QQ(1) / 2)
        run('C2b 5b without divisibility tests', fc, P, Q, conic=(2, 2, 1), X=10**4, expect='NO', control='nodiv')
    if want('C3'):
        print("\nCONTROL C3 (must fail): D6 with R1 = R2 = 1 in place of the resultants")
        fc = x**2 - 61 * y**2 + 1; P, Q = conic_param(fc, QQ(5) / 6, QQ(1) / 6)
        run('C3  4b2 with R1 = R2 = 1', fc, P, Q, conic=(1, -61, -1), X=10**6, expect='YES', control='R=1')

    print("\n" + "=" * 100 + "\nSUMMARY")
    for r_ in RESULTS: print("  %-62s D6=%-11s D3+D6=%-11s brute=%-5s %s" % r_)
