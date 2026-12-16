# Sanity test of the explicit non-split decision procedure (Theorem B of the paper, Part II).
# Exact integer arithmetic only.
# Conventions (Lagarias, arXiv math/0611209v2 §4-5): form (a,b,c) = a x^2 + 2b xy + c y^2, determinant
# D = b^2 - ac; Q∘S means Q(Sx); reduced iff 0 < b < √D and √D - b < |a| < √D + b.
import math, random, sys, time, functools
from math import isqrt, gcd

def isqrt_floor(n): return isqrt(n)
def lt_sqrt(x, D):   # x < √D  for integer x
    return x < 0 or x*x < D
def ceil_div_sqrt(b, c, D):
    # smallest integer t with t*c >= √D + b, for c > 0.  (√D irrational)
    t = (isqrt(D) + b)//c - 1
    while not (t*c - b >= 0 and (t*c - b)**2 > D): t += 1
    return t
def floor_div_sqrt(b, c, D):
    # largest integer t with t*c <= √D + b  (c>0)
    return ceil_div_sqrt(b, c, D) - 1

def apply(Q, S):
    a,b,c = Q; (p,q),(r,s) = S
    # Q(Sx) with x=(x',y'): x = p x' + q y', y = r x' + s y'
    A = a*p*p + 2*b*p*r + c*r*r
    B = a*p*q + b*(p*s + q*r) + c*r*s
    C = a*q*q + 2*b*q*s + c*s*s
    return (A,B,C)
def mul(S,T):
    return ((S[0][0]*T[0][0]+S[0][1]*T[1][0], S[0][0]*T[0][1]+S[0][1]*T[1][1]),
            (S[1][0]*T[0][0]+S[1][1]*T[1][0], S[1][0]*T[0][1]+S[1][1]*T[1][1]))
def sqrt_minus_lt(b, x, D):   # √D - b < x  <=> √D < x + b
    return (x + b) > 0 and (x+b)**2 > D
def abs_lt_sqrt_plus(x, b, D): # x < √D + b <=> x - b < √D
    return lt_sqrt(x - b, D)
def reduced(Q, D):
    a,b,c = Q
    return b > 0 and lt_sqrt(b, D) and sqrt_minus_lt(b, abs(a), D) and abs_lt_sqrt_plus(abs(a), b, D)

def rho(Q, D):
    """one step of the reduction operator of Lemma B3; returns (newform, S) with Q∘S = newform"""
    a,b,c = Q; assert c != 0
    if c*c > D:   # |c| > √D : b2 ≡ -b mod c with |b2| <= |c|/2
        m = abs(c); b2 = (-b) % m
        if 2*b2 > m: b2 -= m
    else:         # |c| < √D : b2 in (√D - |c|, √D)
        m = abs(c); b2 = (-b) % m
        # largest value ≡ b2 mod m below √D
        t = isqrt(D)  # floor √D; √D irrational so values < √D are <= t
        b2 = t - ((t - b2) % m)
        assert sqrt_minus_lt(b2, m, D) and lt_sqrt(b2, D)
    assert (b2 + b) % m == 0
    lam = -(b + b2)//c; assert lam*c == -(b+b2)
    S = ((0,1),(-1,lam))
    Qn = apply(Q,S); assert Qn[0] == c and Qn[1] == b2
    assert Qn[1]**2 - Qn[0]*Qn[2] == D and Qn[2] != 0
    return Qn, S

def reduce_full(Q, D):
    Q0 = Q; S = ((1,0),(0,1)); steps = 0
    while not reduced(Q, D):
        Q, T = rho(Q, D); S = mul(S,T); steps += 1
        assert steps < 10000
    assert apply(Q0, S) == Q   # ρ*(Q0) = Q0∘S_Q
    return Q, S, steps

def right_neighbor(Q, D):
    a1,b1,c1 = Q
    # λ with -√D - b1 < λ c1 < -√D - b1 + |c1|
    if c1 > 0:
        lam = -ceil_div_sqrt(b1, c1, D) + 1   # floor((-√D-b1)/c1)+1 = -ceil((√D+b1)/c1)+1
    else:
        # c1 < 0: dividing the window by c1 flips it: (√D+b1)/|c1| - 1 < λ < (√D+b1)/|c1|,
        # so λ = floor((√D+b1)/|c1|)
        lam = floor_div_sqrt(b1, -c1, D)
    # check window
    L = lam*c1  # need -√D - b1 < L < -√D - b1 + |c1|  <=>  √D - |c1| < -b1 - L < √D
    b2 = -b1 - L
    assert sqrt_minus_lt(b2, abs(c1), D) and lt_sqrt(b2, D), (Q, lam)
    # the window itself, exactly: -√D - b1 < L  <=>  -L - b1 < √D ;  L < -√D - b1 + |c1|  <=>  √D < |c1| - b1 - L
    assert lt_sqrt(-L - b1, D) and (abs(c1) - b1 - L) > 0 and (abs(c1) - b1 - L)**2 > D, (Q, lam)
    S = ((0,1),(-1,lam)); Qn = apply(Q,S); assert Qn[0]==c1 and Qn[1]==b2
    assert Qn[1]**2 - Qn[0]*Qn[2] == D and Qn[2]*c1 == b2*b2 - D
    assert reduced(Qn, D), (Q, Qn)
    return Qn, S

@functools.lru_cache(maxsize=None)
def principal_cycle(D):
    lam = isqrt(D); I = (1, lam, lam*lam - D)
    assert reduced(I, D) and apply((1, 0, -D), ((1, lam), (0, 1))) == I   # I∘S* = Ĩ
    forms = []; mats = []; Q = I; L = ((1,0),(0,1))
    while True:
        Q, S = right_neighbor(Q, D); L = mul(L, S)
        assert apply(I, L) == Q        # Ĩ∘L_j = Q^{(j)}  (5.3)
        forms.append(Q); mats.append(L)
        if Q == I: break
        assert len(forms) <= 4*D
    assert len(set(forms)) == len(forms)   # Lemma B4(iii)
    return I, forms, mats   # forms[j-1] = Q^{(j)}, mats[j-1] = L_j, U = mats[-1]

def inv(S):
    (p,q),(r,s) = S; assert p*s-q*r == 1
    return ((s,-q),(-r,p))

def solutions_orbits(D, K):
    """Lemma B2: list of (g, n, j, Sinv) orbit data"""
    I, forms, mats = principal_cycle(D)
    out = []
    g = 1
    while g*g <= abs(K):
        if K % (g*g) == 0:
            m = K//(g*g)
            for n in range(abs(m)):
                if (n*n - D) % m == 0:
                    l = (n*n - D)//m
                    Qn = (m, n, l)
                    Qr, Sn, _ = reduce_full(Qn, D)
                    if Qr in forms:
                        j = forms.index(Qr) + 1
                        out.append((g, n, j, inv(Sn)))
        g += 1
    return I, forms, mats, out

def vec(S, v): return (S[0][0]*v[0]+S[0][1]*v[1], S[1][0]*v[0]+S[1][1]*v[1])

def decide(D, K, Mp, inC, kmax=None, signs=(1, -1)):
    """∃ (X,Y): X^2 - D Y^2 = K and (X mod Mp, Y mod Mp) ∈ C ?  Returns (bool, witness or None)."""
    I, forms, mats, orbits = solutions_orbits(D, K)
    U = mats[-1]
    assert apply(I, U) == I            # Ĩ∘U = Ĩ
    Sstar = ((1, isqrt(D)), (0, 1))
    # order of U mod Mp
    def modm(S): return tuple(tuple(x % Mp for x in row) for row in S)
    Ub = modm(U); P = Ub; omega = 1
    Id = ((1 % Mp, 0), (0, 1 % Mp))
    while P != Id:
        P = modm(mul(P, Ub)); omega += 1
        assert omega <= Mp**3
    if kmax is not None: omega = min(omega, kmax)   # control: truncate the unit powers
    for (g, n, j, Sninv) in orbits:
        base = vec(mats[j-1], vec(Sninv, (1,0)))
        w = base
        for k in range(omega):
            v = vec(Sstar, w)
            for sgn in signs:
                X, Y = sgn*g*v[0], sgn*g*v[1]
                assert X*X - D*Y*Y == K, (D,K,X,Y)
                if inC(X % Mp, Y % Mp): return True, (X, Y)
            w = vec(U, w)
    return False, None

def brute(D, K, Mp, inC, B):
    for Y in range(-B, B+1):
        t = K + D*Y*Y
        if t < 0: continue
        X = isqrt(t)
        if X*X == t:
            for s in (X, -X):
                if inC(s % Mp, Y % Mp): return (s, Y)
    return None


# ---- Independent oracle: shares no code with the form/cycle machinery above. ----
# ε = x1 + y1√D, the fundamental solution of x^2 - D y^2 = 1, from the continued fraction of √D. Nagell,
# Introduction to Number Theory, Thms 108/108a (classical; read, not re-proved here): every orbit of the solutions
# of X^2 - D Y^2 = K under multiplication by ε^Z contains (x, y) with 0 <= y <= y1 sqrt(|K|)/sqrt(2(x1 ± 1))
# (+ for K > 0, - for K < 0), where Nagell's classes are orbits under ±ε^Z, so negatives are added. For K = ±1 the solutions are ±η^k, η the fundamental unit, directly.
def pell_fund(D):
    a0 = isqrt(D); m, d, a = 0, 1, a0
    p0, p1, q0, q1 = 1, a0, 0, 1
    while p1*p1 - D*q1*q1 not in (1, -1):
        m = d*a - m; d = (D - m*m)//d; a = (a0 + m)//d
        p0, p1 = p1, a*p1 + p0; q0, q1 = q1, a*q1 + q0
    return p1, q1, p1*p1 - D*q1*q1
def eps1(D):
    x, y, n = pell_fund(D)
    if n == -1: x, y = x*x + D*y*y, 2*x*y
    assert x*x - D*y*y == 1
    return x, y
def oracle_classes(D, K, Mp, ycap=3*10**6):
    """dict: class mod Mp of a solution of X^2 - D Y^2 = K  ->  (x, y, k) with the solution (x + y√D)ε^k in it.
    None if the Nagell bound exceeds ycap."""
    x1, y1 = eps1(D)
    if K in (1, -1):
        x, y, n = pell_fund(D)
        reps = [(x, y), (-x, -y)] if n == K else []
        if K == 1: reps += [(1, 0), (-1, 0)]
    else:
        den = 2*(x1 + 1) if K > 0 else 2*(x1 - 1)
        Ymax = isqrt(y1*y1*abs(K)//den)
        if Ymax > ycap: return None
        reps = []
        for y in range(0, Ymax + 1):
            t = K + D*y*y
            if t < 0: continue
            x = isqrt(t)
            if x*x == t: reps += [(x, y), (-x, y), (-x, -y), (x, -y)]   # Nagell's classes are ±ε^Z-orbits
    out = {}
    for (x, y) in reps:
        assert x*x - D*y*y == K
        cx, cy, k = x % Mp, y % Mp, 0; start = (cx, cy)
        while True:
            out.setdefault((cx, cy), (x, y, k))
            cx, cy = (cx*x1 + D*cy*y1) % Mp, (cx*y1 + cy*x1) % Mp; k += 1
            if (cx, cy) == start: break
    return out
def oracle_answer(D, K, Mp, inC):
    cl = oracle_classes(D, K, Mp)
    if cl is None: return None
    return any(inC(*c) for c in cl)

def test_norm(trials=400, seed=1):
    rnd = random.Random(seed); bad = 0; yes = 0; skipped = 0
    Ds = [d for d in range(2, 80) if isqrt(d)**2 != d]
    for _ in range(trials):
        D = rnd.choice(Ds); K = rnd.choice([k for k in range(-40, 41) if k != 0]); Mp = rnd.randint(1, 12)
        X0, Y0 = rnd.randrange(Mp), rnd.randrange(Mp)
        inC = lambda x, y, X0=X0, Y0=Y0: (x == X0 and y == Y0)
        ans, wit = decide(D, K, Mp, inC)
        br = brute(D, K, Mp, inC, 3000)
        if ans:
            yes += 1
            X, Y = wit; assert X*X - D*Y*Y == K and inC(X % Mp, Y % Mp)
        if br is not None and not ans:
            bad += 1; print("MISSED", D, K, Mp, X0, Y0, br)
        orc = oracle_answer(D, K, Mp, inC)
        if orc is None: skipped += 1
        elif orc != ans: bad += 1; print("ORACLE-DISAGREE", D, K, Mp, X0, Y0, "procedure", ans, "oracle", orc)
    print(f"norm-form test: {trials} instances, {yes} YES (all witnesses exact), {bad} missed brute-force solutions"
          f" or oracle disagreements; oracle compared on {trials - skipped}, skipped {skipped} (Nagell bound > 3e6)")
    return bad

def test_control():
    # Control: truncating the unit powers (kmax=1) must fail on an instance whose solutions in the class all need k >= 1.
    # Instance: D = 2, K = 1, M' = 100, class (X, Y) ≡ (17, 12) mod 100; the solutions of X^2 - 2Y^2 = 1 with
    # X, Y > 0 are (3, 2), (17, 12), (99, 70), ...
    D, K, Mp = 2, 1, 100
    inC = lambda x, y: (x, y) == (17, 12)
    full, w = decide(D, K, Mp, inC); trunc, _ = decide(D, K, Mp, inC, kmax=1)
    print("control: full procedure", full, w, "| unit powers truncated:", trunc, "(must be False)")
    return full and not trunc

def test_general(trials=300, seed=2):
    """Theorem B through Lemma B1: N(u,v)=k with (u,v) ≡ (u0,v0) mod M, N primitive indefinite."""
    rnd = random.Random(seed); bad = 0; yes = 0; skipped = 0
    for _ in range(trials):
        while True:
            a = rnd.choice([x for x in range(-9, 10) if x]); b = rnd.randint(-9, 9); c = rnd.choice([x for x in range(-9,10) if x])
            Delta = b*b - 4*a*c
            if Delta > 0 and isqrt(Delta)**2 != Delta and gcd(gcd(a,b),c) == 1: break
        k = rnd.choice([x for x in range(-30, 31) if x]); M = rnd.randint(1, 8); u0, v0 = rnd.randrange(M), rnd.randrange(M)
        K = 4*a*k; Mp = 2*abs(a)*M; X0, Y0 = 2*a*u0 + b*v0, v0
        inC = lambda x, y: ((y - Y0) % M == 0 and (x - b*y - (X0 - b*Y0)) % Mp == 0)
        ans, wit = decide(Delta, K, Mp, inC)
        # brute force on (u,v)
        br = None
        for v in range(-2000, 2001):
            # a u^2 + b v u + c v^2 - k = 0
            disc = (b*v)**2 - 4*a*(c*v*v - k)
            if disc < 0: continue
            s = isqrt(disc)
            if s*s != disc: continue
            for num in (-b*v + s, -b*v - s):
                if num % (2*a) == 0:
                    u = num//(2*a)
                    if (u - u0) % M == 0 and (v - v0) % M == 0: br = (u, v); break
            if br: break
        if ans:
            yes += 1; X, Y = wit
            assert (X - b*Y) % (2*a) == 0
            u = (X - b*Y)//(2*a); v = Y
            assert a*u*u + b*u*v + c*v*v == k and (u-u0) % M == 0 and (v-v0) % M == 0, (a,b,c,k,M,u0,v0,u,v)
        if br is not None and not ans:
            bad += 1; print("MISSED general", a,b,c,k,M,u0,v0,br)
        orc = oracle_answer(Delta, K, Mp, inC)
        if orc is None: skipped += 1
        elif orc != ans: bad += 1; print("ORACLE-DISAGREE general", a,b,c,k,M,u0,v0, "procedure", ans, "oracle", orc)
    print(f"general test: {trials} instances, {yes} YES (witness pulled back and checked), {bad} missed or oracle"
          f" disagreements; oracle compared on {trials - skipped}, skipped {skipped} (Nagell bound > 3e6)")
    return bad


def test_control_sign():
    # Second control: drop the ± of Lemma B2 (use only +). D = 2, K = 1, M' = 4, class (1, 0): the trivial
    # solution (1, 0) lies in it, and brute force confirms; the +-only procedure must answer False.
    D, K, Mp = 2, 1, 4
    inC = lambda x, y: (x, y) == (1, 0)
    full, w = decide(D, K, Mp, inC); plus, _ = decide(D, K, Mp, inC, signs=(1,))
    br = brute(D, K, Mp, inC, 100); assert 1*1 - D*0*0 == K
    print("control (sign): full procedure", full, w, "| brute force", br, "| + sign only:", plus, "(must be False)")
    return full and br is not None and not plus

# Fixed instances with large fundamental units. For each D: a YES instance whose class contains no solution with
# |Y| <= 3000 and, among those, is reached last on the oracle's ε-orbits mod M' (so it needs unit powers), and a NO instance (the
# lexicographically first class mod M' containing no solution, by the oracle).
FIXED = [(61, -3, 50), (109, -7, 49), (181, -1, 48), (1621, -1, 45), (4729494, 1, 44), (2*3*5*7*11*13 + 1, 1, 42)]

def test_fixed():
    bad = 0; n = 0
    for (D, K, Mp) in FIXED:
        x1, y1 = eps1(D)
        I, forms, mats = principal_cycle(D)
        cl = oracle_classes(D, K, Mp); assert cl is not None
        print(f"D={D}: 2p={len(forms)}, fundamental norm-1 unit has {len(str(x1))} digits; K={K}, M'={Mp}, "
              f"{len(cl)} solution classes mod M'")
        small = {(X % Mp, Y % Mp) for Y in range(-3000, 3001) for X in (isqrt(max(K + D*Y*Y, 0)),)
                 if K + D*Y*Y >= 0 and X*X == K + D*Y*Y for X in (X, -X)}
        tyes = max((c for c in cl if c not in small), key=lambda c: (cl[c][2], c))
        tno = next((x, y) for x in range(Mp) for y in range(Mp) if (x, y) not in cl)
        for target, expect in ((tyes, True), (tno, False)):
            n += 1
            inC = lambda x, y, t=target: (x, y) == t
            t0 = time.time(); ans, wit = decide(D, K, Mp, inC); dt = time.time() - t0
            br = brute(D, K, Mp, inC, 3000)
            line = f"  class {target}: procedure {ans} ({dt:.3f}s), oracle {expect}" + (f" (orbit of {cl[target][:2]}, ε^{cl[target][2]})" if expect else "") + f", brute |Y|<=3000 {br}"
            if ans:
                X, Y = wit
                assert X*X - D*Y*Y == K and (X % Mp, Y % Mp) == target
                line += f"\n    witness X = {X}\n            Y = {Y}\n    X^2 - {D} Y^2 = {X*X - D*Y*Y} checked, class checked"
            if ans != expect or (br is not None and not ans):
                bad += 1; line += "  DISAGREE"
            print(line)
    print(f"fixed instances: {n}, {bad} disagreements")
    return n, bad

if __name__ == "__main__":
    t0 = time.time()
    # the c1 < 0 branch of right_neighbor on the hand-checked case D = 22: Ĩ = (1,4,-6), λ = 1, neighbour (-6,2,3)
    assert right_neighbor((1, 4, -6), 22) == ((-6, 2, 3), ((0, 1), (-1, 1))); print("D=22 right neighbour check OK")
    b1 = test_norm(); b2 = test_general(); ok = test_control(); ok2 = test_control_sign(); nf, b3 = test_fixed()
    print(f"total runtime {time.time() - t0:.1f}s")
    print("ALL OK" if (b1 == 0 and b2 == 0 and b3 == 0 and ok and ok2) else "FAILURES")
