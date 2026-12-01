#!/usr/bin/env python3
"""Certify signs for the Hebbian F_b candidate. No Gemini modules are imported.

Run without options for the pure-Python, outward-rounded rational certificate.
Add --scan for the seeded NumPy scan and --csv PATH to save its aggregates.
The enclosure scale is exactly 2**200. Every arithmetic bound uses integers.
"""

import argparse
import csv
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

UNIT = 1 << 200


def ceildiv(x, y):
    return -((-x) // y)


def integer_root(n, power):
    if power == 2:
        return isqrt(n)
    low, high = 0, 1 << ceildiv(n.bit_length(), power)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**power <= n:
            low = mid
        else:
            high = mid
    return high if high**power == n else low


@dataclass(frozen=True)
class I:
    lo: int
    hi: int

    @classmethod
    def point(cls, n):
        f = Fraction(n) * UNIT
        return cls(f.numerator // f.denominator, ceildiv(f.numerator, f.denominator))

    def __add__(self, other):
        return I(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        ends = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return I(min(ends) // UNIT, ceildiv(max(ends), UNIT))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("denominator enclosure contains zero")
        return self * I(UNIT**2 // other.hi, ceildiv(UNIT**2, other.lo))

    def root(self, power):
        assert self.lo >= 0
        scale = UNIT**(power - 1)
        return I(integer_root(self.lo*scale, power), integer_root(self.hi*scale, power) + 1)

    def enclosure(self, digits=3):
        """Readable rational endpoints, rounded outward again for display."""
        places = 10**digits
        lower = self.lo*places // UNIT
        upper = ceildiv(self.hi*places, UNIT)
        def fixed(x):
            a, b = divmod(abs(x), places)
            return ('-' if x < 0 else '') + str(a) + (f'.{b:0{digits}d}' if digits else '')
        return '[' + fixed(lower) + ', ' + fixed(upper) + ']'


Z, O, TWO = [I.point(j) for j in range(3)]


def mat(values):
    return [[I.point(v) for v in row] for row in values]


def tr(x):
    return list(zip(*x))


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), Z)


def inner(x, y):
    return sum((dot(a, b) for a, b in zip(x, y)), Z)


def product(x, y):
    return [[dot(row, col) for col in tr(y)] for row in x]


def scale(x, c):
    return [[s*c for s in row] for row in x]


def add(x, y):
    return [[a+b for a, b in zip(row, col)] for row, col in zip(x, y)]


def subtract(x, y):
    return add(x, scale(y, -O))


def diag2(a, b):
    return [[a, Z], [Z, b]]


def certificate(m, w, half_tangent_den, a, tau):
    """A_2=diag(a,1). A third column of zeros can have any input eigenvalue."""
    d = half_tangent_den
    u, v = Fraction(d*d-1, d*d+1), Fraction(2*d, d*d+1)
    W = mat([[w[0]*u, -w[0]*v], [w[1]*v, w[1]*u]])
    M = diag2(*map(I.point, m))
    A = diag2(I.point(a), O)
    invM = diag2(*[O/I.point(x) for x in m])
    F = product(invM, W)
    WA = product(W, A)
    V = scale(subtract(product(F, A), W), TWO)
    N = scale(subtract(product(product(F, A), tr(F)), M), O/I.point(tau))
    S = product(WA, tr(W))
    partial = product(WA, tr(V))
    dS = add(partial, tr(partial))
    diff = S[0][0]-S[1][1]
    dis = (diff*diff + I.point(4)*S[0][1]*S[1][0]).root(2)
    splus = (S[0][0]+S[1][1]+dis)/TWO
    # Exact invariant det(S) = a (w1 w2)^2 avoids cancellation.
    sminus = I.point(a*(w[0]*w[1])**2)/splus
    unit = diag2(O, O)
    pp = scale(subtract(S, scale(unit, sminus)), O/(splus-sminus))
    projs = [pp, subtract(unit, pp)]
    roots = [splus.root(3), sminus.root(3)]
    T = add(*[scale(p, r) for p, r in zip(projs, roots)])
    invT = add(*[scale(p, O/r) for p, r in zip(projs, roots)])
    dT = diag2(Z, Z)
    for p, r in zip(projs, roots):
        for q, s in zip(projs, roots):
            dT = add(dT, scale(product(product(p, dS), q), O/(r*r+r*s+s*s)))
    dL = TWO * inner(subtract(product(invT, WA), W), V)
    dQ = inner(subtract(M, T), subtract(N, dT))
    return dL, dQ


def verify():
    tau = Fraction(49, 100)
    # First, conflicting b constraints for one fixed A, tau, k and n.
    m, w = (13, 630000), (560, 630000)
    h = [(wi**2-2*tau*mi**2)/(1-2*tau) for mi, wi in zip(m, w)]
    assert h == [15671719, 396900000000]
    assert all(1 < hi < 10**12 for hi in h)
    dl, dq = certificate(m, w, 500, 10**6, tau)
    ratio = dl/dq
    assert dq.lo > 0 and ratio.hi < I.point(Fraction(133, 1000)).lo
    print('Upper-bound state, kappa=10^6, tau=49/100')
    print('  H eigenvalues:', *h)
    print('  dL:', dl.enclosure(3), 'dQ:', dq.enclosure(3), 'dL/dQ:', ratio.enclosure(12))
    print('  dF(1/2):', (dl-dq*I.point(Fraction(1, 2))).enclosure(3))

    m, w, t, lam = Fraction(36), Fraction(512, 7), Fraction(64), Fraction(49)
    assert lam*w*w == t**3
    h = (w*w-2*tau*m*m)/(1-2*tau)
    assert 1 < h < 10**12
    v = 2*(lam/m-1)*w
    n = (lam*w*w/m**2-m)/tau
    td = 2*t*v/(3*w)
    dl = 2*(lam/t-1)*w*v
    dq = (m-t)*(n-td)
    assert dl == Fraction(-266240, 147) and dq == Fraction(-699712, 81)
    assert dl/dq == Fraction(8640, 41209) > Fraction(133, 1000)
    print('Lower-bound state, same A and tau')
    print('  H eigenvalues:', h, 1)
    print('  dL:', dl, 'dQ:', dq, 'dL/dQ:', dl/dq)
    # At tau=1/2 the entire historical window reduces to G=M^2.
    print('Exact endpoint examples with G=M^2, tau=1/2')
    for c, m, d, cutoff in [(1000, (4, 160), 20, Fraction(3)),
                             (100000, (40, 10000), 140, Fraction(1, 2))]:
        dl, dq = certificate(m, m, d, c, Fraction(1, 2))
        val = dl-I.point(cutoff)*dq
        assert dq.lo > 0 and val.hi < 0
        print('  kappa:', c, 'b:', cutoff, 'dL/dQ:', (dl/dq).enclosure(12),
              'dF:', val.enclosure(4))


def scan(csv_path, samples):
    import numpy as np
    rng = np.random.default_rng(20261201)

    def trans(x):
        return x.swapaxes(-1, -2)

    def diag(x):
        return np.eye(x.shape[-1])*x[..., None, :]

    def rotate(n, k):
        return np.linalg.qr(rng.normal(size=(samples, n, k)))[0]

    def evaluate(W, M, A, tau):
        WA = W*A
        U, sg, _ = np.linalg.svd(W*np.sqrt(A), full_matrices=False)
        r = sg**(2/3)
        T = U@diag(r)@trans(U)
        F = np.linalg.solve(M, W)
        V = 2*(F*A-W)
        N = ((F*A)@trans(F)-M)/tau
        K = trans(U)@WA@trans(V)@U
        a, b = r[..., :, None], r[..., None, :]
        dT = U@((K+trans(K))/(a*a+a*b+b*b))@trans(U)
        dL = np.sum(2*(U@((trans(U)@WA)/a)-W)*V, axis=(-1, -2))
        dQ = np.sum((M-T)*(N-dT), axis=(-1, -2))
        return dL, dQ

    rows = []
    for k in (2, 3):
        n = k+1
        for c in (100, 1000, 10000, 100000, 1000000):
            A = np.geomspace(c, 1, n)
            for tau in (.25, .45, .49, .5):
                for domain in ('cone', 'box+cone', 'history'):
                    m = c**rng.uniform(0, 1, size=(samples, k))
                    U = rotate(k, k)
                    h = c**rng.uniform(0, 1, size=(samples, k))
                    if domain == 'cone':
                        m *= 10**rng.uniform(-1, 1, size=(samples, k))
                        G = 2*tau*diag(m*m) + U@diag(h*h)@trans(U)
                    elif domain == 'box+cone':
                        base = np.maximum(1, 2*tau*m*m)
                        spare = np.sqrt(c*c-base)[..., :, None]*U
                        G = diag(base) + spare@diag((h/c)**2)@trans(spare)
                    else:
                        G = 2*tau*diag(m*m) + (1-2*tau)*U@diag(h*h)@trans(U)
                    W = np.linalg.cholesky(G)@trans(rotate(n, k))
                    dl, dq = evaluate(W, diag(m), A, tau)
                    assert np.all(np.isfinite(dl)) and np.all(np.isfinite(dq))
                    for b in (.5, 1., 2., 3.):
                        deriv = dl-b*dq
                        rows.append((k, n, c, tau, domain, b, samples,
                                     int(np.count_nonzero(deriv < -1e-7)), float(np.min(deriv))))
    if csv_path:
        with open(csv_path, 'w', newline='') as file:
            out = csv.writer(file)
            out.writerow(('k', 'n', 'kappa', 'tau', 'domain', 'b', 'states', 'negative', 'minimum'))
            out.writerows(rows)
    print('Seeded scan across all listed k, kappa, tau: number of negative derivatives per b')
    for k in (2, 3):
        for domain in ('cone', 'box+cone', 'history'):
            totals = {b: sum(x[7] for x in rows if (x[0], x[4], x[5]) == (k, domain, b))
                      for b in (.5, 1., 2., 3.)}
            print(k, domain, totals)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scan', action='store_true')
    parser.add_argument('--samples', type=int, default=1200, help='random states per parameter cell')
    parser.add_argument('--csv', help='write scan aggregates to PATH')
    args = parser.parse_args()
    verify()
    if args.scan:
        scan(args.csv, args.samples)
