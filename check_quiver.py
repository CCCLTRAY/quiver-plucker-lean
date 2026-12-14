"""Exact two-sided rank checks for the repeated-summand A3 example.

Run with Python 3.10+ (standard library). All tested points are rational.
Reduction modulo a prime is used only to certify nonzero integer minors.
"""

from itertools import combinations, product
from random import Random

prime = 1000003
edges = list(combinations(range(4), 2))


def rank(rows):
    pivots = {}
    for row in rows:
        v = [x % prime for x in row]
        for j, x in enumerate(v):
            if not x:
                continue
            if j not in pivots:
                inv = pow(x, -1, prime)
                pivots[j] = [(a * inv) % prime for a in v]
                break
            for k in range(j, len(v)):
                v[k] = (v[k] - x * pivots[j][k]) % prime
    return len(pivots)


def orthogonal_basis(rows, n):
    """Integer generators for the rational nullspace of at most two rows."""
    a, b = rows
    for i, j in combinations(range(n), 2):
        det = a[i]*b[j] - a[j]*b[i]
        if det:
            for k in range(n):
                if k not in (i, j):
                    h = [0]*n
                    h[k] = det
                    h[i] = a[j]*b[k] - a[k]*b[j]
                    h[j] = a[k]*b[i] - a[i]*b[k]
                    yield h
            return
    a = a if any(a) else b
    if any(a):
        i = next(k for k in range(n) if a[k])
        for k in range(n):
            if i != k:
                h = [0]*n
                h[k], h[i] = a[i], -a[k]
                yield h
    else:
        for j in range(n):
            yield [int(i == j) for i in range(n)]


def check(r, s, c):
    # F: Q^5 -> Q^4, G: Q^4 -> Q^5. Their ranks are r,s and rank(GF)=c.
    J = list(range(c)) + list(range(r, r+s-c))
    def F(x):
        return x[:r] + [0]*(4-r)
    def G(y):
        return [y[j] for j in J] + [0]*(5-s)

    # Columns in order x_i w_kl h_j. The four coordinates of Fx wedge w
    # times h_j and four coordinates of contraction by hG times x_i vanish.
    cols = list(product(range(5), edges, range(5)))
    relations = []
    for triple, j in product(combinations(range(4), 3), range(5)):
        relations.append([(-1)**triple.index(i)
                          if t == j and i < r and tuple(sorted((i,k,l))) == triple
                          else 0 for i,(k,l),t in cols])
    for i, q in product(range(5), range(4)):
        relations.append([int(J[t] == k and l == q) - int(J[t] == l and k == q)
                          if i == u and t < s else 0 for u,(k,l),t in cols])
    upper111 = 150 - rank(relations)
    upper101 = 25 - int(c > 0)  # the relation hGFx

    rng = Random(73)
    points101, points111 = [], []
    for _ in range(500):
        x = [rng.randrange(-6, 7) for _ in range(5)]
        if rng.randrange(3) == 0:
            x[:r] = [0]*r  # include points lying over ker F
        y = F(x)
        if not any(y):
            y = [rng.randrange(-6, 7) for _ in range(4)]
        z = [rng.randrange(-6, 7) for _ in range(4)]
        if rng.randrange(3) == 0:
            for j in J:
                z[j] = 0
        w = [y[k]*z[l] - y[l]*z[k] for k,l in edges]
        if not any(w) or not any(x):
            continue
        gy, gz = G(y), G(z)
        basis = list(orthogonal_basis((gy, gz), 5))
        coeff = [rng.randrange(-6, 7) for _ in basis]
        h = [sum(a*b for a,b in zip(coeff, col)) for col in zip(*basis)]
        if not any(h):
            continue
        assert all(sum(u*v for u,v in zip(h, row)) == 0 for row in (gy,gz))
        assert not any(F(x)) or F(x) == y
        points101.append([a*b for a in x for b in h])
        points111.append([a*d*b for a in x for d in w for b in h])
    lower101, lower111 = rank(points101), rank(points111)
    print((r,s,c), '101:', (lower101, upper101), '111:', (lower111, upper111))
    assert lower101 == upper101 == 24 and lower111 == upper111 == 110


if __name__ == '__main__':
    for case in [(4,4,4), (3,3,2), (2,2,1)]:
        check(*case)
