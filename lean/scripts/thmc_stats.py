# Verify (l, z) certificates with the exact Lean `tst` semantics; count kernel tests.
import os
HERE = os.path.dirname(os.path.abspath(__file__))
import json, sympy, sys
data = json.load(open(os.path.join(HERE, 'thmC_cert_l.json')))
def tst(l, p, z, r, j):
    v = pow(z, j) % l + pow(z, p - j) % l
    a = (r + 4 * (2 * l - v)) % l
    return pow(a, l // 2) % l == l - 1  # same as Lean (no modular pow, but same value)
def tst_fast(l, p, z, r, j):
    v = pow(z, j, l) + pow(z, p - j, l)
    a = (r + 4 * (2 * l - v)) % l
    return pow(a, l // 2, l) == l - 1
tot_asc = tot_desc = 0; totl = 0; rows = []
for ps in sorted(data, key=int):
    p = int(ps)
    if p > 457 or p == 13: continue
    l, z = data[ps]
    assert sympy.isprime(l) and l % p == 1 and pow(z, p, l) == 1 and z % l != 1
    J = (p - 1) // 2
    asc = desc = 0
    for r in range(l):
        ok = False
        for j in range(1, J + 1):
            asc += 1
            if tst_fast(l, p, z, r, j): ok = True; break
        assert ok, (p, r)
        for j in range(J, 0, -1):
            desc += 1
            if tst_fast(l, p, z, r, j): break
    rows.append((p, l, z, asc, desc)); tot_asc += asc; tot_desc += desc; totl += l
for row in rows: print(*row)
print('primes', len(rows), 'sum l', totl, 'tests asc', tot_asc, 'desc', tot_desc)
