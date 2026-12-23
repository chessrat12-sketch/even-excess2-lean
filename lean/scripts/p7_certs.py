# For each m = 5 mod 8, 29 <= m < 290: prime l = 1 mod 7, z (z^7=1, z!=1), j in 1..3 with Lean tst true.
import os
HERE = os.path.dirname(os.path.abspath(__file__))
import sympy, json
def tst(l, p, z, r, j):
    v = pow(z, j, l) + pow(z, p - j, l)
    a = (r + 4 * (2 * l - v)) % l
    return pow(a, l // 2, l) == l - 1
out = {}
for m in range(29, 290):
    if m % 8 != 5: continue
    found = None
    for l in sympy.primerange(3, 10**6):
        if l % 7 != 1: continue
        g = sympy.primitive_root(l); z = pow(g, (l - 1) // 7, l)
        for j in (1, 2, 3):
            if tst(l, 7, z, m, j): found = (l, z, j); break
        if found: break
    out[m] = found
    print(m, found)
json.dump(out, open(os.path.join(HERE, 'p7_certs.json'), 'w'))
