# Build all EvenExcess2 modules one at a time, in import order, up to Main (low-memory alternative to `lake build`).
# Run from the project root: python scripts/rebuild_all.py
import re, os, subprocess, sys, time
root = 'EvenExcess2'
mods = {}
for d, _, fs in os.walk(root):
    for f in fs:
        if f.endswith('.lean') and not f.startswith('_'):
            p = os.path.join(d, f).replace('\\', '/')
            m = p[:-5].replace('/', '.')
            imps = re.findall(r'^import (EvenExcess2[\w.]*)', open(p, encoding='utf-8').read(), re.M)
            mods[m] = (p, imps)
need, order = set(), []
def visit(m):
    if m in need: return
    need.add(m)
    for i in mods[m][1]: visit(i)
    order.append(m)
visit('EvenExcess2.Main')
print('modules:', len(order), flush=True)
t0 = time.time()
for m in order:
    t = time.time()
    r = subprocess.run(['lake', 'build', m], capture_output=True, text=True, encoding='utf-8', errors='replace')
    errs = [l for l in r.stdout.splitlines() + r.stderr.splitlines() if ': error' in l]
    print(f'{m}: {time.time()-t:.0f}s', 'ERRORS' if errs else 'ok', flush=True)
    for l in errs[:5]: print('   ', l)
    if errs: sys.exit(1)
    if m == 'EvenExcess2.Main':
        print([l for l in r.stdout.splitlines() if 'axioms' in l])
print(f'total {time.time()-t0:.0f}s')
