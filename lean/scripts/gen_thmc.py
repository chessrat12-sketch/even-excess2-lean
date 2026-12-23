# Generate EvenExcess2/ThmCData/*.lean and EvenExcess2/ThmC.lean from scripts/thmC_cert_l.json.
# Usage: python gen_thmc.py [chunk] [tests_per_file] [only_p ...]
import os
HERE = os.path.dirname(os.path.abspath(__file__))
import json, sys, os, sympy

ROOT = os.path.dirname(HERE)
CHUNK = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
PER_FILE = int(sys.argv[2]) if len(sys.argv) > 2 else 45000
ONLY = [int(a) for a in sys.argv[3:]]

data = json.load(open(os.path.join(HERE, 'thmC_cert_l.json')))

def tst(l, p, z, r, j):
    v = pow(z, j, l) + pow(z, p - j, l)
    a = (r + 4 * (2 * l - v)) % l
    return pow(a, l // 2, l) == l - 1

def tests_desc(l, p, z):
    J = (p - 1) // 2; n = 0
    for r in range(l):
        for j in range(J, 0, -1):
            n += 1
            if tst(l, p, z, r, j): break
        else:
            raise SystemExit(f'certificate fails p={p} r={r}')
    return n

primes = [p for p in sympy.primerange(11, 458) if p != 13]
certs = []
for p in primes:
    l, z = data[str(p)]
    assert sympy.isprime(l) and l > 2 and pow(z, p, l) == 1 and z % l != 1
    certs.append((p, l, z, tests_desc(l, p, z)))

def prime_block(p, l, z):
    out = []
    names = []
    lo = 0; k = 0
    while lo < l:
        n = min(CHUNK, l - lo)
        nm = f'chk_{p}_{k}'
        out.append(f'theorem {nm} : chk {l} {p} {z} {lo} {n} = true := by decide +kernel\n')
        names.append(nm); lo += n; k += 1
    term = names[0]
    for nm in names[1:]:
        term = f'(chk_join {term} {nm})'
    out.append(f'''
theorem kill_{p} (m : ℤ) : ¬ SqModCyclo {p} m :=
  not_sqModCyclo_of_chk (ℓ := {l}) (z := {z}) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    {term} m

''')
    return ''.join(out)

HEADER = '''import EvenExcess2.ThmCKernel

/-! 정리 C 증명서 자료 (scripts/gen_thmc.py 가 생성, 손으로 고치지 말 것).
각 `chk_p_k` 는 커널 계산 (`decide +kernel`) 으로만 확인한다. -/

set_option maxHeartbeats 0

namespace EvenExcess2.ThmCData

'''

if ONLY:
    sel = [c for c in certs if c[0] in ONLY]
    body = ''.join(prime_block(p, l, z) for p, l, z, _ in sel)
    nm = 'Test_' + '_'.join(map(str, ONLY))
    open(f'{ROOT}/EvenExcess2/ThmCData/{nm}.lean', 'w', encoding='utf-8').write(
        HEADER + body + '\nend EvenExcess2.ThmCData\n')
    print('wrote', nm, [(p, l, t) for p, l, z, t in sel])
    raise SystemExit

# group into files by cumulative test count
files = []; cur = []; cnt = 0
for c in certs:
    if cur and cnt + c[3] > PER_FILE:
        files.append(cur); cur = []; cnt = 0
    cur.append(c); cnt += c[3]
if cur: files.append(cur)

for f in os.listdir(f'{ROOT}/EvenExcess2/ThmCData'):
    if f.startswith('D') and f.endswith('.lean'):
        os.remove(f'{ROOT}/EvenExcess2/ThmCData/{f}')
mods = []
for i, grp in enumerate(files):
    nm = f'D{i+1:02d}'
    mods.append(nm)
    body = ''.join(prime_block(p, l, z) for p, l, z, _ in grp)
    open(f'{ROOT}/EvenExcess2/ThmCData/{nm}.lean', 'w', encoding='utf-8').write(
        HEADER + body + '\nend EvenExcess2.ThmCData\n')
    print(nm, 'primes', [c[0] for c in grp], 'tests', sum(c[3] for c in grp))

# p = 7 small-m data
p7 = json.load(open(f'{ROOT}/scripts/p7_certs.json'))
p7_ls = sorted({tuple(v[:2]) for v in p7.values()})
assert p7_ls == [(29, 16), (43, 41)], p7_ls
for m in range(29, 290):
    if m % 8 == 5:
        assert any(tst(l, 7, z, m, j) for l, z in p7_ls for j in (1, 2, 3)), m

imports = ''.join(f'import EvenExcess2.ThmCData.{nm}\n' for nm in mods)
kills = ',\n    '.join(', '.join(f'ThmCData.kill_{c[0]} m' for c in certs[i:i+6]) for i in range(0, len(certs), 6))
thmc = f'''{imports}
/-!
# 정리 C (유한 판정)

* `thmC` : 11 ≤ p ≤ 457, p ≠ 13 인 소수 p 와 모든 정수 m 에 대해 `m − 4λ_p` 는 `ℤ[ζ_p]` 에서
  제곱이 아니다. 각 p 마다 소수 ℓ ≡ 1 (mod p) 와 원시 p 제곱근 z (mod ℓ) 로 법 ℓ 의 모든
  잉여를 Euler 판정으로 죽인다 (ThmCData, 커널 계산).
* `p7_small` : p = 7, 29 ≤ m < 290, m ≡ 5 (mod 8) 이면 죽는다 (ℓ = 29, 43).
-/

namespace EvenExcess2

theorem p7_chk : ∀ n < 290, n % 8 = 5 → 29 ≤ n →
    (anyJ 29 7 16 n 3 || anyJ 43 7 41 n 3) = true := by
  decide +kernel

theorem p7_small (m : ℤ) (hm : 29 ≤ m) (hm' : m < 290) (h8 : m % 8 = 5) :
    ¬ SqModCyclo 7 m := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg (by omega)⟩
  have h := p7_chk n (by omega) (by omega) (by omega)
  simp only [Bool.or_eq_true] at h
  rcases h with h1 | h1
  · exact not_sqModCyclo_of_anyJ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h1 (Int.cast_natCast n)
  · exact not_sqModCyclo_of_anyJ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h1 (Int.cast_natCast n)

set_option linter.unusedTactic false in
theorem thmC (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) (h457 : p ≤ 457) (h13 : p ≠ 13) (m : ℤ) :
    ¬ SqModCyclo p m := by
  interval_cases p
  all_goals first
    | (norm_num at hp; done)
    | exact absurd rfl h13
    | skip
  exacts [{kills}]

end EvenExcess2
'''
open(f'{ROOT}/EvenExcess2/ThmC.lean', 'w', encoding='utf-8').write(thmc)
print('files', len(mods), 'primes', len(certs), 'tests', sum(c[3] for c in certs))
