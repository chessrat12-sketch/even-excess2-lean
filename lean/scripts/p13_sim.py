# simulate the Lean list model for p = 13 (K = F2) and p7_m21 certificate search
import itertools, sympy
def addL(a,b):
    n=max(len(a),len(b)); a=a+[0]*(n-len(a)); b=b+[0]*(n-len(b)); return [(x+y)%2 for x,y in zip(a,b)]
def addL_lean(a,b):
    if not a: return b
    if not b: return a
    return [(a[0]+b[0])%2]+addL_lean(a[1:],b[1:])
def scal(c,l): return [(c*x)%2 for x in l]
def mulL(p,q):
    if not p: return []
    return addL_lean(scal(p[0],q),[0]+mulL(p[1:],q))
def foldN(n,l):
    if n==0: return l
    return addL_lean(l[:13], foldN(n-1,l[13:]))
lam=[0,1]+[0]*10+[1]
ones13=[1]*13
def fin13(E):
    c=E[12] if len(E)>12 else 0
    return addL_lean(E, scal(c, ones13))   # -c = c in F2
pw=[[1]]
for k in range(12): pw.append(foldN(2,mulL(pw[-1],lam)))
Em=fin13(foldN(2,addL_lean(pw[6],addL_lean(pw[5],addL_lean(pw[4],addL_lean(pw[1],pw[0]))))))
print('Em',Em, all(x==0 for x in Em))
tail=addL_lean(lam,[1])
ok=True
for r in itertools.product([0,1],repeat=6):
    Y=[]
    for i in range(5,-1,-1): Y=addL_lean(scal(r[i],pw[i]),Y)
    E=fin13(foldN(2,addL_lean(mulL(Y,Y),addL_lean(Y,tail))))
    g=lambda n: E[n] if n<len(E) else 0
    good = len(E)<=13 and g(12)==0 and any(g(n)!=0 for n in range(12))
    if not good: ok=False; print('FAIL',r,E)
print('K2 ok',ok)
def tst(l,p,z,r,j):
    v=pow(z,j,l)+pow(z,p-j,l); a=(r+4*(2*l-v))%l; return pow(a,l//2,l)==l-1
for l in sympy.primerange(3,2000):
    if l%7!=1: continue
    g=sympy.primitive_root(l); z=pow(g,(l-1)//7,l)
    js=[j for j in (1,2,3) if tst(l,7,z,21,j)]
    if js: print('p7 m21 cert', l, z, js); break
