# p = 13 2-adic certificate data: companion matrix of Phi13 over F2, L = C + C^12, min poly mu of L,
# and an entry (a,b) with (L^i + L^{2i})_{ab} = 0 (i<6) and (L + I)_{ab} = 1.
import os
HERE = os.path.dirname(os.path.abspath(__file__))
import numpy as np, itertools, json
n=12
C=np.zeros((n,n),dtype=int)
for i in range(n-1): C[i+1,i]=1      # C e_i = e_{i+1}
C[:,n-1]=1                           # C e_11 = sum e_i  (X^12 = 1+X+..+X^11)
def mm(A,B): return (A@B)%2
I=np.eye(n,dtype=int)
P=[I]
for k in range(12): P.append(mm(P[-1],C))
S=sum(P)%2; assert not S.any(), 'Phi13(C) != 0'
L=(P[1]+P[12])%2
Lp=[I]
for k in range(12): Lp.append(mm(Lp[-1],L))
# minimal polynomial of L over F2: smallest d with I,L,..,L^d dependent
def vec(M): return tuple(M.flatten())
import sympy
for d in range(1,13):
    # solve L^d = sum_{i<d} c_i L^i over F2 by brute force
    found=None
    for cs in itertools.product([0,1],repeat=d):
        M=sum(c*Lp[i] for i,c in enumerate(cs))%2 if d>0 else 0
        if (M==Lp[d]).all(): found=cs; break
    if found: mu=list(found)+[1]; break
print('deg mu',len(mu)-1,'mu coeffs low->high',mu)
# check no y in span L^0..L^5 with y^2+y+L+1=0
bad=[]
for cs in itertools.product([0,1],repeat=6):
    y=sum(c*Lp[i] for i,c in enumerate(cs))%2
    if not ((mm(y,y)+y+L+I)%2).any(): bad.append(cs)
print('solutions',bad)
ents=[(a,b) for a in range(n) for b in range(n) if all((Lp[i][a,b]+Lp[2*i][a,b])%2==0 for i in range(6)) and (L[a,b]+I[a,b])%2==1]
print('good entries',ents[:10], len(ents))
json.dump({'C':C.tolist(),'P':[x.tolist() for x in P],'L':L.tolist(),'Lp':[x.tolist() for x in Lp],'mu':mu,'ent':ents[:1]},open(os.path.join(HERE, 'p13_data.json'),'w'))
