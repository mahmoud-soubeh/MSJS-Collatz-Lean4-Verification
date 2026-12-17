"""Random model for j_T: v_i i.i.d. with P(v)=2^-v (v>=1). j_T(n) > j  iff  V_i <= floor(i*L) for all i<=j  (V_i=v_1+...+v_i, L=log2 3).
Exact DP for P(j_T>j). Prediction of the maximum of j_T over 2^(b-1)..2^b: largest j with 2^(b-1)*P(j_T>j) >= 1 (first-moment / Cramer-type heuristic)."""
import math,sys
L=math.log2(3)
JMAX=int(sys.argv[1]) if len(sys.argv)>1 else 700
from fractions import Fraction
# use floats in log-scale safe form: probabilities down to 1e-300 ok for j<=~700 (P~e^{-0.055 j}=1e-17)
VM=int(JMAX*L)+2
f=[0.0]*(VM+1); f[0]=1.0   # state before any step: V=0
P=[1.0]
for i in range(1,JMAX+1):
    cap=int(math.floor(i*L))
    g=[0.0]*(VM+1)
    for V in range(VM+1):
        if f[V]==0.0: continue
        w=f[V]
        for v in range(1,min(VM-V,60)+1):
            if V+v>cap: break
            g[V+v]+=w*2.0**(-v)
    f=g; P.append(sum(f))
import json
json.dump(P,open('jT_survival.json','w'))
obs={12:50,16:85,20:115,24:181,26:237,28:249,30:225,32:282,34:345}
print("b | observed max j_A | model prediction (2^(b-1) P(j_T>j)>=1)")
def pred(b):
    j=0
    while j+1<len(P) and 2.0**(b-1)*P[j+1]>=1: j+=1
    return j
for b,o in obs.items(): print(b,o,pred(b))
print("\nprediction for large b (model):")
for b in (40,50,64,100,128,256,512,1024):
    print(b,pred(b), round(pred(b)/b,2))
print("\nP(j_T>j) at j=20,40,60,100,200,400:",[f"{P[j]:.2e}" for j in (20,40,60,100,200,400)])
