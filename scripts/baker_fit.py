"""Empirical growth of B_j (no-delay bound) against j: fit B_j <= C*j^kappa on 1<=j<=J (observed; not a Baker-constant proof)."""
import math,sys
J=int(sys.argv[1]) if len(sys.argv)>1 else 79334
p3=1;S=0.0;rows=[]
for j in range(1,J+1):
    p3*=3;q=p3//3;bl=q.bit_length()
    mant=(q>>(bl-54))/2.0**53 if bl>54 else q/2.0**(bl-1)
    S+=1.0/mant
    V=p3.bit_length();gap=(1<<V)-p3
    g=((gap<<64)//p3)/2.0**64
    rows.append((j,S*(1+1e-6)/(3*g)))
best=[]
mx=0
for j,B in rows:
    if B>mx: mx=B;best.append((j,B))
for kappa in (1.5,2,2.1,2.5,3,5.2):
    print("kappa=%.1f  max B_j/j^kappa = %.3g"%(kappa,max(B/j**kappa for j,B in rows if j>1)))
# local slopes at records
for a,b in zip(best,best[1:]):
    if a[0]>40: print("records %d -> %d : slope log B/log j = %.2f"%(a[0],b[0],math.log(b[1]/a[1])/math.log(b[0]/a[0])))
