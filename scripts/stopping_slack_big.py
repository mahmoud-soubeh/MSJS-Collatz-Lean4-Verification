# Same comparison on structured and random large odd n (different from n<2e5).
import random
def times(n):
    m,V,C,j=n,0,0,0; jT=jA=None
    while jA is None or jT is None:
        t=3*m+1; v=(t&-t).bit_length()-1
        C=3*C+(1<<V); m=t>>v; V+=v; j+=1
        if jT is None and (1<<V)>3**j: jT=j
        if jA is None and m<n: jA=j
    return jT,jA
bad=0; cnt=0
fam=[2**k-1 for k in range(2,300)]+[(4**k-1)//3 for k in range(2,200)]
fam+=[2**k+1 for k in range(2,300)]+[3*2**k-1 for k in range(2,300)]
random.seed(7)
fam+=[random.getrandbits(b)|1 for b in (40,80,160,320,640) for _ in range(4000)]
for n in fam:
    if n<3 or n%2==0: continue
    jT,jA=times(n); cnt+=1
    if jT!=jA: bad+=1; print("DIFF",n if n<10**30 else str(n)[:20]+"...",jT,jA)
print("tested",cnt,"numbers; differences:",bad)
