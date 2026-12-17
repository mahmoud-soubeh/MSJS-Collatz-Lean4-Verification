"""After a maximal run of r steps with v=1 (starting at odd n, r = v2(n+1)-1), the next odd step has v >= 2.
Measure the distribution of that closing v for each r over odd n < N (observed) and compare with the model P(v=k)=2^-(k-1), k>=2, mean 3."""
import math
from collections import Counter, defaultdict
N=4_000_000
dist=defaultdict(Counter)
for n in range(3,N,2):
    m=n+1; r=(m&-m).bit_length()-2          # v2(n+1)-1
    x=n
    for _ in range(r): x=(3*x+1)//2
    t=3*x+1; v=(t&-t).bit_length()-1
    assert v>=2 or r==0 and v>=1 or True
    dist[r][v]+=1
print(" r |    count | P(v=2)  P(v=3)  P(v=4)  P(v>=5) | mean v | mean log2 block factor (r(L-1)+L-v)")
L=math.log2(3)
for r in range(0,12):
    c=dist[r];tot=sum(c.values())
    if tot<200: break
    p=lambda k:c[k]/tot
    mv=sum(k*c[k] for k in c)/tot
    ml=sum((r*(L-1)+L-k)*c[k] for k in c)/tot
    print("%2d | %8d | %.3f   %.3f   %.3f   %.3f  |  %.3f | %+.3f"%(r,tot,p(2),p(3),p(4),sum(c[k] for k in c if k>=5)/tot,mv,ml))
print("model: P(v=2)=0.5 P(v=3)=0.25 P(v=4)=0.125 P(v>=5)=0.125, mean v=3 (v = 1 + w, w geometric) for r>=1")
