"""Is the entry bridge of an odd n determined by n mod 2^m?  (observed, odd n < N)
For each m: classes (odd residues mod 2^m) that are 'pure' = all n<N in the class have the same entry bridge N_k."""
import sys
from collections import defaultdict, Counter
N=int(sys.argv[1]) if len(sys.argv)>1 else 2_000_000
memo={}
def entry(n):
    path=[];m=n
    while True:
        if m in memo:k=memo[m];break
        t=3*m+1
        if m>1 and t&(t-1)==0 and (t.bit_length()-1)%2==0:
            k=(t.bit_length()-1)//2;memo[m]=k;break
        path.append(m);m=t//(t&-t)
    for p in path:memo[p]=k
    return k
E={n:entry(n) for n in range(3,N,2)}
print("entry bridge index k (N_k=(4^k-1)/3): counts",dict(sorted(Counter(E.values()).items())))
print("first members of each tree (smallest odd n with entry N_k):")
first={}
for n in sorted(E):
    first.setdefault(E[n],[])
    if len(first[E[n]])<6:first[E[n]].append(n)
for k in sorted(first):print("  k=%d N_k=%d : %s"%(k,(4**k-1)//3,first[k]))
print("\n m | odd classes mod 2^m | pure classes | share of numbers in pure classes")
for m in (2,3,4,5,6,8,10,12,14,16):
    M=1<<m;cls=defaultdict(set);cnt=Counter()
    for n,k in E.items():
        cls[n%M].add(k);cnt[n%M]+=1
    pure=[r for r in cls if len(cls[r])==1]
    sh=sum(cnt[r] for r in pure)/sum(cnt.values())
    print("%2d | %7d | %7d | %.4f"%(m,len(cls),len(pure),sh))
# classes mod 2^m that are pure with k=2 (bridge 5): do they cover most of tree(5)?
M=1<<12;cls=defaultdict(set)
for n,k in E.items(): cls[n%M].add(k)
pure5=[r for r in cls if cls[r]=={2}]
c5=sum(1 for n,k in E.items() if k==2 and n%M in pure5)
print("\nmod 2^12: pure classes all entering via bridge 5 contain %.1f%% of the numbers entering via 5"%(100*c5/sum(1 for k in E.values() if k==2)))
