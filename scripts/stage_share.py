"""Entry bridge of every n<N: the first power of 2 on the path is 4^k=3N_k+1 (or n itself a power of 2 -> 'backbone').
Stage count 2k+2 for the last bridge N_k (Section 5.4). Reports shares by k. Observed, not a proof."""
import sys
from collections import Counter
N=int(sys.argv[1]) if len(sys.argv)>1 else 1_000_000
memo={}   # odd n -> k (index of entry bridge), via first power of 2
def ispow2(x): return x&(x-1)==0
def entry(n):
    path=[];m=n
    while True:
        if m in memo: k=memo[m];break
        if m>1 and ispow2(3*m+1) and (3*m+1).bit_length()%2==1:  # 3m+1=4^k
            k=((3*m+1).bit_length()-1)//2;memo[m]=k;break
        if m==1: k=0;break
        path.append(m)
        m=3*m+1
        while m%2==0:m//=2
    for p in path:memo[p]=k
    return k
c=Counter()
for n in range(3,N,2):
    c[entry(n)]+=1
tot=sum(c.values())
print("odd n < %d, total %d"%(N,tot))
for k in sorted(c):
    Nk=(4**k-1)//3
    print("k=%d bridge N_k=%d stages=%d share=%.3f%% (%d)"%(k,Nk,2*k+2,100*c[k]/tot,c[k]))
