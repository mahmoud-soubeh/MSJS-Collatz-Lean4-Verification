"""Entry bridge of huge numbers (observed). For each odd n: iterate until the path first is a power of 4 minus... i.e. 3m+1 = 4^k.
Reports share of entry bridge N_k for random odd numbers of b bits, steps per bit, and structured families."""
import random,sys,math
from collections import Counter
def entry(n):
    m=n;steps=0;peak=n.bit_length()
    while True:
        if m>1 and m&1:
            t=3*m+1
            if t&(t-1)==0 and (t.bit_length()-1)%2==0:
                return (t.bit_length()-1)//2,steps,peak
            m=t//(t&-t) ;steps+=1+ (t&-t).bit_length()-1
        elif m==1: return 0,steps,peak
        else:
            m//= (m&-m); steps+=(m&-m)>0 and 0
        if m.bit_length()>peak:peak=m.bit_length()
def run(bits,samples,seed=1):
    random.seed(seed);c=Counter();ratios=[]
    for _ in range(samples):
        n=random.getrandbits(bits)|(1<<(bits-1))|1
        k,s,p=entry(n);c[k]+=1;ratios.append((p-bits)/bits)
    tot=sum(c.values())
    top=", ".join("N_%d: %.1f%%"%(k,100*v/tot) for k,v in c.most_common(4))
    print("%6d bits, %5d samples: %s | max peak/bits-1 over samples = %.3f"%(bits,samples,top,max(ratios)),flush=True)
for b,s in ((20,20000),(64,20000),(128,10000),(512,3000),(2048,600),(8192,100)):
    run(b,s)
print("structured families (entry bridge k):")
for m in (100,1000,5000):
    for name,n in (("2^m-1",2**m-1),("2^m+1",2**m+1),("(4^m-1)/3*3-... 3*2^m-1",3*2**m-1)):
        if n%2==0:continue
        k,s,p=entry(n);print("  m=%d %s -> entry N_%d, peak bits %d (start %d)"%(m,name,k,p,n.bit_length()))
