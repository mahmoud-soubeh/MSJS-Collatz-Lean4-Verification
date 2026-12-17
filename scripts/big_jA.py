"""j_A (odd-to-odd steps until first value < n) for random odd n of b bits: distribution and tail.
Usage: python3 big_jA.py [N] ; prints mean, max, survival P(j_A>j) and an exponential-tail estimate."""
import random,sys,math
N=int(sys.argv[1]) if len(sys.argv)>1 else 200000
random.seed(12345)
def jA(n):
    x=n;j=0
    while x>=n:
        x=3*x+1; x>>=(x&-x).bit_length()-1; j+=1
    return j
print("b | N | mean | max | P(>10) P(>20) P(>30) P(>40) P(>60) | gamma est (ln P(>20)/P(>40))/20")
for b in (32,64,128,256,512,1024,2048):
    c=[]
    for _ in range(N if b<=512 else N//4):
        n=random.getrandbits(b)|(1<<(b-1))|1
        c.append(jA(n))
    M=len(c);s=lambda j:sum(1 for v in c if v>j)/M
    p20,p40=s(20),s(40)
    g=(math.log(p20/p40)/20) if p40>0 else float('nan')
    print(b,M,round(sum(c)/M,3),max(c),*[f"{s(j):.2e}" for j in (10,20,30,40,60)],round(g,4))
