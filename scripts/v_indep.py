"""Independence of the halving counts v_i along orbits of random odd n (b bits): marginal law, lag correlations, and drift, for steps i beyond the 'free block' (i > b/1.585)."""
import random,math,collections
random.seed(7)
def run(b,N,skip):
    cnt=collections.Counter();pairs=collections.Counter();tot=0;s=0.0;s2=0.0;lagprod={1:0,2:0,3:0};nl={1:0,2:0,3:0};ssum=0;sn=0
    for _ in range(N):
        n=random.getrandbits(b)|(1<<(b-1))|1
        x=n;vs=[]
        while x!=1 and len(vs)<skip+120:
            x=3*x+1;v=(x&-x).bit_length()-1;x>>=v;vs.append(v)
        vs=vs[skip:]
        for i,v in enumerate(vs):
            cnt[min(v,6)]+=1;tot+=1;s+=v;s2+=v*v
            for l in (1,2,3):
                if i+l<len(vs): lagprod[l]+=v*vs[i+l];nl[l]+=1
    m=s/tot;var=s2/tot-m*m
    corr={l:(lagprod[l]/nl[l]-m*m)/var for l in (1,2,3)}
    print(f"b={b} steps counted={tot} mean v={m:.4f} (model 2) var={var:.3f} (model 2)")
    print("  P(v=k) k=1..5,>=6:",[round(cnt[k]/tot,4) for k in range(1,7)],"model:",[0.5,0.25,0.125,0.0625,0.03125,0.0625])
    print("  lag correlations 1,2,3:",{l:round(c,4) for l,c in corr.items()})
run(64,20000,60)      # steps 60..180 of 64-bit orbits: beyond the free block (~40)
run(256,10000,170)    # beyond ~160
run(1024,3000,650)
