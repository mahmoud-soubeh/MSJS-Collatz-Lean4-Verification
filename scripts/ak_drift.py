"""Mean of log2(factor) per odd step for n -> a*n+1 (odd), n/2 (even), on random 400-bit odd numbers, first 100 odd steps (observed)."""
import random, math
random.seed(7)
for a in (1,3,5,7):
    tot=0.0;cnt=0;vsum=0
    for _ in range(3000):
        n=random.getrandbits(400)|1|(1<<399)
        for _ in range(100):
            m=a*n+1; v=(m&-m).bit_length()-1
            n=m>>v
            vsum+=v;cnt+=1
    print("a=%d: mean v per odd step = %.3f ; mean log2 factor per odd step = log2(a) - mean v = %.3f (prediction log2 a - 2 = %.3f)"%(a,vsum/cnt,math.log2(a)-vsum/cnt,math.log2(a)-2))
