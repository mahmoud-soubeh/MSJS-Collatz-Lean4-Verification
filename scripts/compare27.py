"""Path of n (default 27) under the maps  n -> a*n+1 (odd), n/2 (even), a = 1,3,5,7, and V versus j*log2(a) after J odd steps."""
import math, sys
n0=int(sys.argv[1]) if len(sys.argv)>1 else 27
for a in (1,3,5,7):
    n=n0;p=[n]
    for _ in range(30):
        n=a*n+1 if n&1 else n//2;p.append(n)
        if a==1 and n==1:break
    print("a=%d:"%a," ".join(map(str,p)))
J=30
for a in (3,5,7):
    n=n0;V=0;j=0
    while j<J:
        if n&1:
            m=a*n+1;v=(m&-m).bit_length()-1;n=m>>v;V+=v;j+=1
        else:n//=2
    print("a=%d: after %d odd steps V=%d, J*log2(a)=%.1f, log2(value)=%.1f"%(a,J,V,J*math.log2(a),math.log2(n)))
# the cycle of n0 for a=5, if any
n=n0;seen=[n]
for _ in range(100):
    n=5*n+1 if n&1 else n//2
    if n==n0:print("a=5: cycle through",n0,"of length",len(seen),"odd steps",sum(x&1 for x in seen),"halvings",len(seen)-sum(x&1 for x in seen)+sum(x&1 for x in seen)*0);break
    seen.append(n)
