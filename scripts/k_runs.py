import math
# K-language: odd n=2K+1. K odd -> K'=(3K+1)/2 (rise, v=1). run of consecutive odd K starting at K has length v2(K+1).
def v2(x):
    c=0
    while x%2==0:x//=2;c+=1
    return c
bad=0;mx=0;cnt=0;worst=0
for n in range(3,400001,2):
    m=n
    while m!=1:
        K=(m-1)//2
        r=0;k=K;mm=m
        while k%2==1:   # consecutive odd K
            mm=(3*mm+1)//2;k=(mm-1)//2;r+=1
        assert r==v2(K+1),(m,r)
        worst=max(worst,r-math.log2(K+1))
        mx=max(mx,r)
        m=mm
        if m==1:break
        # one step with K even: divide out
        m=3*m+1
        while m%2==0:m//=2
        cnt+=1
print("run length == v2(K+1) on all visited states; max run",mx,"; max(r-log2(K+1))=",round(worst,6),"(<=0 means bound r<=log2(K+1) holds)")
