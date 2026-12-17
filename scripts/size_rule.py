import math
best=(0,0);worst_gain=(0,0)
for n in range(3,2_000_001,2):
    m=n;mx=n
    while m>=n or m==n:
        m=3*m+1
        while m%2==0:m//=2
        if m>mx:mx=m
        if m<n:break
    r=math.log2(mx)/math.log2(n)
    if r>best[0]:best=(r,n)
    g=math.log2(mx/n)
    if g/math.log2(n)>worst_gain[0]:worst_gain=(g/math.log2(n),n)
print("max log2(peak)/log2(n) before first descent:",best)
print("max log2(peak/n)/log2 n:",worst_gain)
