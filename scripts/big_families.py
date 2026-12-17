"""j_A for structured large n: 2^m-1, 2^m+1, 3*2^m-1, (10^k-1)/3 (odd), 2^m-3, 5*2^m-1."""
def jA(n):
    x=n;j=0
    while x>=n:
        x=3*x+1; x>>=(x&-x).bit_length()-1; j+=1
    return j
fams={"2^m-1":lambda m:2**m-1,"2^m+1":lambda m:2**m+1,"2^m-3":lambda m:2**m-3,"3*2^m-1":lambda m:3*2**m-1,"5*2^m-1":lambda m:5*2**m-1,"(10^m-1)/3":lambda m:(10**m-1)//3}
for name,f in fams.items():
    best=(0,0)
    rows=[]
    for m in list(range(8,200))+[300,500,1000,2000,4000]:
        n=f(m); 
        if n%2==0: continue
        j=jA(n); b=n.bit_length()
        rows.append((b,j))
        if j/b>best[0]/max(best[1],1) if False else False: pass
    mx=max(rows,key=lambda r:r[1]/r[0])
    print(f"{name:12s} max j_A/b = {mx[1]/mx[0]:.2f} at b={mx[0]} (j_A={mx[1]});  b=1000-ish: {[r for r in rows if r[0]>900][:1]}")
