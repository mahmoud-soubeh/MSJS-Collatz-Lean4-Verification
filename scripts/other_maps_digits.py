"""Units-digit graph and mod-20 exactness for 3n+1, 3n-1, 5n+1 (observed on trajectories n<2*10^4, capped length)."""
def run(name,a,b,N=20000,cap=3000):
    E=set()
    for n0 in range(1,N):
        n=n0
        for _ in range(cap):
            m=a*n+b if n%2 else n//2
            E.add((n%10,m%10))
            n=m
            if n<=1 and name=="3n+1":break
            if n>10**60:break
    # exactness of next units digit from n mod 20
    ex=all(len({(a*n+b if n%2 else n//2)%10 for n in range(r,4000,20)})==1 for r in range(20))
    print(name,"edges:",len(E),"mod-20 determines next digit:",ex)
    return E
e1=run("3n+1",3,1);e2=run("3n-1",3,-1);e3=run("5n+1",5,1)
print(sorted(e1)); print("3n-1 ⊄ 3n+1 edges:",sorted(e2-e1)[:5]," | 5n+1 extra:",len(e3-e1))
# cycles of 3n-1 on positives
for s in (1,5,17):
    n=s;p=[n]
    while True:
        n=3*n-1 if n%2 else n//2;p.append(n)
        if n==s:break
    print("3n-1 cycle from",s,p)
