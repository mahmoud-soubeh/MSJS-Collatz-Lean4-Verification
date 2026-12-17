# Closed walks of the units-digit graph (15 edges).  A walk fixes the parity of every term, hence
# r = number of odd digits (3n+1 steps) and d = number of even digits (halvings) on the cycle;
# for large n the cycle multiplies the number by about 3^r / 2^d (the exact map is (3^r n + C)/2^d).
import math, itertools
E = {0:[0,5],1:[4],2:[1,6],3:[0],4:[2,7],5:[6],6:[3,8],7:[2],8:[4,9],9:[8]}
L = math.log2(3)
def cycles():
    out=set()
    def dfs(start,cur,path):
        for nx in E[cur]:
            if nx==start: 
                c=tuple(path); i=c.index(min(c)); out.add(c[i:]+c[:i])
            elif nx>start and nx not in path: dfs(start,nx,path+[nx])
    for s in range(10): dfs(s,s,[s])
    return sorted(out,key=lambda c:(len(c),c))
print("simple cycles of the 15-edge digit graph:")
for c in cycles():
    r=sum(1 for x in c if x%2); d=len(c)-r
    f=3**r/2**d
    print(" ","->".join(map(str,c+(c[0],))), f" r={r} d={d}  3^r/2^d={f:.4f}  log2={r*L-d:+.3f}", "RISE" if f>1 else "fall")
# actual maps and checks quoted in the text
def S1(n): return n//2 if n%2==0 else 3*n+1
def path(n, steps):
    p=[n]
    for _ in range(steps): p.append(S1(p[-1]))
    return p
print(path(46,4), path(96,4), path(136,5), path(36,8), path(14,4), path(22,4), path(42,3))
print("78 ->", path(78,40)[:36])
for m in range(0,5):
    e=20*2**m-2; p=path(e,2*(m+1)); print("m=",m,"start",e,"digits",[x%10 for x in p],"->",p[-1])
ok=all(path(46+40*k,4)[-1]==106+90*k and [x%10 for x in path(46+40*k,4)]==[6,3,0,5,6] for k in range(0,20000))
print("46+40k follows 6,3,0,5,6 and ends at 106+90k for k<20000:", ok)
