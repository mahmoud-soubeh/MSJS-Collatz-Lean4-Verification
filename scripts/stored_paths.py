"""Stored-trajectory experiment (observed, not a proof).
S = all values on the trajectories of the 100 odd n<2*10^6 with most steps. For n: steps until the path first lies in S
(lookup saves the remaining steps to 1). Also random 128-bit numbers."""
import random
N=2_000_000
steps=bytearray(0) 
import array
st=array.array('i',[0])*(N+1)   # steps to 1 for n<=N
def step(m): return 3*m+1 if m&1 else m>>1
for n in range(2,N+1):
    m=n;c=0
    while m>=n or m>N:
        m=step(m);c+=1
    st[n]=c+st[m]
top=sorted(range(3,N+1,2),key=lambda n:-st[n])[:100]
S=set()
for n in top:
    m=n
    while m!=1:
        S.add(m);m=step(m)
S.add(1)
print("top-100 longest (odd n<2e6): max steps",st[top[0]],"at",top[0],"; distinct values stored:",len(S))
# odd n in (2e6, 4e6)
import statistics
fr=[];hit=0;tot=0
for n in range(N+1,2*N,2):
    m=n;c=0
    while m not in S:
        m=step(m);c+=1
    # steps to 1 afterwards unknown directly; use st if m<=N else walk
    r=0;x=m
    while x>N:
        x=step(x);r+=1
    total=c+r+st[x]
    fr.append(c/total);tot+=1
print("n in (2e6,4e6) odd: mean fraction of steps done before the first stored value:",round(statistics.mean(fr),4))
random.seed(1)
fr=[];first=[]
for _ in range(5000):
    n=random.getrandbits(128)|1
    m=n;c=0
    while m not in S:
        m=step(m);c+=1
    x=m;r=0
    while x!=1:
        x=step(x);r+=1
    fr.append(c/(c+r));first.append(r)
print("random 128-bit: mean fraction of steps before first stored value:",round(statistics.mean(fr),4),"; mean steps saved by lookup:",round(statistics.mean(first),1))
