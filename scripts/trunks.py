"""Analyse the long high trajectories ('trunks') found among odd n with b=35, j_A>270 (big35.txt)."""
import math,itertools,collections
L=math.log2(3)
rows=[tuple(map(int,l.split())) for l in open('big35.txt')]
def orbit(n,J):
    x=n;vals=[x];vs=[]
    for _ in range(J):
        y=3*x+1;v=(y&-y).bit_length()-1;x=y>>v;vals.append(x);vs.append(v)
        if x==1:break
    return vals,vs
orb={n:orbit(n,420) for n,j in rows}
# group by shared tails
groups=[]
for n,j in rows:
    for g in groups:
        if {v for v in orb[n][0] if v>=2**24}&{v for v in orb[g[0]][0] if v>=2**24}: g.append(n);break
    else: groups.append([n])
for g in groups:
    print("group",[(n,dict(rows)[n]) for n in g])
    # trunk start: first value common to all members
    common={v for v in orb[g[0]][0] if v>=2**24}
    for n in g[1:]: common&={v for v in orb[n][0] if v>=2**24}
    if not common: print("  no common value to all"); continue
    base=g[0];vals,vs=orb[base]
    idx=min(vals.index(c) for c in common); m=vals[idx]; print('  index of trunk start along first member:',idx)
    tv,ts=orbit(m,420)
    print("  trunk start m=%d (%d bits), odd steps from m to 1: %d"%(m,m.bit_length(),len(ts)))
    V=0;gap=[]
    for j,v in enumerate(ts,1):
        V+=v;gap.append(j*L-V)       # >0: still above start-size scale
    # ideal sequence v*_j = floor(jL)-floor((j-1)L)
    ideal=[math.floor(j*L)-math.floor((j-1)*L) for j in range(1,len(ts)+1)]
    match=sum(1 for a,b in zip(ts,ideal) if a==b)/len(ts)
    print("  steps matching ideal Sturmian v*_j: %.3f ; max gap=%.2f at j=%d, min gap=%.2f; trunk fuel at 100,200,300: %s"%(match,max(gap),gap.index(max(gap))+1,min(gap),[round(gap[k-1],1) for k in (100,200,300) if k<=len(gap)]))
    print("  first 40 v:",ts[:40])
    print("  size log2 along trunk at j=0,50,100,150,200,250,300:",[round(math.log2(tv[k]),1) for k in (0,50,100,150,200,250,300) if k<len(tv)])
