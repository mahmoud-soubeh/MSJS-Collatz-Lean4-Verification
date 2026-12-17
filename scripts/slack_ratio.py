# (B) slack at the first crossing j=j_T:  S(n) = n*(2^V - 3^j) / C_j   (descent iff S > 1).
# Report the smallest S found, and where it occurs; also the share of events with S < 2, 5, 10.
import sys, math
N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000000
minS = []; cnt = 0; lt = {2:0,5:0,10:0}
for n in range(3, N, 2):
    m, V, C, j = n, 0, 0, 0
    while True:
        t = 3*m + 1; v = (t & -t).bit_length() - 1
        C = 3*C + (1 << V); m = t >> v; V += v; j += 1
        if (1 << V) > 3**j: break
    S = n * ((1 << V) - 3**j) / C
    cnt += 1
    for k in lt:
        if S < k: lt[k] += 1
    if S < 3: minS.append((round(S,4), n, j, V))
minS.sort()
print("events:", cnt, " shares with S<2,5,10:", {k: round(100*v/cnt,3) for k,v in lt.items()}, "%")
print("smallest S:", minS[:10])
print("any S<=1 (delay)?", any(s[0] <= 1 for s in minS))
