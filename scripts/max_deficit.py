# (A) Maximal "deficit" D(n) = max_{j < j_T} (j*log2(3) - V_j) before the first descent,
# compared with log2 n and with the real peak ratio log2(max n_j / n).
import math, sys
L = math.log2(3)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
best = {}                      # bit length -> (max D, n)
rec = []                       # record holders of D over n
recD = -1
maxratio = 0
for n in range(3, N, 2):
    m, V, j = n, 0, 0
    D = 0.0; peak = n
    while True:
        t = 3*m + 1; v = (t & -t).bit_length() - 1
        m = t >> v; V += v; j += 1
        if m > peak: peak = m
        d = j*L - V
        if d > D: D = d
        if m < n: break
    b = n.bit_length()
    if b not in best or D > best[b][0]: best[b] = (D, n, j)
    if D > recD: recD = D; rec.append((round(D,3), n, j))
    r = D / math.log2(n)
    if r > maxratio: maxratio = r; argr = (n, round(D,3), j)
print("bits : max D   (n, odd steps to descent)   D/bits")
for b in sorted(best):
    D, n, j = best[b]
    print(f"{b:4d} : {D:7.3f}   ({n}, {j})   {D/b:.3f}")
print("records of D:", rec[-6:])
print("max D/log2(n):", round(maxratio,3), argr)
