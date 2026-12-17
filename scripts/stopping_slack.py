# Stopping time on the odd-to-odd map S(n)=(3n+1)/2^v.  Compare:
#   j_A(n): first j with n_j < n          (actual stopping time, in odd steps)
#   j_T(n): first j with 2^{V_j} > 3^j    (combinatorial / Terras-type condition, ignores C_j)
# Identity checked on every step:  2^{V_j} n_j = 3^j n + C_j,  C_j = sum_{i<j} 3^{j-1-i} 2^{V_i}.
import sys, math
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
same = later = earlier = 0
worst = []
for n in range(3, N, 2):
    m, V, C, j = n, 0, 0, 0
    jT = jA = None
    while jA is None or jT is None:
        t = 3*m + 1
        v = (t & -t).bit_length() - 1
        C = 3*C + (1 << V)          # C_{j+1} = 3*C_j + 2^{V_j}
        m = t >> v
        V += v
        j += 1
        assert (1 << V) * m == 3**j * n + C
        if jT is None and (1 << V) > 3**j: jT = j
        if jA is None and m < n: jA = j
    if jA == jT: same += 1
    elif jA > jT: later += 1; worst.append((jA - jT, n, jT, jA))
    else: earlier += 1
tot = same + later + earlier
print(f"odd n in [3,{N}): {tot}")
print(f"j_A == j_T : {same} ({100*same/tot:.2f}%)")
print(f"j_A  > j_T : {later} ({100*later/tot:.2f}%)   (the +1 terms delay the descent)")
print(f"j_A  < j_T : {earlier} ({100*earlier/tot:.2f}%)")
worst.sort(reverse=True)
print("largest delays (j_A-j_T, n, j_T, j_A):", worst[:8])
