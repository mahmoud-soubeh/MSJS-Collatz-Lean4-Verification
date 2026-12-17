# Sharper bound for C_j.  Before the first crossing, V_i <= floor(i*log2 3) for 1<=i<j, hence
#   2^{V_i}/3^i <= 2^{-{i log2 3}}   ({x} = fractional part), and
#   C_j = 3^{j-1} * sum_{i<j} 2^{V_i}/3^i  <=  3^{j-1} * S_j,   S_j = sum_{i<j} 2^{-{i log2 3}}.
# The bound is attained by the Beatty pattern V_i = floor(i log2 3), so it cannot be improved
# over admissible patterns.  A delay at j forces  n <= C_j/(2^V - 3^j) <= S_j/(3 g_j).
# (S_j uses floating point with a safety factor 1+1e-6.)
import math, sys
J = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
p3 = 1; S = 0.0
rec = []; maxB = 0
for j in range(1, J+1):
    p3 *= 3
    q = p3 // 3                                   # 3^i with i = j-1
    bl = q.bit_length()
    mant = (q >> (bl-54)) / 2.0**53 if bl > 54 else q / 2.0**(bl-1)   # 3^i / 2^floor(i log2 3) in [1,2)
    S += 2.0 ** (-math.log2(mant))                # 2^{-{i log2 3}} = 1/mant
    V = p3.bit_length()
    gap = (1 << V) - p3
    g = ((gap << 64) // p3) / 2.0**64            # relative gap g_j
    B = S * (1 + 1e-6) / (3 * g)
    if B > maxB:
        maxB = B; rec.append((j, V, round(B, 1), round(S, 2)))
for r in rec: print(r)
