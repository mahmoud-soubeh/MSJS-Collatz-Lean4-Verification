# Checks the "wave + closure" block:  n = 2^k a - 1  (k = v2(n+1) >= 1, a odd).
# After k-1 rising steps n_{k-1} = 2*3^(k-1)*a - 1;  closure: 3 n_{k-1}+1 = 2*(3^k a - 1);
# w = v2(3^k a - 1);  F(n) = (3^k a - 1)/2^w;  F < n  <=>  a(2^(k+w) - 3^k) > 2^w - 1.
def v2(x): return (x & -x).bit_length() - 1
def S(n):
    t = 3*n + 1; return t >> v2(t)
N = 10**6
tot = notdesc = guaranteed = formula_bad = cond_bad = 0
surv = {}                                  # j_A > j  counts
for n in range(3, N, 2):
    k = v2(n + 1); a = (n + 1) >> k; tot += 1
    m = n
    for _ in range(k): m = S(m)            # k odd steps = (k-1) rises + closure
    w = v2(3**k * a - 1); F = (3**k * a - 1) >> w
    if F != m: formula_bad += 1
    if (F < n) != (a * (2**(k + w) - 3**k) > 2**w - 1): cond_bad += 1
    # n_i > n for i<k (the wave), so j_A = k exactly when F < n
    if F >= n:
        notdesc += 1
        if k >= 2 and w == 1: guaranteed += 1
    if k >= 2 and w == 1 and not (F > n): cond_bad += 1
    # actual first descent index
    m, j = n, 0
    while True:
        m = S(m); j += 1
        if m < n: break
    surv[j] = surv.get(j, 0) + 1
print("odd n in [3,%d): %d" % (N, tot))
print("formula F(n) == S^k(n) mismatches:", formula_bad, "; condition mismatches:", cond_bad)
print("F(n) >= n :", notdesc, " (%.2f%%)" % (100*notdesc/tot), "; of these k>=2,w=1 :", guaranteed, " (%.2f%%)" % (100*guaranteed/tot))
print("examples:", [(n, [S(n)]) for n in (11, 7, 31)])
acc = 0; print("j_A distribution (share of odd n with first descent after exactly j odd steps):")
for j in range(1, 13):
    c = surv.get(j, 0); acc += c
    print(f"  j_A={j:2d}: {100*c/tot:6.2f}%   still above start after j steps: {100*(tot-acc)/tot:6.2f}%")
