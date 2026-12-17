# -*- coding: utf-8 -*-
"""
Units digits of F1, F2, F3 by K for the maps  n -> a*n+1 (odd n),  n -> n/2 (even n),  a = 1, 3, 5, 7.

For an odd number n = 2K+1 (K = 0, 1, 2, ...):
    F1 = n            = 2K + 1
    F2 = a*n + 1      = 2a*K + (a+1)
    F3 = F2 / 2       = a*K + (a+1)/2        (a is odd, so a+1 is even and F3 is an integer)
The first line is exactly F1 -> F2 -> F3 of the paper (a = 3 gives 6K+4 and 3K+2).

Run in IDLE (F5) or:  python collatz_ak_digits.py
It prints the tables, the period of each units-digit sequence, and writes collatz_ak_digits.csv
next to the script. Change MAX_K or A_VALUES below if you want.
"""
import csv, os

A_VALUES = (1, 3, 5, 7)
MAX_K = 40          # number of K values shown in the printed table (K = 0 .. MAX_K-1)

def F(a, K):
    f1 = 2 * K + 1
    f2 = a * f1 + 1
    f3 = f2 // 2
    assert f2 % 2 == 0
    return f1, f2, f3

def period(seq):
    n = len(seq)
    for p in range(1, n // 2 + 1):
        if all(seq[i] == seq[i + p] for i in range(n - p)):
            return p
    return None

def main():
    rows = []
    print("Units digits (d) of F1, F2, F3 by K, for each a  (map: odd n -> a*n+1, even n -> n/2)")
    for a in A_VALUES:
        print("\n=== a = %d ===  F1 = 2K+1,  F2 = %dK + %d,  F3 = %dK + %d" %
              (a, 2 * a, a + 1, a, (a + 1) // 2))
        print(" K |  F1  F2  F3 | d1 d2 d3")
        d1s, d2s, d3s = [], [], []
        for K in range(MAX_K):
            f1, f2, f3 = F(a, K)
            d1s.append(f1 % 10); d2s.append(f2 % 10); d3s.append(f3 % 10)
            print("%2d | %3d %3d %3d |  %d  %d  %d" % (K, f1, f2, f3, f1 % 10, f2 % 10, f3 % 10))
        # longer run to find the exact periods
        long1 = [F(a, K)[0] % 10 for K in range(400)]
        long2 = [F(a, K)[1] % 10 for K in range(400)]
        long3 = [F(a, K)[2] % 10 for K in range(400)]
        print("period of units digit of F1: %s, F2: %s, F3: %s (in K)" %
              (period(long1), period(long2), period(long3)))
        print("one period of d1:", long1[:period(long1)])
        print("one period of d2:", long2[:period(long2)])
        print("one period of d3:", long3[:period(long3)])
        for K in range(MAX_K):
            f1, f2, f3 = F(a, K)
            rows.append([a, K, f1, f2, f3, f1 % 10, f2 % 10, f3 % 10])
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "collatz_ak_digits.csv")
    with open(path, "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["a", "K", "F1", "F2", "F3", "d1", "d2", "d3"])
        w.writerows(rows)
    print("\nCSV written:", path)

if __name__ == "__main__":
    main()
