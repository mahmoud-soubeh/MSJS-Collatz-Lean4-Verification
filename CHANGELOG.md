# Changelog
- Initial release: 13-part Lean 4 formalization (comparator: 2,011 / 2,014 / 2,014 declarations, SHA-256 2b8363...cde1d); parts 1-12 file kept for the earlier run (1,987 / 1,990 / 1,990, SHA-256 86621f9b...0ed3); draft paper 2.1 and its programs.

## 13-part Lean verification
- Added `lean/MSJS_Grand_Unified_Formalization.lean` (13 parts), comparator log, screenshots.
- Comparator Live, Lean v4.37.0: 34 statements validated; SHA-256 2b8363279d5fa11395bb35074eb166d9abf6654c0b7a1182bfc3476444fcde1d; nanoda, lean4lean (2011), con-ron (2014), con-leche (2014), Lean paranoid, Lean default succeeded.
- Parts 1–12 unchanged from the earlier 29-statement run; Part 13 adds 5 statements.
- `msjs_grand_unification_theorem` is a conditional reduction; Collatz is not proved.

## Corrections in paper 2.1 relative to 2.0
- Section 14.x (Baker-type bound): the exponent for the irrationality of log3/log2 was written as 4.12 in 2.0; that is the exponent of the linear form |p+q1 log2+q2 log3|>H^-4.117. The exponent needed in the proposition is about 5.12. Corrected (the computed no-delay range, j<=79334, is unaffected).
- References: Wu–Wang (J. Number Theory 142 (2014), 264–273; author order corrected), Bernstein–Lagarias (Can. J. Math. 48 (1996), no. 6, 1154–1169, DOI 10.4153/CJM-1996-060-x) completed.
- Removed from the relation paragraph the DOI of version 2.0.
