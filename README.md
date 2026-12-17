# MSJS-Collatz-Lean4-Verification

Machine-checked Lean 4 formalization of the 13-part Modular Special Jump System (MSJS) framework for the Collatz problem, by Mahmoud Sabri Jaber Suobeh.

> **Status.** The Collatz conjecture is **not proved** by this work. The formalization checks algebraic laws, finite computations, sieves that cover part of the residue classes, and a **conditional** reduction whose hypothesis is the open part of the conjecture. See "What is conditional".

## Verification
- Proof assistant: Lean 4 (`v4.37.0`, environment "Latest Mathlib with Lean v4.37.0" of Comparator Live). The proofs use Lean core only.
- No `sorry` in the solution file. Independent check by Comparator Live: nanoda, lean4lean (2,011 declarations), con-ron (2,014), con-leche (2,014), Lean paranoid and Lean default all report success.
- Certified challenge SHA-256: `2b8363279d5fa11395bb35074eb166d9abf6654c0b7a1182bfc3476444fcde1d` (13-part challenge).
- Comparator validated 34 theorem statements (34 `sorry` placeholders in the challenge file, by design). Screenshots and checker log: `lean/`. Note: the 13-part file is `lean/MSJS_Grand_Unified_Formalization.lean`, kept byte-for-byte as verified. Two comments in Part 5 ("> 93.5%", "<6.5%") are stale: the proved figure for mod 512 is 92.58% (38 critical classes). Comments do not affect the check.
- Zenodo DOI: `10.5281/zenodo.25321687`.
- The comparator shows that the solution proves the **stated** formal statements; it does not show that the statements are the intended mathematics, and it does not turn conditional statements into unconditional ones. The axioms used can be listed with `#print axioms <theorem>`.
- Earlier run (parts 1–12, 29 statements; SHA-256 `86621f9ba0f1b88fa043d34be2005ecd1884613a8c3491b2633a6a30a0210ed3`; 1,987 / 1,990 / 1,990 declarations): file `lean/MSJS_Formal_Verification_parts1-12.lean`.

## Content (13 parts)
| Part | Content | Status |
|---|---|---|
| 1 | `F3(k) - F1(k) = k + 1`, `F2(k)/2 = F3(k)` | proved |
| 2 | decimal scale laws for the odd and even step (`+5*10^(n-1)` offset) | proved |
| 3 | every `0 < n <= 64` reaches 1; level propagation `2^L -> 2^(L+1)` | finite check proved; propagation **conditional** (needs descent for all `n` in `[2^L, 2^(L+1))`) |
| 4 | affine soundness; mod-256 sieve: 19 critical classes, 237/256 = **92.58%** descend within 8 steps (`n >= 1024`) | proved |
| 5 | mod-512 sieve: 38 critical classes of 512, again **92.58%** (each critical class mod 256 lifts to two) (`n >= 2048`) | proved |
| 6 | `k` rising steps from `2^k m - 1` give `3^k m - 1` (even for odd `m`) | proved |
| 7 | every odd `n >= 3` is `2^k u - 1` with `u` odd and is even after `k` steps | proved (structure of the ascent; not a descent result) |
| 8 | macro-jump `(k + j)` and its conservation law `2^(k+j) w = 3^k (2^k u) - 2^k` | proved |
| 9 | single-jump descent when `2^(k+j) > 3^k` and `2^k u >= 2^(k+j+1)`; chain version | proved; chain-level collapse **conditional** |
| 10 | `F1,F2,F3` cycle only at `k = 0`; no non-trivial single macro-cycle for `k, j <= 12` | proved (finite range only; not a general exclusion of cycles) |
| 11 | `R`-jump conservation `2^S n_R = 3^K n_0 + C` | proved |
| 12 | every `64 <= n < 2048` has an iterate below `n`; `msjs_all_levels_collapse`; `msjs_grand_unification_theorem` | finite check proved; last two **conditional** |
| 13 | collapse of `2^m` in `m` steps; units digit of `3*2^m + 1` cycles `7,3,5,9`; `5 -> 6` units law; Bridge-5 `5 -> 8 -> 4 -> 2 -> 1` | proved |

## What is conditional
`msjs_level_propagation`, `msjs_macro_chain_level_collapse`, `msjs_all_levels_collapse` and `msjs_grand_unification_theorem` assume a descent hypothesis. The hypothesis of the last one (every `n >= 2048` in a critical class mod 512 is joined by a macro-jump chain to a smaller number) is, by the conservation law of part 11, equivalent to the descent of `n` itself: it is the unproved content of the conjecture. The name of the theorem is kept because it is part of the certified challenge; "conditional reduction" describes it better.

Critical classes do not disappear at higher levels: the same test leaves 19, 38, 64, 226, 734, 2114, 7495 classes for `k = 8, 9, 10, 12, 14, 16, 18` (about 1.8 times more per level, slowly decreasing fraction), and the classes `-1 mod 2^k` are always critical. These sieves are Terras-type results.

## Evidence, not proof
Direct verification of the conjecture to about `2^71` (Barina 2025) and the computations in the accompanying paper are evidence, not proof.

## Repository layout
- `lean/` : Lean files and comparator results.
- `docs/` : appendix (English and Arabic).
- `paper_v2.1/` : the accompanying paper, version 2.1 (English and Arabic PDF, LaTeX source). Collatz is not proved in it; Hypothesis H and the conjecture are open.
- `scripts/` : Python/C programs used in the paper (version 2.1).

## Citation
Suobeh, M. S. J. (2026). *Bridge Structure of Collatz Trajectories, version 2.1, with a 13-part Lean 4 formalization and measurements*. Zenodo. https://doi.org/10.5281/zenodo.25321687
