# Unconditional `k = 7` 3D/4D-Conflict-Obligation Theorem (`Erdos7K7No34.lean`)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K7No34.lean](Erdos7K7No34.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K7No34.lean` (zero Mathlib, zero `sorry`, zero `native_decide`, zero brute-force enumeration!)

## Theorem

In `k = 7`, after degree-`<= 1` peeling of sizes `7` (deg `0`), `6` (deg `0`), and `5` (deg `1`), the `91` surviving flats are all subsets of `{0..6}` of sizes `2, 3, 4`. Since `4 * 2 = 8 > 7`, `M_4 = 0` identically and the inclusion-exclusion excess at a point hitting `F` is:

```text
s(F) = (|F| - 1) - M_2(F) + M_3(F)
```

Unlike `k = 6` (`Erdos7Pqrstu.lean`, where `C_3 = 0 => s(F) >= 0`), in `k = 7` **`C_3 = 0` alone is NOT sufficient** (counterexample: `F_2 = {(3,6),(1,2),(0,5)}`, `10` triples avoiding `F_2`, `F_4 = {(0,1,2,4)}` gives `m = 14, M_2 = 20, M_3 = 1, s = -6, C_3 = 0, C_4 = 44`).

Instead, we prove unconditionally that **if `C_3(F) = 0` AND `C_4(F) = 0`, then `s(F) >= 0`** -- equivalently, every negative-excess point in `k = 7` must lie on a `3D` or `4D` conflict space (`|A u B| in {3, 4}`)!

## Core Zero-Enumeration Pillars Proved in Lean 4

1. **`no_c34_pair_disj`**: when `C_3 = 0`, `F_2` is a matching (size `<= 3`).
2. **`k7_no_c34_pair_tri_disj`**: when `C_3 = C_4 = 0`, every pair in `F_2` is disjoint from every triple in `F_3`.
3. **`k7_no_two_quads_disj`**: no two `4`-subsets in `{0..6}` are disjoint (`4 + 4 = 8 > 7`).
4. **`k7_quad_disj_deg_le1`**: **every** `q in F_4` is disjoint from at most `1` flat in `F_2 union F_3` (when `C_3 = C_4 = 0`), enabling immediate degree-`<= 1` peeling of all of `F_4`.
5. **`k7_sts_deg_le1`**: in any partial `STS(7)` (triples with pairwise intersection `<= 1`), every triple is disjoint from at most `1` other triple (`3 + 3 - 4 = 2`), so `2 * M_2 <= |F_3|` and `s(F_3) >= 0`.
6. **`k7_sts_s_nonneg`**, **`k7_quad_peel_step`**, **`k7_case_f2_eq_3_s_nonneg`**, **`k7_case_f2_eq_2_f3_eq_1_s_nonneg`**, **`k7_case_f2_eq_1_s_nonneg`**: pure `Int`/`Nat` closure of all 4 matching-size cases `|F_2| in {0, 1, 2, 3}`.
