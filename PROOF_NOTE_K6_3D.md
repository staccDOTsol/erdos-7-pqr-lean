# k = 6 Exact 3D-Conflict-Obligation Theorem (Erdos Problem #7)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7Pqrstu.lean](Erdos7Pqrstu.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7Pqrstu.lean` (exit code 0, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 Mathlib / `Std` imports, zero brute-force enumeration)

## Theorem

In any 6-factor covering of the CRT box `S = prod_{i=0}^5 {1, ..., q_i}`, all `22` flats of size `>= 4` (`15` of size `4`, `6` of size `5`, `1` of size `6`) have degree `<= 1` in the disjointness graph `G(x)` at every point `x in S`. Dropping them reduces the exact inclusion-exclusion excess to:

```text
Delta_{2,3} = sum_{x in S} s(F(x))
```

where `F(x)` is the `Nodup` family of size-2 and size-3 flats containing `x` (encoded as 6-bit masks `< 64`), and:

```text
s(F) = (|F| - 1) - M2(F) + M3(F)   (for |F| >= 1, else 0)
```

with `M2(F)` = number of disjoint pairs in `F` and `M3(F)` = number of disjoint `(2, 2, 2)` triples in `F`.

Define a **3D conflict pair** to be two distinct sets `A, B in F` with `A cap B != empty` and `|A u B| = 3` (equivalently, either two size-2 flats sharing 1 coordinate or a size-2 flat contained in a size-3 flat). Every such pair intersects in a 3D subspace of size `q_d * q_e * q_f`.

We prove four theorems in core Lean 4 (`v4.37.1`, all strictly `[propext, Classical.choice, Quot.sound]`):

1. **`Erdos7Pqrstu.no_3d_conflict_deg3_le1`**:
   If `F` contains no 3D conflict pair, then every size-3 subset `A in F` is disjoint from at most `1` other subset in `F` (since any two distinct subsets of size `>= 2` inside the 3-element complement `A^c` necessarily intersect and have union size `3`).

2. **`Erdos7Pqrstu.matching_s_eq_zero`**:
   Every pairwise-disjoint collection of size-2 subsets of `{0..5}` has `s = 0` (covering sizes `0, 1, 2, 3`, including the `(2, 2, 2)` triple `2 - 3 + 1 = 0`; size `>= 4` is impossible since `4 * 2 = 8 > 6`).

3. **`Erdos7Pqrstu.no_3d_conflict_s_nonneg`**:
   By permutation invariance of `countM2`, `countM3`, `excessS` and strong induction peeling off one degree-`<= 1` size-3 subset at a time (which participates in `0` disjoint triples since `3 + 2 + 2 = 7 > 6`), every `F` with no 3D conflict pair satisfies `s(F) >= 0`.

4. **`Erdos7Pqrstu.s_neg_imp_3d_conflict`**:
   Contrapositive: if `s(F) < 0` at a point `x in S`, then `F` MUST contain a 3D conflict pair (`|A u B| = 3`). In particular, 1D `(3, 3)` conflicts and 2D `(2, 3)` / `(3, 3)` conflicts alone can NEVER produce a negative-excess point in `k = 6`.

## Honest Scope Note

`Erdos7Pqrstu.lean` proves the unconditional structural theorem that every `s(x) < 0` point in `k = 6` lies on a 3D conflict space (`|A u B| = 3`), valid for all box sizes `q_0..q_5` with zero finite-size hypothesis. Together with `Erdos7K6.lean` and `Erdos7CyclicK.lean`, this gives the exact `k = 6` cyclic-index upper bound and the complete structural reduction of the negative-excess locus; the global 3D conflict-space charging bound `Delta_{2,3} >= 0` across all `35` size-2 and size-3 flats remains open for a future Lean step.
