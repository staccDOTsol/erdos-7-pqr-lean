# Proof Note: Concrete `k`-Bit Bitmask Conflict-Obligation Theorem (`Erdos7BitmaskConflict.lean`)

`Erdos7BitmaskConflict.lean` is a standalone, zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-enumeration Lean 4 (`v4.37.1`) proof that instantiates the abstract `(size, disj, unionSize)` interface of `Erdos7GeneralKConflict.lean` on plain `Nat` bitmasks of arbitrary width `k >= 6`.

## Main Theorems

1. **`bitmask_s_neg_imp_conflict`** (all `k >= 6`, `F : List Nat`):
   For any non-empty `Nodup` list `F` of `Nat` bitmasks with `popk k x >= 2` for all `x ∈ F`, if
   ```text
   s(F) = altSum (disjK k) F - 1 < 0,
   ```
   then there exist distinct `a, b ∈ F` sharing a bit below `k` (`(a &&& b) % 2^k ≠ 0`) with `popk k (a ||| b) <= k - 3`.

2. **`bitmask_k6_s_neg_imp_c3`** (`k = 6`, `x < 64`):
   Every negative-excess family of flats of size `>= 2` in `{0, ..., 5}` contains distinct intersecting `a, b` with `popk 6 (a ||| b) = 3`.

3. **`bitmask_k7_s_neg_imp_c34`** (`k = 7`, `x < 128`):
   Every negative-excess family of flats of size `>= 2` in `{0, ..., 6}` contains distinct intersecting `a, b` with `popk 7 (a ||| b) ∈ {3, 4}`. This strictly strengthens the flat-size hypothesis of `Erdos7K7Assembly.lean` (allowing sizes `2..7`, not only `{2, 3, 4}`).

4. **`bitmask_k8_s_neg_imp_c345`** (`k = 8`, `x < 256`):
   Every negative-excess family of flats of size `>= 2` in `{0, ..., 7}` contains distinct intersecting `a, b` with `3 <= popk 8 (a ||| b) <= 5`.

## Key Bitmask Lemmas

- `popk_and_add_or`: `popk k (a &&& b) + popk k (a ||| b) = popk k a + popk k b` for all `k, a, b : Nat`.
- `popk_eq_zero_iff`: `popk k m = 0 ↔ m % 2^k = 0`.
- `popk_or_le_compl`: if `x` is disjoint from both `y1` and `y2` on bits `< k`, then `popk k (y1 ||| y2) + popk k x <= k`.
- `popk_pair_u`: two intersecting size-2 flats have union size `<= 3`.
- `popk_or_ge3_of_ne`: two distinct flats of size `>= 2` below `2^k` have union size `>= 3`.

## Verification

- Command: `elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7BitmaskConflict.lean`
- Exit code `0`, `0` errors, `0` warnings.
- `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for all four exported theorems.

Author: `@staccoverflow`
