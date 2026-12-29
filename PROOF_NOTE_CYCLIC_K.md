# General-k Cyclic-Index Flat Packing Theorem (Erdos Problem #7)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7CyclicK.lean](Erdos7CyclicK.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7CyclicK.lean` (exit code 0, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 Mathlib / `Std` imports)

## Theorem Statement

For any integer `k >= 2` and any strictly increasing subset `I = [i_0 < i_1 < ... < i_{r-1}]` of `{0, ..., k - 1}` with `r >= 2`, define the cyclic-index assignment `val_I : I -> Nat` by:

- `val_I(i_t) = i_{t+1}` for `t + 1 < r`
- `val_I(i_{r-1}) = i_0 + 1`

Define the coordinate flat `F_I` inside the `k`-dimensional CRT box `S = prod_{i=0}^{k-1} {1, ..., p_i - 1}` by fixing coordinate `x_i = val_I(i)` for every `i in I` and leaving coordinates outside `I` free.

We prove two theorems in core Lean 4 (`v4.37.1`):

1. **`Erdos7CyclicK.cyclicVal_range_bound`** (`[propext, Classical.choice, Quot.sound]`):
   For every `k >= 2`, strictly sorted `I subseteq {0, ..., k - 1}` with `|I| >= 2`, and `m in I`, the assigned value `v = val_I(m)` satisfies `1 <= v <= k - 1`. Hence every flat `F_I` lies inside `S` whenever `p_i >= k` for all `i`.

2. **`Erdos7CyclicK.cyclic_flats_agree_imp_eq`** (`[propext, Classical.choice, Quot.sound]`):
   For any two strictly sorted lists `I, J` with `|I|, |J| >= 2`, if `I` and `J` share at least one element and satisfy `val_I(x) = val_J(x)` for every `x in I cap J`, then `I = J`.
   Equivalently, distinct flats `F_I != F_J` intersect inside `S` if and only if `I` and `J` are disjoint.

## Proof Sketch

For any `m in I` with `|I| >= 2`, `cyclicVal_dichotomy` establishes an exact dichotomy comparing `m` and `v = val_I(m)`:

- If `m < v`, then `v in I` and `v` is the smallest element of `I` strictly greater than `m`.
- If `v <= m`, then `m = max(I)` and `v - 1 = min(I)`.

Because `I` and `J` agree on every shared element:

1. `cyclic_step_closed` shows that stepping `m -> v` (when `m < v`) or `m -> v - 1` (when `v <= m`) preserves membership in `I cap J` and reaches a common minimum `m_0 = min(I) = min(J)` (`reach_shared_min`).
2. `walk_min_subset` steps forward from `m_0` along the strictly increasing order of `I` (bounded by distance `y - m`) to show `I subseteq J`, and symmetrically `J subseteq I`.
3. `strictlySorted_eq_of_mem_iff` concludes `I = J`.

## Consequence for k = 2, 3, 4, 5, ...

By inclusion-exclusion over all pairwise-disjoint block packings of `{0, ..., k - 1}` with blocks of size `>= 2`, the cyclic-index rule produces an exact upper bound on the minimum uncovered residue count `u(p_1 ... p_k)` for all pairwise coprime `p_1, ..., p_k >= k`:

- `k = 2`: `1` flat (`(0,1)`).
- `k = 3`: `4` flats (`(0,1), (0,2), (1,2), (0,1,2)`), matching `Erdos7Pqr.lean`.
- `k = 4`: `11` flats, matching `Erdos7Pqrs.lean`.
- `k = 5`: `26` flats; inclusion-exclusion gives
  `prod(p_i - 1) - sum_{|B| >= 2} prod_{l notin B}(p_l - 1) + 3 * sum(p_i - 1) + 10`
  (verified directly in Python: `273` for `(5,5,5,5,5)` and `37,757` for `(5,7,11,13,17)`).
- `k = 6`: `57` flats; `k = 7`: `120` flats (all `7,140` pairs satisfy `compatible <=> disjoint`).

## Honest Scope Note

`Erdos7CyclicK.lean` proves the exact general-`k` combinatorial range bound and intersection dichotomy for arbitrary `k >= 2`. It does not by itself prove the CRT lift from 1D congruences to the `k`-dimensional box or the lower bound showing optimality for `k >= 5` (those are proved separately for `k = 3` in `Erdos7Pqr.lean` and `k = 4` in `Erdos7Pqrs.lean` and `Erdos7_3qrs.lean`).
