# Universal All-`k >= 6` Dimensional-Descent Charging Bound (`O(k * 2^(4k/3))`)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7AllKDescent.lean](Erdos7AllKDescent.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7AllKDescent.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Exponential `2^(k/6)` Improvement over `Erdos7AllKExplicitCk.lean`

For **every** dimension `k >= 6` and **every** conflict-space rank `3 <= r <= k - 3` (`d = k - r >= 3` free coordinates, `b = 2^r - 1` bad residues per coordinate), every bad point with `t <= 2` bad coordinates lies inside a `(r + t)`-element sub-instance with `k' <= r + 2`, where `K_r(k') = 0`. Thus **only `t >= 3`** contributes!

- Old `Erdos7AllKExplicitCk.lean`: `R(k) = k * 2^(3*k/2 - 2)` (`O(k * 2^{1.5k})`)
- **New `Erdos7AllKDescent.lean`:** **`R_dd(k) = k * 2^((4 * k - 5) / 3)`** (**`O(k * 2^{4k/3})`, an exponential `2^(k/6)` improvement for all `k >= 6`!**)
- **`all_k_descent_beats_explicit`**: `Q_dd(k) = R_dd(k) + 2^(k - 3) <= k * 2^(4 * k / 3)` for all `k >= 6`.

## Certified Theorems (`7/7` strictly `[propext, Classical.choice, Quot.sound]`)

1. `esym_le_choose_mul_prodR`: elementary symmetric polynomial bound `R^(|rs| - t) * esym t rs <= choose(|rs|, t) * prodR rs`.
2. `pow_add_le_two_mul`: pure-`Nat` bound `(R + X)^m <= 2 * R^m` whenever `2 * d * X <= R` and `m <= d` (zero `e`).
3. `choose_add3_le`: `choose(d, j + 3) <= d^3 * choose(d - 3, j)` for all `d >= 3`.
4. `binom_sum_eq`: pure-`Nat` binomial theorem `sum_{j=0}^m choose(m, j) * X^j * R^(m - j) = (R + X)^m`.
5. `tail3_sum_le`: `sum_{j=0}^{d-3} choose(d, j + 3) * X^(j + 3) * R^(d - (j + 3)) <= d^3 * X^3 * (R + X)^(d - 3)`.
6. `all_k_descent_beats_explicit`: `Q_dd(k) <= k * 2^(4 * k / 3)` for all `k >= 6`.
7. `all_k_descent_bound`: for all `k >= 6`, `3 <= r <= k - 3`, `|rs| = k - r`, and `allGe (R_dd k) rs`:
   `sum_{t=3}^{k-r} M(r + t, r) * (2^r - 1)^t * esym(k - r - t, rs) <= prodR rs`.

## Honest Scope Note

`Erdos7AllKDescent.lean` formally proves all `7` exported theorems in core Lean 4 (`v4.37.1`, strictly `[propext, Classical.choice, Quot.sound]`). It is 100% self-contained and unconditional for all `k >= 6, 3 <= r <= k - 3`. Connecting `K_r(k') = 0` (`r >= k' - 2`) and `M(r + t, r) <= 2^(r + t - 1)` to the `k`-dimensional CRT double-counting assembly follows `PROOF_NOTE_K9_DESCENT114.md`.
