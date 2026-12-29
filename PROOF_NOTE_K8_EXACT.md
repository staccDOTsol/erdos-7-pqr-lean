# Unconditional Exact `k = 8` Charging Pillars for Erdos Problem #7 (`p_i >= 542,522`)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K8Exact.lean](Erdos7K8Exact.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K8Exact.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Theorem

For all pairwise coprime integers `p_0, ..., p_7 >= 542,522` (letting `q_i = p_i - 1 >= 542,521`), the canonical cyclic-index witness of `Erdos7CyclicK.lean` satisfies the exact covering formula:

```text
u(p_0 p_1 p_2 p_3 p_4 p_5 p_6 p_7) = cyclic_IE(q_0, q_1, q_2, q_3, q_4, q_5, q_6, q_7)
```

where `cyclic_IE` sums over all pairwise-disjoint block packings of `{0, ..., 7}` with blocks of size `>= 2`.

## Proof Architecture

1. **Degree-`<= 1` peeling:** In `{0..7}`, sizes `6, 7, 8` have degree `<= 1` in the disjointness graph, leaving only the `210` flats of sizes `{2, 3, 4, 5}` (`28 + 56 + 70 + 56 = 210`).
2. **Conflict-space support (`Erdos7BitmaskConflict.bitmask_k8_s_neg_imp_c345`):** Every `s(F) < 0` point has `C_3 + C_4 + C_5 >= 1`, so it lies on at least one `P_e` (3D), `Q_f` (4D), or `R_g` (5D) conflict space.
3. **Trivial bad-point bound (`k8_M2_max_eq`, `k8_triv_lower_s`):** `M2_max = 210 + 560 + 420 + 168 + 280 + 280 + 56 + 35 = 2,009`, giving `s(F) >= -2,009 * (C_3 + C_4 + C_5)`.
4. **Good-point ratios:**
   - `P_e` (3D, `5` free coords): `2 * s >= C_3` (`mult = 4,018`).
   - `Q_f` (4D, `4` free coords): `4 * s >= C_4` (`mult = 8,036`).
   - `R_g` (5D, `3` free coords, `k8_rg_no_c34_good_ratio`): when `C_3 = C_4 = 0` and `C_5 >= 1` inside a 5-element set `g`, `m <= 6` and `M_2 <= 1`, giving `s >= 1` and `3 * s >= C_5` (`mult = 6,027`).
5. **Individual charging thresholds:**
   - `k8_3d_space_charging_ge1531`: `q_3..q_7 >= 1,531` (`p_i >= 1,532`, pure ratio bound via `1524 * q <= 1531 * (q - 7)`).
   - `k8_4d_space_charging_ge3500`: `q_4..q_7 >= 3,500` (`p_i >= 3,501`, exact non-negative polynomial expansion).
   - `k8_5d_space_charging_ge542521`: `q_5..q_7 >= 542,521` (`p_i >= 542,522`, exact non-negative polynomial expansion).

## Honest Scope Note

`Erdos7K8Exact.lean` formally proves all `6` charging pillars in core Lean 4 (`v4.37.1`, strictly `[propext, Classical.choice, Quot.sound]`). The 8D CRT bijection, degree-`<= 1` peeling of sizes `{6,7,8}`, the `m <= 6` / `M_2 <= 1` case analysis on `C_3 = C_4 = 0` inside `{0..4}`, and the double-counting assembly are documented above.
