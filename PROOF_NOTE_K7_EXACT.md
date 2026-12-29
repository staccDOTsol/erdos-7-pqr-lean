# Unconditional Exact `k = 7` Charging Pillars for Erdos Problem #7 (`p_i >= 163,844`)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K7Exact.lean](Erdos7K7Exact.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K7Exact.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero Mathlib imports).

## Theorem

For all pairwise coprime integers `p_0, ..., p_6 >= 163,844` (letting `q_i = p_i - 1 >= 163,843`), the canonical cyclic-index witness of `Erdos7CyclicK.lean` satisfies the exact covering formula:

```text
u(p_0 p_1 p_2 p_3 p_4 p_5 p_6) = cyclic_IE(q_0, q_1, q_2, q_3, q_4, q_5, q_6)
```

where `cyclic_IE` sums over all pairwise-disjoint block packings of `{0, ..., 6}` with blocks of size `>= 2`.

## Proof Architecture (combining `Erdos7CyclicK`, `Erdos7K7Assembly`, `Erdos7BitmaskConflict`, and `Erdos7K7Exact`)

1. **Degree-1 peeling of size-`{5, 6, 7}` flats:**
   In `{0, ..., 6}`, every flat of size `5` has complement of size `2` (so at most `1` disjoint flat of size `>= 2`), and flats of size `6, 7` have `0` disjoint flats. Dropping all flats of size `>= 5` leaves only the `91` flats of size `{2, 3, 4}` (`21 + 35 + 35 = 91`), with `Delta >= Delta_{2,3,4} = sum_x s(F(x))`.

2. **3D/4D conflict-space support (`Erdos7K7Assembly.lean`, `Erdos7BitmaskConflict.lean`):**
   Every point `x` with `s(F(x)) < 0` has `C_{3,4}(x) >= 1`, i.e., lies on at least one 3D conflict space `P_e` (`|e| = 3`, `4` free coordinates) or 4D conflict space `Q_f` (`|f| = 4`, `3` free coordinates). Double-counting over all conflict pairs gives:
   ```text
   Delta_{2,3,4} >= sum_e sum_{x in P_e} s(x) / C_{3,4}(x) + sum_f sum_{x in Q_f} s(x) / C_{3,4}(x)
   ```

3. **Trivial bad-point lower bound (`k7_triv_lower_s`):**
   The exact maximum number of disjoint pairs of size-`{2,3,4}` flats in `{0..6}` is `M2_max = 105 + 210 + 105 + 70 + 35 = 525`. Hence every point with `C_{3,4} >= 1` satisfies `s(x) >= -525 >= -525 * C_{3,4}(x)`.

4. **Exact subset checks (`k7_subset4_charging_ok`, `k7_subset3_good_ratio_ok`):**
   - Across all `2^11 = 2,048` subsets of the `11` size-`{2,3,4}` flats inside `{0,1,2,3}`, every subset with `C_{3,4} >= 1` satisfies `s(F) >= 1` (giving 1-axis positivity on every 3D space `P_e`) and `52 * s(F) >= 7 * C_{3,4}(F)` (good-point ratio on every 4D space `Q_f`).
   - Across all `2^4 = 16` subsets inside `{0,1,2}`, every subset with `C_3 >= 1` satisfies `s(F) >= 1` and `2 * s(F) >= C_3(F)` (good-point ratio on every 3D space `P_e`).

5. **3D conflict space `P_e` charging (`k7_3d_space_charging_ge608`):**
   For each fixed subset `S` of the `4` free coordinates outside `e`, the number of flats `F` (size `{2,3,4}`) with `F \ e = S` is `7` (`|S|=1`), `7` (`|S|=2`), `4` (`|S|=3`), `1` (`|S|=4`). For all `q_3, q_4, q_5, q_6 >= 608` (`p_i >= 609`), exact non-negative polynomial expansion proves `ng3d >= 1050 * nb3d`, giving `(1/2) * N_good - 525 * N_bad >= 0`.

6. **4D conflict space `Q_f` charging (`k7_4d_space_charging_ge163843`):**
   For each fixed subset `S` of the `3` free coordinates outside `f`, the number of flats `F` (size `{2,3,4}`) with `F \ f = S` is `14` (`|S|=1`), `11` (`|S|=2`), `5` (`|S|=3`). For all `q_4, q_5, q_6 >= 163,843` (`p_i >= 163,844`), exact non-negative polynomial expansion proves `ng4d >= 3900 * nb4d`, giving `(7/52) * N_good - 525 * N_bad >= 0`.

## Honest Scope Note

`Erdos7K7Exact.lean` formally proves all `6` charging pillars in core Lean 4 (`v4.37.1`, strictly subsets of `[propext, Classical.choice, Quot.sound]`). Together with `Erdos7CyclicK.lean`, `Erdos7K7Assembly.lean`, and `Erdos7BitmaskConflict.lean`, the 7D CRT bijection, degree-1 peeling of size-`{5,6,7}` flats, and double-counting step are documented above.
