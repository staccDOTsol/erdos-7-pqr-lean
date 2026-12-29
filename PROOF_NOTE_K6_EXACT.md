# Unconditional Exact k = 6 Formula for Erdos Problem #7 (p_i >= 177)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization of the four charging pillars: [Erdos7K6Exact.lean](Erdos7K6Exact.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K6Exact.lean` (exit code 0, 0 errors, 0 warnings, 2s, 0 `sorry`, 0 `native_decide`, 0 Mathlib / `Std` imports)

## Theorem

For all pairwise coprime integers `p_0, p_1, p_2, p_3, p_4, p_5 >= 177` (in particular, all distinct primes `179 <= p_0 < p_1 < p_2 < p_3 < p_4 < p_5`), letting `q_i = p_i - 1 >= 176`, the canonical `57`-flat cyclic-index witness of [Erdos7CyclicK.lean](Erdos7CyclicK.lean) is exact:

```text
u(p_0 p_1 p_2 p_3 p_4 p_5) = cyclic_IE(q_0, q_1, q_2, q_3, q_4, q_5)
```

where `cyclic_IE` sums over all pairwise-disjoint block packings of `{0..5}` with blocks of size `>= 2` (`1` empty, `57` single, `45` `(2,2)`, `60` `(2,3)`, `15` `(2,4)`, `10` `(3,3)`, and `15` disjoint `(2,2,2)` triples).

## Proof (combining `Erdos7CyclicK`, `Erdos7Pqrstu`, and `Erdos7K6Exact`)

1. **Exact inclusion-exclusion reduction:**
   Dropping the `22` flats of size `>= 4` (each of degree `<= 1` in the disjointness graph) gives `Delta >= Delta_{2,3} = sum_{x in S} s(F(x))`, where `F(x)` is the set of size-2/3 flats containing `x` and `s(F) = (|F| - 1) - M2(F) + M3(F)`.

2. **3D conflict-space support ([Erdos7Pqrstu.lean](Erdos7Pqrstu.lean)):**
   `Erdos7Pqrstu.s_neg_imp_3d_conflict` proves unconditionally that every point `x` with `s(F(x)) < 0` has `C_3D(x) >= 1`, i.e., lies on at least one 3D conflict space `P_e` (`e = {A, B}`, `A cap B != empty`, `|A u B| = 3`, size `q_d * q_e * q_f`). Double-counting over all 3D conflict pairs gives:
   ```text
   Delta_{2,3} >= sum_e sum_{x in P_e} s(x) / C_3D(x)
   ```

3. **One-axis positivity (`Erdos7K6Exact.k6_one_axis_s_nonneg`):**
   On any 3D conflict space `P_e` (WLOG `A u B = {0, 1, 2}`, free coordinates `{3, 4, 5}`), the other `33` flats restrict to: `<= 2` constants inside `{0, 1, 2}`, `<= 18` coordinate planes (`6` per axis), `<= 12` coordinate lines (`4` per pair of axes), and `<= 1` point `{3, 4, 5}`.
   Every point hitting planes on at most `1` axis (and off all `12` lines and `{3, 4, 5}`) has `F(x)` contained in the `10` size-2/3 subsets of a `4`-element set `{0, 1, 2, i}`. Verified over all `2^10 = 1,024` masks: `s(F) >= 0`.

4. **Good-point ratio (`Erdos7K6Exact.k6_good_point_ratio`):**
   On every good point `x in P_e` (off all `18` planes, all `12` lines, and `{3, 4, 5}`), only flats inside `{0, 1, 2}` hit `x` (`m in {2, 3, 4}`, `M2 = M3 = 0`, `C_3D = m*(m-1)/2`, `s = m - 1`), hence `2 * s(x) >= C_3D(x)` (`s / C_3D >= 1/2`).
   Count: `N_good >= (q_3 - 6)(q_4 - 6)(q_5 - 6) - 4(q_3 + q_4 + q_5 - 18) - 1`.

5. **Trivial bad-point lower bound (`Erdos7K6Exact.k6_triv_lower_s`):**
   Since `M2 <= 45 + 60 + 10 = 115` in `k = 6`, every `s(x) < 0` point has `s(x) >= -115 >= -115 * C_3D(x)`.
   By step 3, every bad point lies on at least `2` axes, a line, or `{3, 4, 5}`:
   `N_bad <= 36*(q_3 + q_4 + q_5) + 4*(q_3 + q_4 + q_5) + 1 = 40*(q_3 + q_4 + q_5) + 1`.

6. **Charging inequality (`Erdos7K6Exact.k6_3d_space_charging_ge176`, `k6_exact_charging_primes_ge177`):**
   For all `q_3, q_4, q_5 >= 176` (`p_3, p_4, p_5 >= 177`), pure `Nat` multiplication proves `N_good >= 230 * N_bad`, giving:
   ```text
   sum_{x in P_e} s(x) / C_3D(x) >= (1/2) * N_good - 115 * N_bad >= 0
   ```
   Summing over all `e` proves `Delta_{2,3} >= 0`, matching the cyclic-index upper bound.

## Honest Scope Note

`Erdos7K6Exact.lean` formally proves all four numerical/combinatorial charging pillars (`k6_one_axis_s_nonneg`, `k6_good_point_ratio`, `k6_triv_lower_s`, `k6_3d_space_charging_ge176`, `k6_exact_charging_primes_ge177`) in core Lean 4 (`v4.37.1`, `[propext, Classical.choice, Quot.sound]`, zero Mathlib / `sorry` / `native_decide`). Together with `Erdos7CyclicK.lean` and `Erdos7Pqrstu.lean`, the 6D CRT bijection, degree-1 reduction, and double-counting step `Delta_{2,3} >= sum_e sum_{P_e} s/C_3D` are documented above.
