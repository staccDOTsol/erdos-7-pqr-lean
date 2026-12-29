# Exact 5-Factor Formula for Erdos Problem #7 (p_i >= 5)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization of the core Petersen-graph charging and conflict-plane positivity theorem: [Erdos7Pqrst.lean](Erdos7Pqrst.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7Pqrst.lean` (exit code 0, 0 errors, 0 warnings, 13s, 0 `sorry`, 0 `native_decide`, 0 Mathlib / `Std` imports)

## Exact Formula

For all pairwise coprime integers `p_0, p_1, p_2, p_3, p_4 >= 5` (in particular, all distinct primes `5 <= p_0 < p_1 < p_2 < p_3 < p_4`), let `q_i = p_i - 1 >= 4`. Then:

```text
u(p_0 p_1 p_2 p_3 p_4) =
  prod(q_i) - sum_{|B| >= 2} prod_{l notin B}(q_l) + 3 * sum(q_i) + 10
```

Sample exact values (matching the Cyclic-Index upper bound of [Erdos7CyclicK.lean](Erdos7CyclicK.lean)):

- `(5, 5, 5, 5, 5)`: `273` (verified by brute force on all `4^5 = 1024` points)
- `(5, 5, 7, 11, 13)`: `7925`
- `(5, 7, 11, 13, 17)`: `37757`
- `(7, 11, 13, 17, 19)`: `188649`

## Proof Architecture

1. **Exact point-multiplicity identity (5D CRT box):**
   Every valid covering assigns one coordinate value `c_{B, i} in {1, ..., q_i}` to each `i in B`, for each of the `26` subsets `B subseteq {0..4}` with `|B| >= 2`.
   - Every disjoint `(2, 2)` pair (`15` pairs, `3` per omitted coordinate `e`) always intersects in a 1D line of size `q_e`, contributing `3 * sum(q_i)`.
   - Every disjoint `(2, 3)` pair (`10` pairs) always intersects in `1` point, contributing `10`.
   - No `3` blocks of size `>= 2` are pairwise disjoint (`2 + 2 + 2 = 6 > 5`).
   Hence:
   `|U| = prod(q_i) - sum_{|B| >= 2} prod_{l notin B}(q_l) + 3 * sum(q_i) + 10 + Delta`,
   where `Delta = sum_{x in S} (max(0, m(x) - 1) - M(x))`, `m(x)` is the number of flats containing `x`, and `M(x)` is the number of disjoint pairs of flats both containing `x`.

2. **Degree-1 reduction (3 lines):**
   In the disjointness graph `G(x)` on flats containing `x`:
   - Every size-5 or size-4 flat has degree `0`.
   - Every size-3 flat `{a, b, c}` is disjoint from at most `1` other flat (its complement `{d, e}`), so has degree `<= 1`.
   Deleting a vertex of degree `<= 1` never decreases `M - (|F| - 1)`. Dropping all `16` flats of size `>= 3` gives `Delta >= Delta_2`, where `Delta_2 = sum_{x in S} (max(0, m_2(x) - 1) - M_2(x))` depends **only** on the `10` size-2 flats as induced subgraphs of the Petersen graph `KG(5, 2)`.

3. **Pure-integer conflict-plane charging (Lean `Erdos7Pqrst.petersen_g_bound`):**
   Define `C(x) = C(m_2(x), 2) - M_2(x)` (the number of conflicting pairs of size-2 flats containing `x`, i.e., pairs `{a, b}, {a, c}` agreeing on their shared coordinate `a`), `s(x) = m_2(x) - 1 - M_2(x)`, and:
   ```text
   g(m, M) =  5  if m = 2, C = 1
           =  3  if m = 3, C = 3
           =  2  if m = 3, C = 2
           = -1  if m - 1 < M
           =  0  otherwise
   ```
   Verified over all `2^10 = 1024` induced subgraphs of `KG(5, 2)`:
   - If `C = 0`, then `s = 0`.
   - If `C > 0`, then `5 * s >= g(m, M) * C`.
   Double-counting over all conflict pairs `e = {{a, b}, {a, c}}` with conflict plane `P_e` (`|P_e| = q_d * q_e`) gives `5 * Delta_2 >= sum_e sum_{x in P_e} g(x)`.

4. **Two-line pigeonhole plane bound (Lean `Erdos7Pqrst.plane_neg_imp_shape`, `Erdos7Pqrst.plane_sum_g_nonneg`):**
   On any conflict plane `P_e` with `q_d, q_e >= 4`, the remaining `8` size-2 flats are: `{b, c}` (all or none of `P_e`), `3` vertical lines `{a, d}, {b, d}, {c, d}`, `3` horizontal lines `{a, e}, {b, e}, {c, e}`, and `1` point `{d, e}`.
   - Off-line points have `g >= 0`, and `g >= 3` whenever they also miss `{d, e}`.
   - Over all `2^8 = 256` local point configurations, `s < 0` implies `(k_v >= 2 /\ k_h >= 2) \/ has_de`.
   - If all `3` vertical flats hit distinct values and all `3` horizontal flats hit distinct values, then `k_v <= 1` everywhere, so at most `1` point (`{d, e}`) can have `g = -1`. If `{d, e}` is off-line, then all points have `g >= 0`; otherwise an off-line point gives `>= 3`, so `sum g >= 3 - 1 = 2 >= 0`.
   - Otherwise, some axis has at most `2` hit lines, giving at least `2` off-line points on a single unhit line, at least `1` of which misses `{d, e}` and contributes `>= 3`. By pigeonhole (`2 + 2 = 4 > 3`), at most `1` vertical coordinate has `k_v >= 2` and at most `1` horizontal coordinate has `k_h >= 2`, so at most `2` points total can have `g = -1` (one from `k_v >= 2 /\ k_h >= 2`, one from `{d, e}`). Hence `sum g >= 3 - 2 = 1 >= 0`.

   Therefore `Delta_2 >= 0`, so `Delta >= 0`.

5. **Matching upper bound:**
   The canonical cyclic-index flat packing of [Erdos7CyclicK.lean](Erdos7CyclicK.lean) fits in `{1, ..., 4}^5 subseteq prod {1, ..., q_i}` for all `p_i >= 5` and has zero non-disjoint intersections, attaining `Delta = 0`.

## Honest Scope Note

`Erdos7Pqrst.lean` formally proves all three core combinatorial pillars in core Lean 4 (`v4.37.1`, `[propext, Classical.choice, Quot.sound]`, zero Mathlib / `sorry` / `native_decide`):
- `Erdos7Pqrst.petersen_g_bound` (all `1024` induced subgraphs of `KG(5, 2)`)
- `Erdos7Pqrst.plane_neg_imp_shape` (all `256` local conflict-plane point shapes)
- `Erdos7Pqrst.plane_sum_g_nonneg` (all `q_3, q_4 >= 4` and all `8`-flat plane configurations)

The 5D CRT bijection, the `25`-pair disjoint baseline identity, the 3-line degree-1 reduction, and the double-counting sum `5 * Delta_2 >= sum_e sum_{x in P_e} g(x)` are documented above and match [Erdos7CyclicK.lean](Erdos7CyclicK.lean).
