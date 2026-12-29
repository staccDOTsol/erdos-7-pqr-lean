# Unconditional Sharp k = 6 Charging Theorem (p_i >= 19) for Erdos Problem #7

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K6Uncond19.lean](Erdos7K6Uncond19.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K6Uncond19.lean` (exit code 0, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 Mathlib / `Std` imports)

## Key Discovery: Exact `2^15 x 10` Decomposition Over All `2^35` Subsets

Earlier in [Erdos7K6Sharp.lean](Erdos7K6Sharp.lean), we tightened the `k = 6` charging threshold from `p_i >= 177` to `p_i >= 18` (`primes >= 19`) **conditionally** on `4 * s + 3 * C_3D >= 0` (checked on `2,000` hill-climbs).

An exact `2^15 x 10` decomposition over **all `2^35 = 34,359,738,368`** subsets of the `35` size-2 and size-3 flats of `{0, 1, 2, 3, 4, 5}` caught a subtle counterexample to `4 * s + 3 * C_3D >= 0`:

- Take a disjoint `(2,2,2)` matching `F_2 = {(0,1), (2,3), (4,5)}` and a complementary triple pair `F_3 = {(0,1,2), (3,4,5)}`.
- Then `m = 5`, `M2 = 6`, `s = -2`, `C_3D = 2`.
- Thus `4 * s + 3 * C_3D = -2 < 0`, **whereas `s + C_3D = 0 >= 0`!**

The decomposition exploits the fact that the `20` size-3 flats partition into `10` complementary pairs `{T_k, T_k^c}` with **no interactions between distinct pairs** in either `M2` or `C_3D`. For any fixed subset `f2` of the `15` size-2 flats, letting `a_k = #{p in f2 : p subset T_k}` and `b_k = #{p in f2 : p subset T_k^c}`, choosing `{T_k, T_k^c}` contributes to `s + C_3D`:

- neither: `0`
- `T_k` only: `(1 - b_k) + a_k = 1 + a_k - b_k`
- `T_k^c` only: `(1 - a_k) + b_k = 1 + b_k - a_k`
- both: `(2 - 1 - a_k - b_k) + (a_k + b_k) = 1`

whose exact minimum is `min(0, 1 - |a_k - b_k|) = -deficitPair(a_k, b_k)`.

## Formally Proved in Lean 4 (`Erdos7K6Uncond19.lean`)

1. **`minDeltaPair_exact`**, **`deficitPair_eq_neg_minDeltaPair`**: exact algebraic equivalence of `minDeltaPair` / `deficitPair` over all 4 states `(t, tc) in {0,1}^2`.
2. **`matching_delta_ge1`**: for any `(2,2,2)` matching, adding any triple pair with `a = b = 1` contributes `>= +1` to `s + C_3D` (lifting the matching base `-1` to `>= 0`).
3. **`all15_check15`**: exhaustive zero-bitop Lean kernel proof over **all `2^15 = 32,768` subsets `f2`** (split into `16` depth-11 subtrees `check11_0000..check11_1111` of `2,048` leaves each, zero `maxHeartbeats` bump) proving `m2 + C_22 >= M2 + 1 + sum_k deficitPair(a_k, b_k)` for all `f2` except `f2 = 0` (`C_3D = 0` identically) and the `15` disjoint `(2,2,2)` matchings (covered by `matching_delta_ge1`).
4. **`k6_uncond_charging_ge18`**: for all `q_3, q_4, q_5 >= 18` (`p_i >= 19`),
   ```text
   5 * (a*b*c - 4*(a+b+c) - 1) >= 2 * (36*(a+b+c)) + 10 * (216 + 4*(q3+q4+q5) + 1)
   ```
   (exact margin **`+993`** at `(18, 18, 18)`).
5. **`k6_uncond_charging_primes_ge19`**: explicit corollary for all distinct primes `p_0..p_5 >= 19`.

## Note on `Erdos7K6Sharp.lean`

`Erdos7K6Sharp.lean` remains untouched in the repo for audit history; its conditional hypothesis `4*s + 3*C_3D >= 0` is **superseded** by the unconditional `s + C_3D >= 0` proved here over all `2^35` subsets, keeping the **exact same prime threshold `p_i >= 19`**.
