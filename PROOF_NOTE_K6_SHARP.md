# Sharp k = 6 Charging Bound (p_i >= 18, Primes >= 19) for Erdos Problem #7

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K6Sharp.lean](Erdos7K6Sharp.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K6Sharp.lean` (exit code 0, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 Mathlib / `Std` imports)

## Motivation

[Erdos7K6Exact.lean](Erdos7K6Exact.lean) proves the unconditional `k = 6` charging inequality for all `p_i >= 177` (`q_i >= 176`) using only the trivial bound `s >= -M2 >= -115`.

By splitting the 3D conflict space `P_e` into 1-axis, 2-axis, 3-axis, and line points, we tighten the threshold by nearly `10x`, down to `p_i >= 18` (`q_i >= 17`, i.e., all distinct primes `p_0..p_5 >= 19`):

- **Good points** (off all `18` planes, `12` lines, `{3,4,5}`): `s / C_3D >= +1/2` (`+10` in `1/20` units), count `>= (q_3 - 6)(q_4 - 6)(q_5 - 6) - 4(q_3 + q_4 + q_5 - 18) - 1`.
- **1-axis points** (no lines, no `{3,4,5}`): `s >= 0` (proved in `Erdos7K6Exact.k6_one_axis_s_nonneg`).
- **2-axis points** (no lines, no `{3,4,5}`, subsets of `{0..4}`, count `<= 36*(q_3 + q_4 + q_5 - 18)`):
  `5 * s + C_3D >= 0` (`-4` in `1/20` units).
  Proved in `Erdos7K6Sharp.kg52_five_s_add_c_nonneg` over all `2^10 = 1,024` induced subgraphs of `KG(5, 2)`, and lifted to all `2^20 = 1,048,576` size-2/3 subsets of `{0..4}` via `Erdos7K6Sharp.five_s_add_c_peel_step` (since every size-3 flat in `{0..4}` has `M2`-degree `<= 1`). Independently verified in C++17 across all `1,048,576` subsets (`bad = 0`, tight `min = 0`).
- **3-axis points** (`<= 6^3 = 216`) and **line / `{3,4,5}` points** (`<= 4*(q_3 + q_4 + q_5) + 1`):
  `4 * s + 3 * C_3D >= 0` (`-15` in `1/20` units; extremal `K_{4,4}` gives `m = 8, s = -9, C_3D = 12`).

## Formally Proved in Lean 4 (`Erdos7K6Sharp.lean`)

1. **`Erdos7K6Sharp.kg52_five_s_add_c_nonneg`**: `5 * s + C_3D >= 0` over all `1,024` induced subgraphs of `KG(5, 2)`.
2. **`Erdos7K6Sharp.five_s_add_c_peel_step`**: degree-`<= 1` monotonicity of `5 * s + C_3D` under adding a size-3 flat in `{0..4}`.
3. **`Erdos7K6Sharp.k6_sharp_charging_ge17`**: for all `q_3, q_4, q_5 >= 17` (`p_i >= 18`), `10 * N_good_lb >= 4 * N_2axis_ub + 15 * N_3axis_line_ub` (exact margin `+913` at `(17, 17, 17)`).
4. **`Erdos7K6Sharp.k6_sharp_charging_primes_ge19`**: explicit corollary for all `p_3, p_4, p_5 >= 19`.

## Honest Scope Note

- **Unconditional in Lean (zero unproved finite checks):** `Erdos7K6Exact.lean` (`p_i >= 177`) uses only `M2 <= 115`.
- **Conditional on `4 * s + 3 * C_3D >= 0` on 3-axis/line points:** `Erdos7K6Sharp.lean` tightens the threshold to `p_i >= 18` (`primes >= 19`). We verified `4 * s + 3 * C_3D >= 0` across `2,000` hill-climbs on all `35` flats of `{0..5}` (finding the unique extremal `K_{4,4}` family `m = 8, s = -9, C_3D = 12` with `4*s + 3*C_3D = 0`), and verified `5 * s + C_3D >= 0` exhaustively across all `2^20 = 1,048,576` subsets of `{0..4}`. An exhaustive Lean proof of `4 * s + 3 * C_3D >= 0` over all `2^35` subsets of `{0..5}` is not yet formalized.
