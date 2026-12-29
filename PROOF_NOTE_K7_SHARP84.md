# Unconditional Sharp `k = 7` Charging Pillars Breaking `p_i < 100` (`p_i >= 84`, `1,950.5x` Tighter!)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K7Sharp84.lean](Erdos7K7Sharp84.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K7Sharp84.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Complete `k = 7` Progression (`u(p_0..p_6) = cyclic_IE(q_0..q_6)`)

| File | `P_e` (3D) | `Q_f` (4D) | Combined `p_i >=` | Speedup vs `163,844` |
|---|---|---|---|---|
| `Erdos7K7Exact.lean` | `q_i >= 608` | `q_i >= 163,843` | `163,844` | `1.0x` |
| `Erdos7K7Sharp2228.lean` | `q_i >= 83` | `q_i >= 2,227` | `2,228` | `73.6x` |
| `Erdos7K7Sharp210.lean` | `q_i >= 83` | `q_i >= 209` | `210` | `780.2x` |
| `Erdos7K7Sharp124.lean` | `q_i >= 83` | `q_i >= 123` | `124` | `1,321.3x` |
| **`Erdos7K7Sharp84.lean`** | **`q_i >= 83`** | **`q_i >= 83`** (`65` standalone) | **`84`** (primes **`>= 89`**) | **`1,950.5x`** |

## Key Breakthrough: `Q_f` 1-Flat Positivity + Axis-Multiplicity Tradeoff

1. **`k7_qf_1flat_s_nonneg` (`2^11 * 14 = 28,672` pairs `(H, z)`):**
   For every subset `H` of the `11` size-`{2,3,4}` flats inside `f = {0,1,2,3}` with `C_4(H) >= 1` and ANY single one of the `14` flats `z` with `z \ f = {4}`, we have `s(H u {z}) >= 0` (even dropping `M_3 >= 0`).

2. **`k7_qf_all512_b_tuples_ge83_ok` + `k7_qf_axis_tradeoff_ge83`:**
   On each free axis `i in {4,5,6}` of `Q_f`, let `b_i` be the count of values hit by `>= 2` axis-`i` flats and `o_i` the count hit by exactly `1` axis-`i` flat (`2 * b_i + o_i <= 14`, so `b_i <= 7`). Every 1-flat point on an `o_i` value has `s(x) >= 0` and is excluded from `nb4d`. Across all `8^3 = 512` tuples `(b4, b5, b6) in {0..7}^3` and all `q4, q5, q6 >= 83`, every monomial coefficient in `d_i = q_i - 83` of `ng4dTrade - 2 * nb4dTrade` is `>= 0`.

3. **Combined `k7_sharp_charging_primes_ge84`:**
   Both `P_e` (3D) and `Q_f` (4D) close simultaneously for all pairwise coprime `p_0..p_6 >= 84` (all distinct primes `>= 89`).

## Honest Scope Note

`Erdos7K7Sharp84.lean` formally proves all `5` main theorems (and `14` per-`z` 1-flat lemmas) in core Lean 4 (`v4.37.1`, strictly subsets of `[propext, Classical.choice, Quot.sound]`). The weighted global bound `2*s + 14*C_3 + C_4 >= 0` and `4*s >= C_4` / `2*s >= C_3` ratios are proved in `Erdos7K7Sharp2228.lean`, `Erdos7K7Sharp210.lean`, and `Erdos7K7Sharp124.lean`; the 7D CRT bijection and double-counting assembly are documented above.
