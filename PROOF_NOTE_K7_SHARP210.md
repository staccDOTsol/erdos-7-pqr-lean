# Unconditional Sharp `k = 7` Weighted Charging Pillars (`p_i >= 210`, `780.2x` Tighter!)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K7Sharp210.lean](Erdos7K7Sharp210.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K7Sharp210.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Progression for `k = 7` (`u(p_0..p_6) = cyclic_IE(q_0..q_6)`)

| File | `P_e` (3D) | `Q_f` (4D) | Combined `p_i >=` | Speedup vs `163,844` |
|---|---|---|---|---|
| `Erdos7K7Exact.lean` | `q_i >= 608` | `q_i >= 163,843` | `163,844` | `1.0x` |
| `Erdos7K7Sharp2228.lean` | `q_i >= 83` | `q_i >= 2,227` | `2,228` | `73.6x` |
| **`Erdos7K7Sharp210.lean`** | **`q_i >= 83`** | **`q_i >= 209`** | **`210`** | **`780.2x`** |

## Key Idea: Weighted Non-Overlapping Charging (`7 * C_3 + 1 * C_4`)

The exact global inequality from `Erdos7K7Sharp2228.lean` actually proves the **asymmetric** bound (`k7_global_s_add_7c3_c4_nonneg`):

```text
s(F) + 7 * C_3(F) + 1 * C_4(F) >= 0
```

with coefficient **`1`** (not `7`) on `C_4`. Assigning separated charges:
- **3D space `P_e`:** `+1/2` per good point (`F(x) subset e`, `C_3 >= 1`, `C_4 = 0`), `-7` per bad point (`k7_210_3d_ge83`: `q_i >= 83`, `p_i >= 84`).
- **4D space `Q_f`:** `+1/4` per good point (`F(x) subset f`, `C_4 >= 1`, via `k7_subset4_c4_ratio_ok`: `4 * s >= C_4` over all `2^11 = 2,048` subsets), `-1` per bad point (`k7_210_4d_ge209`: `q_i >= 209`, **`p_i >= 210`**).

Pointwise non-overlap holds with zero double-counting:
1. Good on `P_e`: `C_4(x) = 0`, unique `e` contains `F(x)`, total charge `(1/2)*C_3(x) <= s(x)`.
2. Good on `Q_f`: unique `f` contains `F(x)`, NOT good on any `P_e` (since `C_4` pairs cannot lie inside any size-3 `e`), every `P_e` containing `x` debits `-7`; total charge `(1/4)*C_4(x) - 7*C_3(x) <= (1/4)*C_4(x) <= s(x)`.
3. Otherwise: total charge `-(7*C_3(x) + C_4(x)) <= s(x)`.

## Honest Scope Note

`Erdos7K7Sharp210.lean` formally proves all `8` weighted charging pillars in core Lean 4 (`v4.37.1`, strictly subsets of `[propext, Classical.choice, Quot.sound]`). The complement-bound inputs (`hb1`, `hb2`, `hb3`) are proved in `Erdos7K7Sharp2228.lean`, and the 7D CRT bijection and double-counting assembly are documented above.
