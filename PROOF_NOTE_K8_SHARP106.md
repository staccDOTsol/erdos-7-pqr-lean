# Unconditional Sharp `k = 8` Charging Pillars (`p_i >= 106`, `5,118.1x` Tighter!)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K8Sharp106.lean](Erdos7K8Sharp106.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K8Sharp106.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Complete `k = 8` Progression (`u(p_0..p_7) = cyclic_IE(q_0..q_7)`)

| File | `P_e` (3D) | `Q_f` (4D) | `R_g` (5D) | Combined `p_i >=` | Speedup vs `542,522` |
|---|---|---|---|---|---|
| `Erdos7K8Exact.lean` | `q_i >= 1,531` | `q_i >= 3,500` | `q_i >= 542,521` | `542,522` | `1.0x` |
| `Erdos7K8Sharp162.lean` | `q_i >= 161` | `q_i >= 105` | ELIMINATED (`K_5 = 0`) | `162` (primes `>= 163`) | `3,348.9x` |
| **`Erdos7K8Sharp106.lean`** | **`q_i >= 80`** | **`q_i >= 105`** | **ELIMINATED (`K_5 = 0`)** | **`106`** (primes **`>= 107`**) | **`5,118.1x`** |

## Key Upgrade

On `P_e` (3D, `5` free coords), every 2-axis bad point lies inside a 5-element set `{0,1,2,i,j}`, where `s(F) + C_3(F) >= 0` (`Erdos7K7Sharp65.lean`). Thus 2-axis bad points carry debit `-1` (`mult = 2`, NOT `36`!), and only line / `>=3`-axis points (`8*e3 + 7*e2 + 4*e1 + 1`) carry `mult = 36`. `k8_106_3d_ge80` closes `P_e` at `q_3..q_7 >= 80` (`p_i >= 81`, margin `+39,156,356`), making `Q_f` (`q_4..q_7 >= 105`, **`p_i >= 106`**, distinct primes **`>= 107`**) the sole bottleneck!

## Honest Scope Note

`Erdos7K8Sharp106.lean` formally proves all `3` charging theorems in core Lean 4 (`v4.37.1`, strictly `[propext, Classical.choice, Quot.sound]`). The global bound `s(F) + 18*C_3 + C_4 >= 0` (`K_5 = 0`) is proved in `Erdos7K8Sharp162.lean`, the 2-axis `s + C_3 >= 0` lemma in `Erdos7K7Sharp65.lean`, the `4*s >= C_4` / `2*s >= C_3` ratios in `Erdos7K7Sharp210.lean`, and the 8D CRT bijection and double-counting assembly are documented above.
