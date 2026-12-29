# Dimensional-Descent `k = 10` Charging Pillars (`p_i >= 214`, `383.4x` Tighter!)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K10Descent214.lean](Erdos7K10Descent214.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K10Descent214.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Complete `k = 10` Progression (`u(p_0..p_9) = cyclic_IE(q_0..q_9)`)

| File | `P_e` (3D) | `Q_f` (4D) | `R_g` (5D) | `S_h` (6D) | `T_j` (7D) | Combined `p_i >=` | vs uniform `82,049` |
|---|---|---|---|---|---|---|---|
| `Erdos7AllKExplicitCk.lean` | `81,920` | `81,920` | `81,920` | `81,920` | ELIM (`K_7=0`) | `82,049` | `1.0x` |
| `Erdos7AllKAsymptotic.lean` | `474` | `787` | `1,190` | `957` | ELIM (`K_7=0`) | `1,191` | `68.9x` |
| **`Erdos7K10Descent214.lean`** | **`47`** | **`88`** | **`158`** | **`213`** | **ELIM (`K_7=0`)** | **`214`** (primes **`>= 223`**) | **`383.4x`** |

## Key Breakthrough (Dimensional-Descent Charging)

Exact `k = 10` binomials (`k10_exact_K_coeffs`) give `(K_3, K_4, K_5, K_6, K_7) = (103, 43, 17, 2, 0)`. Assigning each bad point with `t` bad coordinates to the `(r + t)`-element sub-instance (`k <= 9`) slashes every conflict space dramatically:
- **6D `S_h` (`4` free, `b = 63`):** `t <= 3` has `K_6 = 0` (`k <= 9`); only `t = 4` (`63^4` constant points) carries `mult = 32` -> **`q_6..q_9 >= 213` (`p_i >= 214`)**!
- **5D `R_g` (`5` free, `b = 31`):** `t <= 3` has `K_5 = 0`, `t = 4` has `mult = 48`, `t = 5` has `mult = 136` -> **`q_5..q_9 >= 158` (`p_i >= 159`)**!
- **4D `Q_f` (`6` free, `b = 15`):** `t = 3..6` carry `mult = 4, 4, 68, 172` -> **`q_4..q_9 >= 88` (`p_i >= 89`)**!
- **3D `P_e` (`7` free, `b = 7`):** `t = 3..7` carry `mult = 2, 14, 36, 90, 206` -> **`q_3..q_9 >= 47` (`p_i >= 48`)**!

## Honest Scope Note

`Erdos7K10Descent214.lean` formally proves all `6` exported theorems in core Lean 4 (`v4.37.1`, `k10_exact_K_coeffs` = `0` axioms, remaining `5/6` strictly `[propext, Classical.choice, Quot.sound]`). Lower-dimensional `K_r` bounds come from `Erdos7Pqrstu.lean`, `Erdos7K6Uncond19.lean`, `Erdos7K7Sharp210.lean`, `Erdos7K8Sharp162.lean`, `Erdos7K9Sharp.lean`, and `Erdos7K9Descent114.lean`; the `k = 10` complement-bound derivation of `(103, 43, 17, 2, 0)` and 10D CRT double-counting assembly are documented above.
