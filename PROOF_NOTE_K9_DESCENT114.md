# Dimensional-Descent `k = 9` Charging Pillars (`p_i >= 114`, `139.7x` Tighter!)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K9Descent114.lean](Erdos7K9Descent114.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K9Descent114.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Complete `k = 9` Progression (`u(p_0..p_8) = cyclic_IE(q_0..q_8)`)

| Approach | `P_e` (3D) | `Q_f` (4D) | `R_g` (5D) | `S_h` (6D) | Combined `p_i >=` | vs naive `15,927` |
|---|---|---|---|---|---|---|
| Naive `M2_max = 7,035` | - | - | - | `15,926` | `15,927` | `1.0x` |
| `Erdos7K9Sharp.lean` | `269` | `468` | `649` | ELIM (`K_6=0`) | `650` (primes `>= 653`) | `24.5x` |
| **`Erdos7K9Descent114.lean`** | **`40`** | **`71`** | **`113`** | **ELIM (`K_6=0`)** | **`114`** (primes **`>= 127`**) | **`139.7x`** |

## Key Breakthrough (Dimensional-Descent Charging)

Any bad point in an `r`-dimensional conflict space with exactly `t` bad coordinates lies inside an `(r + t)`-element subset of `{0..8}`, so the **lower-dimensional** global bound applies instead of `k = 9`'s worst-case `(K_3, K_4, K_5, K_6) = (45, 17, 6, 0)` (`k9_exact_K_coeffs`, tightening `C(5,3)=10` and `C(4,3)=4` from `Erdos7K9Sharp.lean`):
1. **5D `R_g` (`4` free, `b = 31`):** `t <= 2` lies in `k <= 7` (`K_5 = 0`, `Erdos7K7Sharp210`), `t = 3` lies in `k = 8` (`K_5 = 0`, `Erdos7K8Sharp162`), so **only `t = 4` (`31^4 = 923,521` constant points)** carries `mult = 48` -> **`q_5..q_8 >= 113` (`p_i >= 114`)**!
2. **4D `Q_f` (`5` free, `b = 15`):** `t <= 2` lies in `k <= 6` (`K_4 = 0`, `Erdos7Pqrstu`), `t = 3, 4` lie in `k = 7, 8` (`K_4 = 1`, `mult = 4`), `t = 5` (`15^5` constant points) carries `mult = 68` -> **`q_4..q_8 >= 71` (`p_i >= 72`, margin `+19,034,276`)**!
3. **3D `P_e` (`6` free, `b = 7`):** `t = 3..6` carry `mult = 2, 14, 36, 90` (`k = 6, 7, 8, 9`) -> **`q_3..q_8 >= 40` (`p_i >= 41`, margin `+118,938,933`)**!

## Honest Scope Note

`Erdos7K9Descent114.lean` formally proves all `6` exported theorems in core Lean 4 (`v4.37.1`, `k9_exact_K_coeffs` = `0` axioms, remaining `5/6` strictly `[propext, Classical.choice, Quot.sound]`). The lower-dimensional `K_r` bounds come from `Erdos7Pqrstu.lean`, `Erdos7K6Uncond19.lean`, `Erdos7K7Sharp210.lean`, `Erdos7K8Sharp162.lean`, and `Erdos7K9Sharp.lean` (with complement inputs certified in `Erdos7K8GlobalCert.lean` and `Erdos7K9GlobalCert.lean`); the 9D CRT double-counting assembly is documented above.
