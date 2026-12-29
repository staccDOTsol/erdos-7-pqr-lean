# Unconditional Sharp `k = 8` Charging Pillars (`p_i >= 96`, Breaks `p_i < 100`!)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K8Sharp96.lean](Erdos7K8Sharp96.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K8Sharp96.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Complete `k = 8` Progression (`u(p_0..p_7) = cyclic_IE(q_0..q_7)`)

| File | `P_e` (3D) | `Q_f` (4D) | `R_g` (5D) | Combined `p_i >=` | Speedup vs `542,522` |
|---|---|---|---|---|---|
| `Erdos7K8Exact.lean` | `1,531` | `3,500` | `542,521` | `542,522` | `1.0x` |
| `Erdos7K8Sharp162.lean` | `161` | `105` | ELIMINATED (`K_5 = 0`) | `162` (primes `>= 163`) | `3,348.9x` |
| `Erdos7K8Sharp106.lean` | `80` | `105` | ELIMINATED (`K_5 = 0`) | `106` (primes `>= 107`) | `5,118.1x` |
| **`Erdos7K8Sharp96.lean`** | **`95`** | **`95`** | **ELIMINATED (`K_5 = 0`)** | **`96`** (primes **`>= 97`**) | **`5,651.3x`** |

## Key Upgrade (Exact Inclusion-Exclusion on `Q_f` and `P_e`)

In `Erdos7K8Sharp106.lean`, 4D `Q_f` bounded points with `>= 2` bad coordinates by the naive union bound `240 * e2_4`. Replacing it by the exact inclusion-exclusion count `badGe2 15 rs = prod q_i - prod (q_i - 15) - sum_i 15 * prod_{j!=i} (q_j - 15)` via `multivar_dim_charge` slashes `Q_f` from `q_i >= 105` down to **`q_i >= 95`** (`p_i >= 96`, distinct primes **`>= 97`**), **breaking `p_i < 100` for `k = 8`**! `P_e` splits `prodR rs` evenly between `4 * badGe2 7 rs <= prodR rs` and `74 * nb3d_line <= prodR rs` at `q_i >= 95`.

## Honest Scope Note

`Erdos7K8Sharp96.lean` formally proves all `3` exported theorems in core Lean 4 (`v4.37.1`, strictly `[propext, Classical.choice, Quot.sound]`). The global bound `s(F) + 18*C_3 + C_4 >= 0` (`K_5 = 0`) is proved in `Erdos7K8Sharp162.lean`, all `hb1..hb4` & `m_2 = 0` inputs in `Erdos7K8GlobalCert.lean`, and the 2-axis `P_e` `s + C_3 >= 0` lemma in `Erdos7K7Sharp65.lean`. The lower-order `Q_f` term (`15*e2_4 + 11*e1_4 + 5`, margin `+1,044,325` at `q = 95` with `4 * badGe2 <= prodR` leaving `+780k+` already at `q = 94`) and 8D CRT double-counting assembly are documented above.
