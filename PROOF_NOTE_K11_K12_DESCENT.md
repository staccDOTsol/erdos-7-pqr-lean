# Dimensional-Descent `k = 11` (`>= 488`, `369.8x`) & `k = 12` (`>= 686`, `1,147.1x`)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K11K12Descent.lean](Erdos7K11K12Descent.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K11K12Descent.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Key Structural Discovery

Assigning every disjoint pair `M_2(a, b)` with `a <= b` to `F_b` restricts `F_b` to flats of size `2..min(b, k - b)` inside `compl(x)` of size `k - b`. Therefore every intersecting pair `(A, B)` inside `compl(x)` satisfies:
`|A cup B| <= min(k - b, 2 * min(b, k - b) - 1) <= 2 * k / 3`!

This eliminates `K_8 = 0` for `k = 11` and **both `K_8 = K_9 = 0` for `k = 12`** (`k11_exact_K_coeffs`, `k12_exact_K_coeffs`):
- `k = 11`: `K_3 = 224, K_4 = 100, K_5 = 43, K_6 = 7, K_7 = 2, K_8 = 0`
- `k = 12`: `K_3 = 472, K_4 = 220, K_5 = 100, K_6 = 23, K_7 = 7, K_8 = K_9 = 0`

## Exact Dimensional-Descent Thresholds (`descent_esym_charge`)

| `k` | `3D` | `4D` | `5D` | `6D` | `7D` | `>= 8D` | Combined `p_i >=` | vs `Erdos7AllKExplicitCk` |
|---|---|---|---|---|---|---|---|---|
| `11` | `55` | `105` | `200` | `297` | `487` | ELIM (`K_8=0`) | **`488`** (primes **`>= 491`**) | **`369.8x` tighter** (`180,481 -> 488`) |
| `12` | `62` | `122` | `243` | `379` | `685` | ELIM (`K_8=K_9=0`) | **`686`** (primes **`>= 691`**) | **`1,147.1x` tighter** (`786,945 -> 686`) |

## Honest Scope Note

`Erdos7K11K12Descent.lean` formally proves `descent_esym_charge`, `k11_exact_K_coeffs`, `k12_exact_K_coeffs`, all ten individual per-dimension theorems (`k11_3d_ge55..k11_7d_ge487`, `k12_3d_ge62..k12_7d_ge685`), and both combined theorems (`k11_descent_primes_ge488`, `k12_descent_primes_ge686`) in core Lean 4 (`v4.37.1`, `k11_exact_K_coeffs` and `k12_exact_K_coeffs` = `0` axioms, remaining strictly `[propext, Classical.choice, Quot.sound]`). The complement-bound derivation of `Kexact` and 11D/12D CRT double-counting assembly follow `PROOF_NOTE_K9_DESCENT114.md`.
