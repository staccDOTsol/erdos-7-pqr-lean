# Explicit Universal All-`k >= 6` Charging Bound (`Q_0(k) <= k * 2^(3k/2 - 1)`)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7AllKExplicitCk.lean](Erdos7AllKExplicitCk.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7AllKExplicitCk.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Main Theorem (`all_k_explicit_Ck_charge`)

For **every** dimension `k >= 6`, **every** conflict-space rank `3 <= r <= k - 3`, and **every** shifted coordinate list `rs` with `|rs| = k - r` and `r_i = q_i - (2^r - 1) >= R(k) = k * 2^(3*k/2 - 2)`:
- `K_r(k) = 2^(k - r) + (if r = 3 then k else 0)`
- `M(k, r) = 2^(r - 2) * K_r(k) <= 2^(k - 1)`
- **`M(k, r) * badGe2 (2^r - 1) rs <= prodR rs`**, uniformly with zero casework and zero `decide`!
- **`all_k_uniform_Q0_le`**: `Q_0(k) = R(k) + 2^(k - 3) <= k * 2^(3 * k / 2 - 1)` for all `k >= 6`.

| `k` | `R(k)` | `Q_0(k)` | Prime threshold `p_i >=` | Note |
|---|---|---|---|---|
| `6` | `768` | `776` | `777` | uniform bound (`13` is sharpest Lean-only) |
| `7` | `1,792` | `1,808` | `1,809` | uniform bound (`65` is sharpest) |
| `8` | `8,192` | `8,224` | `8,225` | uniform bound (`106` is sharpest) |
| `9` | `18,432` | `18,496` | `18,497` | uniform bound (`650` is sharpest) |
| `10` | `81,920` | `82,048` | `82,049` | uniform bound (`1,191` is sharpest) |
| `11` | `180,224` | `180,480` | **`180,481`** | **new `k11_explicit_charge` corollary!** |
| `12` | `786,432` | `786,944` | **`786,945`** | **new `k12_explicit_charge` corollary!** |

## Honest Scope Note

`Erdos7AllKExplicitCk.lean` formally proves all `6` exported theorems in core Lean 4 (`v4.37.1`, strictly `[propext, Classical.choice, Quot.sound]`). It is 100% self-contained and unconditional for all `k >= 6, 3 <= r <= k - 3, |rs| = k - r`. Connecting `K_r(k) = 2^(k - r) + [r=3]*k` to the global Euler-characteristic conflict bound `s(F) + sum K_r * C_r >= 0` uses the same `M_2(a, b) -> F_b` assignment and `k`-dimensional CRT double-counting assembly documented in `PROOF_NOTE_K9_SHARP.md`.
