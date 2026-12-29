# Unconditional Exact k = 6 Charging Theorem (p_i >= 13, Primes >= 13) for Erdos Problem #7

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K6Uncond13.lean](Erdos7K6Uncond13.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K6Uncond13.lean` (exit code 0, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 Mathlib / `Std` imports)

## Improvement Over `Erdos7K6Uncond17.lean`

Tightens the unconditional `k = 6` exact charging threshold from **`p_i >= 16`** (`primes >= 17`) down to **`p_i >= 13`** (`q_i >= 12`, **all distinct primes `p_0..p_5 >= 13`**) -- a **`13.6x` reduction** from `Erdos7K6Exact.lean` (`p_i >= 177`), leaving only **`{5, 7, 11}`** for `k = 6`.

## Formally Proved Pillars (`Erdos7K6Uncond13.lean`)

1. **`claim_pure_line_s_nonneg`**: pure line points (`m_3 = m_4 = m_5 = 0`, `m_line = 1..4`) always satisfy `s_lb >= 0`.
2. **`claim_line_ax3_orb0..4`**: line `(3,4)` + axis `3` (`m_4 = m_5 = 0`, `m_3 = 1..6`, `m_line = 1..4`) always satisfies `s_lb >= 0`.
3. **`claim_line_ax34_11_all`**: line `(3,4)` + axis `3` (`m_3 = 1`) + axis `4` (`m_4 = 1`, `m_5 = 0`) satisfies `5 * s_lb + C_3D >= 0`.
4. **`claim_3axis_11x_orb0..4`**: 3-axis `(1, 1, 2..6)` satisfies `7 * s_lb + 2 * C_3D >= 0` (`-2/7 >= -9/30`), using all 9 exact same-axis `C_3D` pairs.
5. **`claim_line_ax5_orb0..4`**: self-contained subset DP over all `203` Bell(6) partitions of axis `5` proves every line `(3,4)` contributes total negative charge `sum_grp ceil(30 * max(0, -s_lb) / C_3D) <= 58` (`<= 1.9333`), so all `12` lines plus `{3,4,5}` total at most `12 * 58 + 30 = 726` in `1/30` units (down `3x` from `2,160`).
6. **`base64_ge12_ok`**, **`k6_uncond_charging_ge12_core`**, **`k6_uncond_charging_primes_ge13`**: pure `Nat` proof that for all `q_3, q_4, q_5 >= 12` (`p_i >= 13`), all `b_i <= 3`, and all `a_i >= q_i - 6 + b_i`:
   ```text
   5*(b3*b4*a5 + b3*b5*a4 + b4*b5*a3) + 60*(a3+a4+a5) + ax3Cost(b3,b4,b5) + 741 <= 15*a3*a4*a5
   ```
   (exact worst margin **`+123`** at `(12, 12, 12)`, `b = (0, 0, 0)`).
