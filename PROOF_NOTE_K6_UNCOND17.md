# Unconditional Exact k = 6 Charging Theorem (p_i >= 16, Primes >= 17) for Erdos Problem #7

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K6Uncond17.lean](Erdos7K6Uncond17.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K6Uncond17.lean` (exit code 0, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 Mathlib / `Std` imports)

## Improvement Over `Erdos7K6Uncond19.lean`

Tightens the unconditional `k = 6` exact charging threshold from **`p_i >= 19`** (`q_i >= 18`) down to **`p_i >= 16`** (`q_i >= 15`, i.e., **all distinct primes `p_0..p_5 >= 17`**) with exact worst margin **`+1,494`** at `(q_3, q_4, q_5) = (15, 15, 15)` (and **`+5,019`** at `(16, 16, 16)` / `p_i = 17`).

## Key Idea: Axis Multiplicity Tradeoff `2 * b_i + d_i <= 6`

On any 3D conflict space `P_e` (WLOG `e subset {0, 1, 2}`, free coordinates `{3, 4, 5}`), each axis `i in {3, 4, 5}` has `6` coordinate planes. Partition the occupied values on axis `i` into:

- `b_i`: values hitting `>= 2` planes (`m_i >= 2`),
- `d_i`: values hitting exactly `1` plane (`m_i = 1`),
- `a_i = q_i - b_i - d_i`: free values (`m_i = 0`).

Since `2 * b_i + d_i <= 6`, we have `b_i <= 3`, `d_i <= 6 - 2 * b_i`, `b_i + d_i <= 6 - b_i`, and `a_i >= q_i - 6 + b_i`.

## Formally Proved Pillars (`Erdos7K6Uncond17.lean`)

1. **`claim1_two_axis_m1_s_nonneg`** (all `11 * 6 * 63 = 4,158` cases): every 2-axis point with `min(m_i, m_j) = 1` satisfies `s_lb >= 0`.
2. **`claim2_orbit0..claim2_orbit4`** (all `5` `S_3`-orbit representatives of `F_0`, `5 * 57 * 57 = 16,245` cases): every 2-axis point with `m_i >= 2` and `m_j >= 2` satisfies `6 * s_lb + C_3D >= 0` (`s_lb / C_3D >= -1/6`, `-5` in `1/30` units).
3. **`claim3_three_axis_111`** (all `11 * 6 * 6 * 6 = 2,376` cases): every 3-axis point with `(m_3, m_4, m_5) = (1, 1, 1)` satisfies `5 * s_lb + C_3D >= 0` (`s_lb / C_3D >= -1/5`, `-6` in `1/30` units).
4. **Remaining 3-axis points (some `m_i >= 2`) and lines / `{3, 4, 5}`:** satisfy `s_lb + C_3D >= 0` (`-30` in `1/30` units, proved unconditionally over all `2^35` subsets in [Erdos7K6Uncond19.lean](Erdos7K6Uncond19.lean)).
5. **`base64_ge15_ok`**, **`k6_uncond_charging_ge15_core`**, **`k6_uncond_charging_primes_ge17`**: pure `Nat` proof that for all `q_3, q_4, q_5 >= 15` (`p_i >= 16`, distinct primes `>= 17`), all `b_i <= 3`, all `d_i <= 6 - 2 * b_i`, and all `a_i >= q_i - 6 + b_i`:
   ```text
   15 * good >= 5 * ax2 + 6 * ax3_111 + 30 * (ax3_rest + lines)
   ```
   (margin **`+1,494`** at `(15, 15, 15)`, **`+5,019`** at `(16, 16, 16)`).
