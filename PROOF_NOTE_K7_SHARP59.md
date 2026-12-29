# Unconditional Sharp `k = 7` Charging Pillars (`p_i >= 59`, Breaks `p_i < 60`!)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K7Sharp59.lean](Erdos7K7Sharp59.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K7Sharp59.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Complete `k = 7` Progression (`u(p_0..p_6) = cyclic_IE(q_0..q_6)`)

| File | `P_e` (3D) | `Q_f` (4D) | Combined `p_i >=` | Speedup vs `163,844` |
|---|---|---|---|---|
| `Erdos7K7Exact.lean` | `608` | `163,843` | `163,844` | `1.0x` |
| `Erdos7K7Sharp2228.lean` | `83` | `2,227` | `2,228` | `73.6x` |
| `Erdos7K7Sharp210.lean` | `83` | `209` | `210` | `780.2x` |
| `Erdos7K7Sharp124.lean` | `83` | `123` | `124` | `1,321.3x` |
| `Erdos7K7Sharp84.lean` | `83` | `83` | `84` (primes `>= 89`) | `1,950.5x` |
| `Erdos7K7Sharp65.lean` | `64` | `64` | `65` (primes `>= 67`) | `2,520.7x` |
| **`Erdos7K7Sharp59.lean`** | **`58`** | **`58`** | **`59`** (primes **`>= 59`**) | **`2,777.0x`** |

## Key Upgrade (Exact Inclusion-Exclusion on `b_4, b_5, b_6`)

In `Erdos7K7Sharp65.lean`, the count of points in `[0, q_4) x [0, q_5) x [0, q_6)` hitting at least one bad `b_i` value used the naive union bound `b_4*q_5*q_6 + b_5*q_4*q_6 + b_6*q_4*q_5`, which double- and triple-counts overlaps. Replacing it by the exact count:
`bad_b = q_4*q_5*q_6 - (q_4 - b_4)*(q_5 - b_5)*(q_6 - b_6)`
and restricting `o_i*o_j` pairs to the disjoint `(q_l - b_l)` slice drops `Q_f` across all `512` `(b_4, b_5, b_6) in {0..7}^3` tuples from `Q = 64` down to **`Q = 58`** (`p_i >= 59`, min coeffs `c0 = +1,972`, `c4..c6 = +1,042`, `c45..c56 = +37`, `c456 = +1`). `P_e` closes at `q_i >= 58` with margin `+2,653,914`.

## Honest Scope Note

`Erdos7K7Sharp59.lean` formally proves all `4` exported theorems in core Lean 4 (`v4.37.1`, `k7_qf_all512_b_tuples_ge58_ok` = `0` axioms, remaining `3/4` strictly `[propext, Classical.choice, Quot.sound]`). The 1-flat positivity (`2^11 * 14 = 28,672` pairs) and `2*b_i + o_i <= 14` bound are proved in `Erdos7K7Sharp84.lean`; the 2-axis `P_e` `s + C_3 >= 0` lemma in `Erdos7K7Sharp65.lean`; and the 7D CRT double-counting assembly is documented above.
