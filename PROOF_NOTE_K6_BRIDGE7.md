# k = 6 Bell(6) Bridge Certificate for Q = 6, 7, 8 (p_i = 7, 8, 9)

- Lean 4 (`v4.37.1`) certificate wrapper: [Erdos7K6Bridge7.lean](Erdos7K6Bridge7.lean) (zero Mathlib, zero `sorry`, zero `native_decide`, `0` axioms)
- Exact zero-float C++17 verifier: [verify_k6_ge6_bell6.cpp](verify_k6_ge6_bell6.cpp) (`2.54s`, `ALL_OK`)
- Author: `@staccoverflow`
- License: MIT

## Summary

Bridges the remaining prime `p_i = 7` (`Q = 6`) and composites `Q = 7, 8` directly into [Erdos7K6Uncond11.lean](Erdos7K6Uncond11.lean) (`Q >= 9`, `p_i >= 10`, all distinct primes `>= 11`).

| `Q` | Orbit | `3D_LB` | `line_UB` | `MARGIN` |
| :---: | :--- | ---: | ---: | ---: |
| `6` | `3pairs` (tightest) | `705,354` | `620,444` | **`+84,910`** |
| `7` | `3pairs` (tightest) | `1,277,234` | `700,436` | **`+576,798`** |
| `8` | `all4` (tightest) | `1,873,428` | `614,912` | **`+1,258,516`** |

All `15/15` `(Q, orbit)` configurations pass with zero floating-point arithmetic (`SCALE = 10000`).

## Honest Scope Note

1. **100% Lean-only (zero C++ dependency):** `Erdos7K6Uncond13.lean` (`p_i >= 13`).
2. **Lean induction + universal `2^35` line bound (`r_after >= -1`):** `Erdos7K6Uncond11.lean` (`Q >= 9`, `p_i >= 10`, distinct primes `>= 11`).
3. **Bridge certificate (`Q = 6, 7, 8`, single-line-pair drops):** `verify_k6_ge6_bell6.cpp` checks single-line-pair drops (`12 * max_line_ub + 20000`) over all `(g_3, g_4) in 0..63^2`, `bl in 1..15`, and all `203` Bell(6) partitions of axis 5 (multi-line-pair intersections are not separately bounded here).
4. **Why `p_i = 5` is separate:** the `k = 6` cyclic-index packing assigns values in `{1, ..., 5}` and therefore requires `p_i >= 6` (`q_i >= 5`), making `p_i = 5` (`q_i = 4`) a genuinely different formula regime (analogous to `u(3*q*r*s)` for `k = 4` and `u(3*q*r*s*t)` for `k = 5`).
