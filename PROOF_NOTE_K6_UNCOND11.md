# Sharp k = 6 Bell(6) Charging Bound (p_i >= 10, Primes >= 11) for Erdos Problem #7

- Lean 4 (`v4.37.1`) formalization: [Erdos7K6Uncond11.lean](Erdos7K6Uncond11.lean) (zero Mathlib, zero `sorry`, zero `native_decide`)
- Exact zero-float C++17 verifier: [verify_k6_ge9_bell6.cpp](verify_k6_ge9_bell6.cpp) (`13,186,880` configurations, `0.06s`, `ALL_OK`)
- Author: `@staccoverflow`
- License: MIT

## Improvement Over `Erdos7K6Uncond13.lean`

Tightens the `k = 6` charging threshold from **`p_i >= 13`** down to **`p_i >= 10`** (`q_i >= 9`, **all distinct primes `p_0..p_5 >= 11`**) -- a **`17.7x` reduction** from `Erdos7K6Exact.lean` (`p_i >= 177`), leaving only **`{5, 7}`** for `k = 6`.

## Key Idea: Averaging Over All `203` Bell(6) Partitions With `cap1(s/C)`

Instead of charging each axis-plane value individually, average over all `Bell(6) = 203` partitions of the `6` coordinate planes on each axis `{3, 4, 5}`, using the exact zero-float floor-scaled capped ratio:

```text
r(F) = floor(10000 * min(1, (|F| - 1 - M2(F)) / C_3D(F)))
```

Because `r(F) <= 10000` everywhere and every line-hit point satisfies `r_after >= -10000` (proved unconditionally over all `2^35` subsets in [Erdos7K6Uncond19.lean](Erdos7K6Uncond19.lean)), every line point drops the 3D sum by at most `20000`, giving total line+point drop `<= 20000 * (4*(q_3 + q_4 + q_5) + 1)`.

## Certified Bounds at `Q = 9` (`p_i >= 10`, `LINE_UB = 2,180,000`)

| Orbit of `F_0` | `3D_LB` | `MARGIN` | `freeSlice` | `worstRow1D` |
| :--- | ---: | ---: | ---: | ---: |
| `2pairs` | `4,388,872` | `+2,208,872` | `586,662` | `15,353` |
| `pair+tri` | `5,656,782` | `+3,476,782` | `695,380` | `32,220` |
| `3pairs` | `3,170,064` | `+990,064` | `412,987` | `9,612` |
| `2pairs+tri` | `3,767,888` | `+1,587,888` | `464,665` | `20,594` |
| `all4` | `2,787,999` | **`+607,999`** | `345,545` | `13,290` |

## Honest Scope Note

- **100% unconditional in Lean alone (zero C++ dependency):** `Erdos7K6Uncond13.lean` (`p_i >= 13`).
- **Lean induction + exact zero-float C++17 certificate:** `Erdos7K6Uncond11.lean` (`p_i >= 10`, distinct primes `>= 11`) formalizes the exact 3-axis `q`-induction and orbit check in core Lean 4; the 5 base integers at `Q = 9` are exhaustively verified over all `5 * 64 * 203^2 = 13,186,880` configurations with zero floating point arithmetic by `verify_k6_ge9_bell6.cpp` (`0.06s`, `ALL_OK`).
