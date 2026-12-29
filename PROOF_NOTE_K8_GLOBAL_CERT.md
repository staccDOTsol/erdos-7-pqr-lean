# Formal Certificate for `k = 8` Global-Bound Inputs (`Erdos7K8GlobalCert.lean`)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) certificate: [Erdos7K8GlobalCert.lean](Erdos7K8GlobalCert.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K8GlobalCert.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Closed Inputs for `Erdos7K8Sharp162.lean` (`s(F) + 18*C_3 + C_4 >= 0`, `K_5 = 0`)

1. **`k8_f5_compl3_ok`** (`hb1`, `2^4 = 16` subsets of `{0,1,2}`): `|S| <= 1 + C_3(S)`.
2. **`k8_f4_compl4_m22_ok`** (`hb2`, `2^11 = 2,048` subsets of `{0,1,2,3}`): `|S| <= 1 + C_3(S) + C_4(S) + M_2(2,2)(S)`.
3. **`k8_f3_k5_size2_ok` + `k8_f3_peel_step`** (`hb3`, `2^10 = 1,024` size-2 graphs on `{0..4}` + degree-`<= 1` peeling of size-3 flats): `|S| - 1 - M_2(S) + C_3(S) >= 0` (i.e. `M_2(S) - |S| <= C_3(S) - 1`).
4. **`k8_f2_small_m_le4_ok`** (`hb4`, `m_2 in {1,2,3,4}`): `M_2 - M_3 + M_4 <= m_2 - 1 + 2*C_3`.
5. **`k8_f2_m5_m6_ok`** (`hb4`, `m_2 in {5,6}`): closes the gap between `m_2 <= 4` and `Erdos7K8Sharp162.k8_f2_bound_ge7` (`m_2 >= 7`).
6. **`k8_m2_zero_compl4_ok`** (`m_2 = 0` subcase on `F_4`, `2^11 = 2,048` subsets): `d_3(S) + d_4(S) <= 1 + C_4(S)`.

Together with `Erdos7K8Sharp162.lean` and `Erdos7K8Sharp106.lean`, every single complement and small-`m_2` input of the `k = 8` `p_i >= 106` (`5,118.1x` tighter than `542,522`) bound is now formally certified in standalone zero-Mathlib Lean 4.
