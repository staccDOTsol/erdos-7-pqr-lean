# Formal Certificate for `k = 9` Global Inputs (`Erdos7K9GlobalCert.lean`)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K9GlobalCert.lean](Erdos7K9GlobalCert.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K9GlobalCert.lean` (`RC=0`, `0` errors, `0` warnings, zero `sorry`, zero `native_decide`, zero C++17, zero Mathlib imports).

## Certified Theorems (`9/9` strictly subsets of `[propext, Classical.choice, Quot.sound]`)

1. `k9_f6_compl3_ok` (`2^4 = 16` subsets of `{0, 1, 2}`): `d_2(S) + d_3(S) <= 1 + C_3(S)` (`[propext, Classical.choice]`).
2. `k9_f5_compl4_m22_ok` (`2^11 = 2,048` subsets of `{0, 1, 2, 3}`): `d_2(S) + d_3(S) + d_4(S) <= 1 + C_3(S) + C_4(S) + M_2(2, 2)(S)` (`[propext, Classical.choice]`).
3. `k9_f4_k5_size2_ok` (`2^10 = 1,024` size-2 graphs on `{0..4}`): `|S| - M_2(S) <= 1 + C_3(S)` (`[propext, Classical.choice]`), plus `k9_f4_size3_peel_step` (`deg <= 1`) and `k9_f4_size4_step` (`deg = 0`, union with any flat in `{0..4}` has size 4 or 5 -> `+1` to `C_4 + C_5`, std-3).
4. `k9_f3_cs6` + `k9_f3_size2_ge4_ok` (6-variable Cauchy-Schwarz on `compl(x)` of size 6): `M_2(2, 2) <= m_2 - 1 + 2 * C_3(2, 2)` for all `m_2 >= 4` (std-3), plus `k9_f3_size2_le3_ok` for `m_2 in {1, 2, 3}` (std-3).
5. `k9_f2_small_m_le6_ok`: small cases `m_2 in {1..6}` on 9 vertices, complementing `Erdos7K9Sharp.k9_f2_bound_ge7` (std-3).

## Honest Scope Note

All `9` theorems compile in core Lean 4 (`v4.37.1`) with zero `sorry`, zero `native_decide`, zero C++17, and zero Mathlib imports. Exact `size-3` flat pairing in `F_3`, the `m_2 = 0` no-conflict base, and the 9D CRT double-counting assembly remain documented in `PROOF_NOTE_K9_SHARP.md`.
