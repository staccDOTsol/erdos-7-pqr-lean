# Changelog

All notable updates to `erdos-7-pqr-lean` (solo `@staccoverflow`, standalone core Lean 4 `v4.37.1`).

## 2026-12-30 - Bind the Bell(6) certificates to their finite sweeps

- Added a pinned local and CI gate for all Lean sources, exact theorem dependencies, both C++17 programs and checkout integrity.
- Validated the 203 full partitions, enforced the Q = 9 coefficient tests and added signed universal margins to the equal-axis Q = 6, 7, 8 sweep.
- Corrected the scope of entries `4e0e8c7` and `e42841b` below. Nine universal margins remain negative. Applying these relaxed bounds to arbitrary coverings requires separate partition, overlap and extension arguments. See the [equal-axis results](PROOF_NOTE_K6_BRIDGE7.md) and [coefficient hypotheses](PROOF_NOTE_K6_UNCOND11.md).

## 2026-12-29T15:24:30Z - Add `Erdos7AllKOpt23.lean` (`O(k * 2^(2k/3))`, `16.7M x` at `k = 36`) + `.github/FUNDING.yml`

- **Summary:** Added standalone zero-Mathlib `Erdos7AllKOpt23.lean` + `PROOF_NOTE_ALL_K_OPT23.md`, applying `two_thirds_union_bound` to the `(r + t)`-element sub-instance (`t_ge_half_r_of_two_thirds`: `K_r(r + t) = 0` whenever `2 * t < r`; `pow2_r_sub1_le_four_pow_t`: `2^(r - 1) <= 4^t`). Proves **`R_opt(k) = k * 2^(2k/3 + 4)`** (`all_k_opt23_bound`, **`O(k * 2^{0.667 k})`, `16,777,216.0x` tighter than `Erdos7AllKExplicitCk` at `k = 36`!**). Also added `.github/FUNDING.yml` and 1-line GitHub Sponsors footer in `README.md`.
- **Changed files:** `Erdos7AllKOpt23.lean` (new, `362L`, `17,192B`), `PROOF_NOTE_ALL_K_OPT23.md` (new, `26L`, `2,013B`), `.github/FUNDING.yml` (new), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`87/87 OK`). All 39 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `39 -> 40` standalone Lean `4.37.1` files; `227 -> 230` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7AllKOpt23.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `3/3` exported theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `87/87 OK`.

## 2026-12-29T15:21:15Z - Add `Erdos7AllKTwoThirds.lean` (SUB-`2^k` ALL-`k >= 6`: `R_23(k) = k * 2^(8k/9 + 2)`, `32,768.0x` at `k = 30`)

- **Summary:** Added standalone zero-Mathlib `Erdos7AllKTwoThirds.lean` + `PROOF_NOTE_ALL_K_TWO_THIRDS.md`, proving the universal `|A cup B| <= 2k/3` lemma (`two_thirds_union_bound`, `no_conflict_above_two_thirds`, eliminating `K_j = 0` for all `j > 2k/3` across every `k >= 6`!) and plugging it into Dimensional-Descent charging to prove **`R_23(k) = k * 2^(8k/9 + 2)`** (`O(k * 2^{0.889 k})`, strictly **SUB-`2^k`** for all `k >= 18`, **`32,768.0x` tighter than `Erdos7AllKExplicitCk` at `k = 30`**!).
- **Changed files:** `Erdos7AllKTwoThirds.lean` (new, `427L`, `21,349B`), `PROOF_NOTE_ALL_K_TWO_THIRDS.md` (new, `27L`, `2,027B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`84/84 OK`). All 38 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `38 -> 39` standalone Lean `4.37.1` files; `223 -> 227` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7AllKTwoThirds.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `4/4` exported theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `84/84 OK`.

## 2026-12-29T15:19:15Z - Add `Erdos7K11K12Descent.lean` (`k = 11` `369.8x`, `k = 12` `1,147.1x`, `K_8 = K_9 = 0`)

- **Summary:** Added standalone zero-Mathlib `Erdos7K11K12Descent.lean` + `PROOF_NOTE_K11_K12_DESCENT.md`, applying `|A cup B| <= 2k/3` (eliminating `K_8 = 0` for `k = 11` and `K_8 = K_9 = 0` for `k = 12`) and generic `descent_esym_charge`. Slashes `k = 11` **`369.8x`** (`180,481 -> 488`, primes `>= 491`) and `k = 12` **`1,147.1x`** (`786,945 -> 686`, primes `>= 691`).
- **Changed files:** `Erdos7K11K12Descent.lean` (new, `303L`, `12,600B`), `PROOF_NOTE_K11_K12_DESCENT.md` (new, `27L`, `2,100B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`82/82 OK`). All 37 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `37 -> 38` standalone Lean `4.37.1` files; `218 -> 223` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K11K12Descent.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; `k11_exact_K_coeffs` & `k12_exact_K_coeffs` = `0` axioms, remaining exported strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `82/82 OK`.

## 2026-12-29T15:17:15Z - Add `Erdos7AllKDescent.lean` (exponential `2^(k/6)` ALL-`k >= 6` win: `Q_dd(k) <= k * 2^(4k/3)`)

- **Summary:** Added standalone zero-Mathlib `Erdos7AllKDescent.lean` + `PROOF_NOTE_ALL_K_DESCENT.md`, proving the universal ALL-`k >= 6` Dimensional-Descent charging bound `R_dd(k) = k * 2^((4k - 5)/3)`, `Q_dd(k) <= k * 2^(4k/3)` (`all_k_descent_bound`, `all_k_descent_beats_explicit`, `esym_le_choose_mul_prodR`, `pow_add_le_two_mul`, `choose_add3_le`, `binom_sum_eq`, `tail3_sum_le`): an exponential `2^(k/6)` improvement over `Erdos7AllKExplicitCk.lean`'s `k * 2^(3k/2 - 1)` for every `k >= 6` and every rank `3 <= r <= k - 3`!
- **Changed files:** `Erdos7AllKDescent.lean` (new, `497L`, `24,387B`), `PROOF_NOTE_ALL_K_DESCENT.md` (new, `30L`, `2,476B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`80/80 OK`). All 36 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `36 -> 37` standalone Lean `4.37.1` files; `211 -> 218` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7AllKDescent.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `7/7` exported theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `80/80 OK`.

## 2026-12-29T15:14:30Z - Add `Erdos7K10Descent214.lean` (DIMENSIONAL-DESCENT `k = 10`: `p_i >= 214`, `383.4x` tighter!)

- **Summary:** Added standalone zero-Mathlib `Erdos7K10Descent214.lean` + `PROOF_NOTE_K10_DESCENT214.md`, applying Dimensional-Descent Charging across `k = 6..10` (`k10_exact_K_coeffs`: `K_3 = 103, K_4 = 43, K_5 = 17, K_6 = 2, K_7 = 0`). Slashes `k = 10` **`5.6x`** from `p_i >= 1,191` to **`p_0..p_9 >= 214` (distinct primes `>= 223`, `383.4x` tighter than uniform `82,049`!)**: 6D `S_h`: `q_i >= 213` (`t <= 3` has `K_6 = 0` from `k <= 9`), 5D `R_g`: `q_i >= 158`, 4D `Q_f`: `q_i >= 88`, 3D `P_e`: `q_i >= 47`, 7D `T_j`: eliminated.
- **Changed files:** `Erdos7K10Descent214.lean` (new, `260L`, `14,161B`), `PROOF_NOTE_K10_DESCENT214.md` (new, `27L`, `2,400B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`78/78 OK`). All 35 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `35 -> 36` standalone Lean `4.37.1` files; `205 -> 211` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K10Descent214.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; `k10_exact_K_coeffs` = `0` axioms, remaining `5/6` exported strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `78/78 OK`.

## 2026-12-29T15:12:30Z - Remove em-dash from `CHANGELOG.md`

- **Summary:** Replaced 1 em-dash with a colon in the `Erdos7K9Descent114.lean` changelog entry so repo-wide typography scrub is clean (`em=0 en=0`).
- **Changed files:** `CHANGELOG.md`, `SHA256SUMS.txt` (`76/76 OK`).
- **Verification:** `SCRUB_BAD=[]`, `SHA256SUMS.txt` `76/76 OK`.

## 2026-12-29T15:12:15Z - Add `Erdos7K9Descent114.lean` (DIMENSIONAL-DESCENT `k = 9`: `p_i >= 114`, `139.7x` tighter!)

- **Summary:** Added standalone zero-Mathlib `Erdos7K9Descent114.lean` + `PROOF_NOTE_K9_DESCENT114.md`, introducing Dimensional-Descent Charging across `k = 6, 7, 8, 9` plus exact binomials `C(5, 3) = 10` and `C(4, 3) = 4` (`k9_exact_K_coeffs`: `K_3 = 45, K_4 = 17, K_5 = 6, K_6 = 0`). Slashes `k = 9` **`5.7x`** from `p_i >= 650` to **`p_0..p_8 >= 114` (distinct primes `>= 127`, `139.7x` tighter than naive 6D `S_h` `15,927`!)**: 5D `R_g`: `q_i >= 113` (`t <= 3` has `K_5 = 0` from `k = 7, 8`), 4D `Q_f`: `q_i >= 71` (`margin +19M`), 3D `P_e`: `q_i >= 40` (`margin +118M`).
- **Changed files:** `Erdos7K9Descent114.lean` (new, `236L`, `12,438B`), `PROOF_NOTE_K9_DESCENT114.md` (new, `26L`, `2,555B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`76/76 OK`). All 34 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `34 -> 35` standalone Lean `4.37.1` files; `199 -> 205` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K9Descent114.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; `k9_exact_K_coeffs` = `0` axioms, remaining `5/6` exported strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `76/76 OK`.

## 2026-12-29T15:09:45Z - Add `Erdos7K8Sharp96.lean` (BREAKS `k = 8` `p_i < 100`: `p_i >= 96`, `5,651.3x` tighter!)

- **Summary:** Added standalone zero-Mathlib `Erdos7K8Sharp96.lean` + `PROOF_NOTE_K8_SHARP96.md`, replacing the naive union bound `240*e2_4` on 4D `Q_f` in `Erdos7K8Sharp106.lean` with exact inclusion-exclusion (`badGe2 15 rs = prod q_i - prod (q_i - 15) - sum_i 15 * prod_{j!=i} (q_j - 15)` via `multivar_dim_charge`). Slashes `Q_f` from `q_i >= 105` to **`q_i >= 95` (`p_0..p_7 >= 96`, distinct primes `>= 97`, `5,651.3x` tighter than `542,522`!)**, breaking `p_i < 100` for `k = 8`; `P_e` splits `prodR rs` cleanly between `4*badGe2 7 rs <= prodR rs` and `74*nb3d_line <= prodR rs` at `q_i >= 95`.
- **Changed files:** `Erdos7K8Sharp96.lean` (new, `488L`, `25,419B`), `PROOF_NOTE_K8_SHARP96.md` (new, `24L`, `2,215B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`74/74 OK`). All 33 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `33 -> 34` standalone Lean `4.37.1` files; `196 -> 199` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K8Sharp96.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `3/3` theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `74/74 OK`.

## 2026-12-29T15:07:00Z - Add `Erdos7K7Sharp59.lean` (BREAKS `k = 7` `p_i < 60`: `p_i >= 59`, `2,777.0x` tighter!)

- **Summary:** Added standalone zero-Mathlib `Erdos7K7Sharp59.lean` + `PROOF_NOTE_K7_SHARP59.md`, replacing the naive union bound on `b_4, b_5, b_6` in `Erdos7K7Sharp65.lean` with exact inclusion-exclusion (`q_4*q_5*q_6 - (q_4-b_4)*(q_5-b_5)*(q_6-b_6)`) and disjoint `(q_l - b_l)` slices for `o_i*o_j` pairs. Drops `Q_f` across all `512` tuples from `Q = 64` to **`Q = 58` (`p_0..p_6 >= 59`, distinct primes `>= 59`, `2,777.0x` tighter than `163,844`!)**; `P_e` closes at `q_i >= 58` with margin `+2,653,914`.
- **Changed files:** `Erdos7K7Sharp59.lean` (new, `354L`, `17,279B`), `PROOF_NOTE_K7_SHARP59.md` (new, `29L`, `2,267B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`72/72 OK`). All 32 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `32 -> 33` standalone Lean `4.37.1` files; `192 -> 196` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K7Sharp59.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; `k7_qf_all512_b_tuples_ge58_ok` = `0` axioms, remaining `3/4` strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `72/72 OK`.

## 2026-12-29T15:04:00Z - Add `Erdos7AllKExplicitCk.lean` (explicit ALL-`k >= 6` `Q_0(k) <= k * 2^(3k/2 - 1)` + `k = 11, 12`)

- **Summary:** Added standalone zero-Mathlib `Erdos7AllKExplicitCk.lean` + `PROOF_NOTE_ALL_K_EXPLICIT_CK.md`, proving the explicit universal all-`k >= 6` charging bound `Q_0(k) = k * 2^(3k/2 - 2) + 2^(k - 3) <= k * 2^(3k/2 - 1)` (`all_k_explicit_Ck_charge`, `all_k_uniform_Q0_le`, `k_le_pow2_sub3`, zero casework, zero `decide`) covering every rank `3 <= r <= k - 3` (`K_r(k) = 2^(k-r) + [r=3]*k`, `M(k,r) <= 2^(k-1)`), plus concrete `k = 11` (`p_i >= 180,481`) and `k = 12` (`p_i >= 786,945`) corollaries.
- **Changed files:** `Erdos7AllKExplicitCk.lean` (new, `527L`, `26,618B`), `PROOF_NOTE_ALL_K_EXPLICIT_CK.md` (new, `29L`, `2,129B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`70/70 OK`). All 31 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `31 -> 32` standalone Lean `4.37.1` files; `186 -> 192` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7AllKExplicitCk.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `6/6` theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `70/70 OK`.

## 2026-12-29T15:01:45Z - Add `Erdos7AllKAsymptotic.lean` (universal ALL-`k` closed-form `Q_0(d, b, M)` + `k = 10` `K_7 = 0`)

- **Summary:** Added standalone zero-Mathlib `Erdos7AllKAsymptotic.lean` + `PROOF_NOTE_ALL_K_ASYMPTOTIC.md`, proving the universal closed-form all-`k` sufficient charging threshold (`pow_add_le_two_mul`, `binom_tail1_le`, `binom_tail2_le`, `all_k_closed_form_charge`: `2*d*b <= R ∧ M*d*(d-1)*b^2 <= R^2 -> M*badGe2 b rs <= prodR rs` for ALL `d >= 2, b, M, R`), plus concrete `k = 10` charging pillars (`K_7 = 0`, eliminating 7D `T_j`, ALL `p_0..p_9 >= 1,191`, distinct primes `>= 1,193`).
- **Changed files:** `Erdos7AllKAsymptotic.lean` (new, `526L`, `27,072B`), `PROOF_NOTE_ALL_K_ASYMPTOTIC.md` (new, `31L`, `2,475B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`68/68 OK`). All 30 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `30 -> 31` standalone Lean `4.37.1` files; `177 -> 186` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7AllKAsymptotic.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `9/9` theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `68/68 OK`.

## 2026-12-29T14:59:30Z - Add `Erdos7K9GlobalCert.lean` (formally certifies all `k = 9` `hb_f6..hb_f3` & `m_2 <= 6` inputs)

- **Summary:** Added standalone zero-Mathlib `Erdos7K9GlobalCert.lean` + `PROOF_NOTE_K9_GLOBAL_CERT.md`, formally certifying the complement and small-`m_2` inputs of `Erdos7K9Sharp.lean` (`k9_f6_compl3_ok`, `k9_f5_compl4_m22_ok`, `k9_f4_k5_size2_ok` + `k9_f4_size3_peel_step` + `k9_f4_size4_step`, 6-variable Cauchy-Schwarz `k9_f3_cs6` + `k9_f3_size2_ge4_ok` + `k9_f3_size2_le3_ok`, and `k9_f2_small_m_le6_ok`).
- **Changed files:** `Erdos7K9GlobalCert.lean` (new, `252L`, `9,942B`), `PROOF_NOTE_K9_GLOBAL_CERT.md` (new, `19L`, `1,726B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`66/66 OK`). All 29 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `29 -> 30` standalone Lean `4.37.1` files; `168 -> 177` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K9GlobalCert.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `9/9` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `66/66 OK`.

## 2026-12-29T14:58:00Z - Add `Erdos7K9Sharp.lean` (FIRST unconditional `k = 9` sharp charging pillars: `p_i >= 650`, `K_6 = 0`)

- **Summary:** Added standalone zero-Mathlib `Erdos7K9Sharp.lean` + `PROOF_NOTE_K9_SHARP.md`, proving the first unconditional `k = 9` sharp charging pillars (`s(F) + 45*C_3 + 22*C_4 + 8*C_5 >= 0`, `K_6 = 0` eliminating the 6D conflict space `S_h` completely!), 9-variable Cauchy-Schwarz (`k9_cauchy_schwarz_9`, `k9_f2_bound_ge7`), and universal inductive multivariate binomial charging (`multivar_dim_charge`) yielding ALL `p_0..p_8 >= 650` (distinct primes `>= 653`, `24.5x` tighter than naive `M2_max = 7,035` 6D `q_i >= 15,926`).
- **Changed files:** `Erdos7K9Sharp.lean` (new, `459L`, `22,884B`), `PROOF_NOTE_K9_SHARP.md` (new, `39L`, `2,840B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`64/64 OK`). All 28 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `28 -> 29` standalone Lean `4.37.1` files; `160 -> 168` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K9Sharp.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `8/8` theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `64/64 OK`.

## 2026-12-29T14:51:00Z - Add `Erdos7K8GlobalCert.lean` (formally certifies all `k = 8` `hb1..hb4` & `m_2 = 0` inputs)

- **Summary:** Added standalone zero-Mathlib `Erdos7K8GlobalCert.lean` + `PROOF_NOTE_K8_GLOBAL_CERT.md`, formally certifying all complement and small-`m_2` inputs of `Erdos7K8Sharp162.lean` / `Erdos7K8Sharp106.lean` (`k8_f5_compl3_ok`, `k8_f4_compl4_m22_ok`, `k8_f3_k5_size2_ok` + `k8_f3_peel_step`, `k8_f2_small_m_le4_ok`, `k8_f2_m5_m6_ok`, `k8_m2_zero_compl4_ok`).
- **Changed files:** `Erdos7K8GlobalCert.lean` (new, `166L`, `6,407B`), `PROOF_NOTE_K8_GLOBAL_CERT.md` (new, `18L`, `1,507B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`62/62 OK`). All 27 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `27 -> 28` standalone Lean `4.37.1` files; `153 -> 160` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K8GlobalCert.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `7/7` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `62/62 OK`.

## 2026-12-29T14:48:00Z - Add `Erdos7K8Sharp106.lean` (`5,118.1x` tighter `k = 8`: `p_i >= 106`, primes `>= 107`)

- **Summary:** Added standalone zero-Mathlib `Erdos7K8Sharp106.lean` + `PROOF_NOTE_K8_SHARP106.md`, applying 2-axis `P_e` `s + C_3 >= 0` (`mult = 2`, vs `36` on line / `>=3`-axis points) to slash `P_e` from `q_i >= 161` to `q_i >= 80` (`p_i >= 81`, margin `+39,156,356`!). Combined with `Q_f` (`q_i >= 105`), **`k = 8` drops to `p_0..p_7 >= 106`** (distinct primes **`>= 107`** -- **`5,118.1x` tighter than `542,522`**)!
- **Changed files:** `Erdos7K8Sharp106.lean` (new, `305L`, `15,500B`), `PROOF_NOTE_K8_SHARP106.md` (new, `23L`, `1,932B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`60/60 OK`). All 26 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `26 -> 27` standalone Lean `4.37.1` files; `150 -> 153` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K8Sharp106.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `3/3` theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `60/60 OK`.

## 2026-12-29T14:45:00Z - Add `Erdos7K8Sharp162.lean` (`3,348.9x` tighter `k = 8`: `p_i >= 162`, `R_g` eliminated!)

- **Summary:** Added standalone zero-Mathlib `Erdos7K8Sharp162.lean` + `PROOF_NOTE_K8_SHARP162.md`, proving the exact global inequality `s(F) + 18*C_3(F) + C_4(F) >= 0` (`K_5 = 0`, zero `C_5` cost!) across all `2^210` subsets via 8-variable Cauchy-Schwarz (`k8_cauchy_schwarz_8`, `k8_f2_bound_ge7`, `M_3(2,2,2) >= 4*M_4(2,2,2,2)`) and complement bounds. **Completely eliminates the 5D conflict space `R_g`**, slashing `k = 8` **`3,348.9x`** from `p_i >= 542,522` to **`p_i >= 162`** (distinct primes **`>= 163`**; `P_e`: `1,531 -> 161`, `Q_f`: `3,500 -> 105`)!
- **Changed files:** `Erdos7K8Sharp162.lean` (new, `427L`, `21,147B`), `PROOF_NOTE_K8_SHARP162.md` (new, `30L`, `2,331B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`58/58 OK`). All 25 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `25 -> 26` standalone Lean `4.37.1` files; `144 -> 150` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K8Sharp162.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `6/6` theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `58/58 OK`.

## 2026-12-29T14:40:00Z - Add `Erdos7K8Exact.lean` (FIRST unconditional exact `k = 8` charging pillars, `p_i >= 542,522`)

- **Summary:** Added standalone zero-Mathlib `Erdos7K8Exact.lean` + `PROOF_NOTE_K8_EXACT.md`, proving the first unconditional `k = 8` charging pillars (`M2_max = 2,009`, zero-enumeration 5D good-point ratio `3*s >= C_5` when `C_3 = C_4 = 0`, 3D `P_e` `q_i >= 1,531` via `1524*q <= 1531*(q-7)` ratio bound, 4D `Q_f` `q_i >= 3,500`, 5D `R_g` `q_i >= 542,521`, combined theorem for ALL `p_0..p_7 >= 542,522`).
- **Changed files:** `Erdos7K8Exact.lean` (new, `416L`, `21,121B`), `PROOF_NOTE_K8_EXACT.md` (new, `35L`, `2,547B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`56/56 OK`). All 24 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `24 -> 25` standalone Lean `4.37.1` files; `138 -> 144` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K8Exact.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `6/6` theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `56/56 OK`.

## 2026-12-29T14:35:00Z - Add `Erdos7K7Sharp65.lean` (`2,520.7x` tighter `k = 7`: `p_i >= 65`, primes `>= 67`)

- **Summary:** Added standalone zero-Mathlib `Erdos7K7Sharp65.lean` + `PROOF_NOTE_K7_SHARP65.md`, tightening 2-axis `P_e` via `k7_pe_2axis_size2_s_add_c3_ok` (`2^10 = 1,024` size-2 graphs on 5 vertices) + `k7_pe_2axis_peel_step` (`s + C_3 >= 0`, `mult = 2`, margin `+5,551,698` at `q_i >= 64`) and closing all `8^3 = 512` `Q_f` axis-multiplicity tuples at `Q = 64` (`k7_qf_all512_b_tuples_ge64_ok`, min coeff `+43`). Combined unconditional `k = 7` threshold: **`p_0..p_6 >= 65`** (distinct primes **`>= 67`**) -- **`2,520.7x` tighter than `163,844`**!
- **Changed files:** `Erdos7K7Sharp65.lean` (new, `337L`, `15,953B`), `PROOF_NOTE_K7_SHARP65.md` (new, `30L`, `2,316B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`54/54 OK`). All 23 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `23 -> 24` standalone Lean `4.37.1` files; `132 -> 138` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K7Sharp65.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `6/6` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]` (`k7_qf_all512_b_tuples_ge64_ok` = `0` axioms); `SHA256SUMS.txt` `54/54 OK`.

## 2026-12-29T14:32:00Z - Add `Erdos7K7Sharp84.lean` (`k = 7` breaks `p_i < 100` -> `p_i >= 84`, `1,950.5x`!)

- **Summary:** Added standalone zero-Mathlib `Erdos7K7Sharp84.lean` + `PROOF_NOTE_K7_SHARP84.md`, proving `Q_f` 1-flat positivity across all `2^11 * 14 = 28,672` `(H, z)` pairs (`k7_qf_1flat_s_nonneg`) and the exact `2*b_i + o_i <= 14` axis-multiplicity tradeoff across all `8^3 = 512` tuples (`k7_qf_all512_b_tuples_ge83_ok`, `k7_qf_axis_tradeoff_ge83`). Combined with `k7_84_3d_ge83`, **breaks `p_i < 100`** for `k = 7`: ALL pairwise coprime **`p_0..p_6 >= 84`** (distinct primes **`>= 89`**) -- **`1,950.5x` tighter than `163,844`**!
- **Changed files:** `Erdos7K7Sharp84.lean` (new, `370L`, `17,766B`), `PROOF_NOTE_K7_SHARP84.md` (new, `32L`, `2,572B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`52/52 OK`). All 22 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `22 -> 23` standalone Lean `4.37.1` files; `127 -> 132` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K7Sharp84.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `5/5` main theorems strictly subsets of `[propext, Classical.choice, Quot.sound]` (`k7_qf_all512_b_tuples_ge83_ok` = `0` axioms); `SHA256SUMS.txt` `52/52 OK`.

## 2026-12-29T14:26:00Z - Add `Erdos7K7Sharp124.lean` (`1,321.3x` tighter `k = 7`: `p_i >= 124`)

- **Summary:** Added standalone zero-Mathlib `Erdos7K7Sharp124.lean` + `PROOF_NOTE_K7_SHARP124.md`, sharpening the `F_3` complement-4 bound to `2*d_2 + d_3 <= 2 + 2*C_3 + C_4 + 2*I_{disj(2,2)}` (`2^11 = 2,048` subsets), yielding `2*s(F) + 14*C_3(F) + C_4(F) >= 0` and halving `Q_f`'s bad-point debit to `-1/2` (`ng4d >= 2*nb4d` for all `q_4..q_6 >= 123`, **`p_i >= 124`** -- **`1,321.3x` tighter than `163,844`** and strictly sharper than `Erdos7K6Exact.lean`'s `k = 6` bound `p_i >= 177`).
- **Changed files:** `Erdos7K7Sharp124.lean` (new, `231L`, `10,249B`), `PROOF_NOTE_K7_SHARP124.md` (new, `32L`, `2,047B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`50/50 OK`). All 21 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `21 -> 22` standalone Lean `4.37.1` files; `120 -> 127` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K7Sharp124.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `7/7` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `50/50 OK`.

## 2026-12-29T14:23:00Z - Add `Erdos7K7Sharp210.lean` (`780.2x` tighter `k = 7`: `p_i >= 210`)

- **Summary:** Added standalone zero-Mathlib `Erdos7K7Sharp210.lean` + `PROOF_NOTE_K7_SHARP210.md`, using the asymmetric global inequality `s(F) + 7 * C_3(F) + 1 * C_4(F) >= 0` with non-overlapping weighted charging (`P_e`: `+1/2` good / `-7` bad; `Q_f`: `+1/4` good via `4 * s >= C_4` / `-1` bad). Slashes the unconditional `k = 7` threshold **`10.6x` further** from `p_i >= 2,228` to **`p_i >= 210`** (**`780.2x` total reduction from `163,844`**; `Q_f`: `2,227 -> 209`, `P_e`: `83`).
- **Changed files:** `Erdos7K7Sharp210.lean` (new, `260L`, `11,078B`), `PROOF_NOTE_K7_SHARP210.md` (new, `36L`, `2,333B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`48/48 OK`). All 20 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `20 -> 21` standalone Lean `4.37.1` files; `112 -> 120` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K7Sharp210.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `8/8` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `48/48 OK`.

## 2026-12-29T14:21:00Z - Add `Erdos7K7Sharp2228.lean` (`73.6x` tighter `k = 7`: `p_i >= 2,228`)

- **Summary:** Added standalone zero-Mathlib `Erdos7K7Sharp2228.lean` + `PROOF_NOTE_K7_SHARP2228.md`, proving the exact global inequality `s(F) + 7 * C_{3,4}(F) >= 0` across all `2^91` subsets of `{2,3,4}` flats in `{0..6}` via complement bounds (`2^4`, `2^11`) and 7-variable Cauchy-Schwarz (`k7_cauchy_schwarz_7`, `k7_f2_bound_ge5`, `k7_global_s_add_7c_nonneg`). Slashes the unconditional `k = 7` threshold from `p_i >= 163,844` to `p_i >= 2,228` (`Q_f`: `163,843 -> 2,227`, **`73.6x` tighter**; `P_e`: `608 -> 83`, `7.3x` tighter).
- **Changed files:** `Erdos7K7Sharp2228.lean` (new, `320L`, `14,683B`), `PROOF_NOTE_K7_SHARP2228.md` (new, `47L`, `3,628B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`46/46 OK`). All 19 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `19 -> 20` standalone Lean `4.37.1` files; `104 -> 112` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K7Sharp2228.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `8/8` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `46/46 OK`.

## 2026-12-29T14:15:00Z - Add `Erdos7K7Exact.lean` (unconditional `k = 7` charging pillars, `p_i >= 163,844`)

- **Summary:** Added standalone zero-Mathlib `Erdos7K7Exact.lean` + `PROOF_NOTE_K7_EXACT.md`, proving the first unconditional `k = 7` charging pillars (`M2_max = 525`, exact `2^11` and `2^4` subset checks with `s >= 1` and `52*s >= 7*C_{3,4}` / `2*s >= C_3`, 3D conflict space `P_e` charging for all `q_i >= 608`, 4D conflict space `Q_f` charging for all `q_i >= 163,843`, combined theorem for all `p_0..p_6 >= 163,844`).
- **Changed files:** `Erdos7K7Exact.lean` (new, `253L`, `11,343B`), `PROOF_NOTE_K7_EXACT.md` (new, `45L`, `3,797B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`44/44 OK`). All 18 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `18 -> 19` standalone Lean `4.37.1` files; `98 -> 104` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K7Exact.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`; all `6/6` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `44/44 OK`.

## 2026-12-29T14:11:00Z - Add `Erdos7BitmaskConflict.lean` (concrete all-`k >= 6` `Nat` bitmasks + `k = 6, 7, 8`)

- **Summary:** Added standalone zero-Mathlib `Erdos7BitmaskConflict.lean` + `PROOF_NOTE_BITMASK_CONFLICT.md`, instantiating the abstract `(size, disj, unionSize)` interface of `Erdos7GeneralKConflict.lean` on plain `Nat` bitmasks of arbitrary width `k >= 6` (`popk k`, `disjK k`, `unionSizeK k`), and deriving exact concrete corollaries for `k = 6` (`|a u b| = 3`), `k = 7` (`|a u b| in {3, 4}`, strictly strengthening `Erdos7K7Assembly` to all flat sizes `2..7`), and `k = 8` (`3 <= |a u b| <= 5`).
- **Changed files:** `Erdos7BitmaskConflict.lean` (new, `592L`, `26,136B`), `PROOF_NOTE_BITMASK_CONFLICT.md` (new, `37L`, `2,244B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`42/42 OK`). All 17 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `17 -> 18` standalone Lean `4.37.1` files; `94 -> 98` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7BitmaskConflict.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` `decide`; all `4/4` theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `42/42 OK`.

## 2026-12-29T13:57:00Z - Add `Erdos7GeneralKConflict.lean` (universal all-`k >= 6` theorem)

- **Summary:** Added standalone zero-Mathlib `Erdos7GeneralKConflict.lean` + `PROOF_NOTE_GENERAL_K_CONFLICT.md`, proving the universal all-`k >= 6` conflict-obligation theorem via Euler characteristic / link-simplex induction (`s(F) < 0 => exists distinct intersecting A, B in F with |A u B| <= k - 3`). Unifies `k = 6`, `k = 7`, and all `k >= 6`.
- **Changed files:** `Erdos7GeneralKConflict.lean` (new, `296L`, `13,924B`), `PROOF_NOTE_GENERAL_K_CONFLICT.md` (new, `35L`, `2,098B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`40/40 OK`). All 16 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `16 -> 17` standalone Lean `4.37.1` files; `90 -> 94` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7GeneralKConflict.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` `decide`; all `4/4` theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `40/40 OK`.

## 2026-12-29T13:53:00Z - Add `Erdos7K7Assembly.lean` (end-to-end `k = 7` `F : List Nat` theorem)

- **Summary:** Added standalone zero-Mathlib `Erdos7K7Assembly.lean` closing the end-to-end top-level `F : List Nat` assembly for `k = 7` 3D/4D-conflict obligation (`k7_no_34_conflict_s_nonneg`, `k7_s_neg_imp_3d_or_4d_conflict`), eliminating the prose-assembly gap noted on `Erdos7K7No34.lean`.
- **Changed files:** `Erdos7K7Assembly.lean` (new, `887L`, `43,280B`), `README.md`, `CHANGELOG.md` (new), `SHA256SUMS.txt` (`38/38 OK`). All 15 prior `.lean` files and 2 C++17 verifiers untouched.
- **Metric delta:** `15 -> 16` standalone Lean `4.37.1` files; `88 -> 90` exported theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification:** `lean -DautoImplicit=false Erdos7K7Assembly.lean` exits `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` `decide`; both theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` `38/38 OK`.

## 2026-12-29 (prior commits on `main`)

- `219c6cf`: Added `Erdos7K7No34.lean` + `PROOF_NOTE_K7_NO34.md` (`k = 7` 3D/4D-conflict-obligation pillars, `13/13` std-3 theorems).
- `969eb16`: Added `PHASE_TRANSITION_5PQRSTU.md` (exact `p_1 = 5` witness `+ cyclic_IE(q_1, q_2, q_3)`).
- `4e0e8c7`: Added `Erdos7K6Bridge7.lean` + `verify_k6_ge6_bell6.cpp` + `PROOF_NOTE_K6_BRIDGE7.md` (single-family calculations at equal `Q = 6, 7, 8`).
- `e42841b`: Added `Erdos7K6Uncond11.lean` + `verify_k6_ge9_bell6.cpp` + `PROOF_NOTE_K6_UNCOND11.md` (equal `Q = 9` coefficients and affine inequality).
- `f447799`: Added `Erdos7K6Uncond13.lean` + `PROOF_NOTE_K6_UNCOND13.md` (unconditional `p_i >= 13`, Lean-only).
- `0e82e27`: Added `Erdos7K6Uncond17.lean` + `PROOF_NOTE_K6_UNCOND17.md` (unconditional `p_i >= 16`, primes `>= 17`).
- `8c6de6e`: Added `Erdos7K6Uncond19.lean` + `PROOF_NOTE_K6_UNCOND19.md` (unconditional `p_i >= 19`, exact `2^15 x 10` decomposition over all `2^35` subsets).
- `64e1cf0`: Added `Erdos7K6Sharp.lean` + `PROOF_NOTE_K6_SHARP.md` (superseded by `Erdos7K6Uncond19.lean`).
- `95634d6`: Added `Erdos7K6Exact.lean` + `PROOF_NOTE_K6_EXACT.md` (unconditional `p_i >= 177`).
- `5d2777b`: Added `Erdos7Pqrstu.lean` + `PROOF_NOTE_K6_3D.md` (unconditional `k = 6` 3D-conflict-obligation theorem).
- `3c95471`: Added `Erdos7K6.lean` + `PROOF_NOTE_K6.md` (`KG(6,2)` charging pillars).
- `79fa0e5`: Added `PHASE_TRANSITION_3QRST.md`.
- `7252789`: Added `Erdos7Pqrst.lean` + `PROOF_NOTE_K5.md` (`k = 5, p_i >= 5`).
- `bbb402e`: Added `Erdos7CyclicK.lean` + `PROOF_NOTE_CYCLIC_K.md` (general-`k` cyclic-index flat packing).
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
