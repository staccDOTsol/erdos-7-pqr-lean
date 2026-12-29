# erdos-7-pqr-lean

Unconditional proofs and standalone zero-Mathlib **Lean 4 (v4.37.1)** formalizations of exact squarefree covering formulas for Erdos Problem #7 (`u(M)` = minimum number of residues modulo `M` left uncovered after removing one residue class modulo each divisor `d > 1` of `M`).

These three theorems completely determine `u(M)` for **every squarefree odd integer `M` with `omega(M) in {3, 4}`**:

1. **Three-factor formula (`Erdos7Pqr.lean`):** For all pairwise coprime `p, q, r >= 3` (in particular, all distinct odd primes `p < q < r`, previously conjectural in Ozturk 2026 / OEIS A399152):
   ```text
   u(p * q * r) = p * q * r - p * q - p * r - q * r + 1
   ```
2. **Four-factor formula, `p1 >= 4` (`Erdos7Pqrs.lean`):** For all pairwise coprime `p1, p2, p3, p4 >= 4` (in particular, all distinct primes `5 <= p1 < p2 < p3 < p4`):
   ```text
   u(p1 * p2 * p3 * p4) = p1*p2*p3*p4 - (p1*p2*p3 + p1*p2*p4 + p1*p3*p4 + p2*p3*p4) + (p1+p2+p3+p4) + 1
   ```
3. **Four-factor formula, `p1 = 3` (`Erdos7_3qrs.lean`):** For all pairwise coprime `3, q, r, s` with `5 <= q <= r <= s` (in particular, all distinct odd primes `3 < q < r < s`):
   ```text
   u(3 * q * r * s) = 2*q*r*s - 3*(q*r + q*s + r*s) + 2*q + r + s + 3
   ```

## What is formally proved

- **`Erdos7Pqr.lean`** (`[0, p) x [0, q) x [0, r)`, `p, q, r >= 3`): `erdos7_pqr_lower`, `erdos7_pqr_upper`, `erdos7_pqr_exact_3d`.
- **`Erdos7Pqrs.lean`** (`[0, p1) x [0, p2) x [0, p3) x [0, p4)`, `p1..p4 >= 4`): `erdos7_pqrs_lower`, `erdos7_pqrs_upper`, `erdos7_pqrs_exact_4d` (mandatory pair excess `>= 3`).
- **`Erdos7_3qrs.lean`** (`[0, 3) x [0, q) x [0, r) x [0, s)`, `5 <= q <= r <= s`): `erdos7_3qrs_lower`, `erdos7_3qrs_upper`, `erdos7_3qrs_exact_4d` (pigeonhole line excess `>= q + 2`).
- **`Erdos7CyclicK.lean`** (general `k >= 2`, `p_i >= k`): `cyclicVal_range_bound`, `cyclic_flats_agree_imp_eq` (canonical cyclic-index flat packing: all assigned values lie in `{1, ..., k - 1}`, and distinct flats intersect inside the box iff their index subsets are disjoint).
- **`Erdos7Pqrst.lean`** (`k = 5`, `p0..p4 >= 5`, `q_i = p_i - 1 >= 4`): `petersen_g_bound`, `plane_neg_imp_shape`, `plane_sum_g_nonneg` (Petersen-graph pure-integer charging and two-line pigeonhole conflict-plane positivity, proving exact `u(p0*p1*p2*p3*p4) = prod(q_i) - sum_{|B| >= 2} prod_{l notin B}(q_l) + 3 * sum(q_i) + 10` together with `Erdos7CyclicK.lean` and `PROOF_NOTE_K5.md`).
- **`Erdos7K6.lean`** (`k = 6`, `KG(6,2)` charging pillars): `disjMask_exact`, `trisList_exact`, `kg62_off_plane_ge`, `kg62_no_line_shapes` (exact `15`-vertex `KG(6,2)` disjointness table, `15` disjoint `(2,2,2)` triples, off-plane bounds `g6 = 3 / 2`, and all `1,024` no-line local shapes on a 3D conflict space `P_e`).
- **`Erdos7Pqrstu.lean`** (`k = 6`, unconditional 3D-conflict-obligation theorem, zero brute-force enumeration): `no_3d_conflict_deg3_le1`, `matching_s_eq_zero`, `no_3d_conflict_s_nonneg`, `s_neg_imp_3d_conflict` (proving for all box sizes `q_0..q_5` that every negative-excess point `s(F) < 0` in `k = 6` must lie on a 3D conflict space `|A u B| = 3`, ruling out 1D `(3,3)` and 2D `(2,3)/(3,3)` conflicts alone).
- **`Erdos7K6Exact.lean`** (`k = 6`, unconditional exact formula for all `p_0..p_5 >= 177`, `q_i = p_i - 1 >= 176`): `k6_one_axis_s_nonneg`, `k6_good_point_ratio`, `k6_triv_lower_s`, `k6_3d_space_charging_ge176`, `k6_exact_charging_primes_ge177` (proving `N_good >= 230 * N_bad` on every 3D conflict space `P_e`, giving `u(p0*p1*p2*p3*p4*p5) = cyclic_IE(q0..q5)` together with `Erdos7CyclicK.lean`, `Erdos7Pqrstu.lean`, and `PROOF_NOTE_K6_EXACT.md`).
- **`Erdos7K6Sharp.lean`** (`k = 6`, sharp charging bound for all `p_0..p_5 >= 18`, distinct primes `>= 19`, conditional on `4*s + 3*C_3D >= 0` on 3-axis/line points): `kg52_five_s_add_c_nonneg`, `five_s_add_c_peel_step`, `k6_sharp_charging_ge17`, `k6_sharp_charging_primes_ge19` (tightening the `k = 6` threshold nearly `10x` from `p_i >= 177` to `p_i >= 18`, with exact margin `+913` at `(17, 17, 17)`). **Note:** superseded by `Erdos7K6Uncond19.lean` below, which removes the conditional assumption unconditionally at `p_i >= 19`.
- **`Erdos7K6Uncond19.lean`** (`k = 6`, **unconditional** exact charging theorem for all `p_0..p_5 >= 19`, `q_i = p_i - 1 >= 18`, distinct primes `>= 19`): `minDeltaPair_exact`, `deficitPair_eq_neg_minDeltaPair`, `matching_delta_ge1`, `all15_check15`, `k6_uncond_charging_ge18`, `k6_uncond_charging_primes_ge19` (exact `2^15 x 10` decomposition proving the strictly stronger `s_lb + C_3D >= 0`, where `s_lb = (m - 1) - M2` drops `M3 >= 0`, over **all `2^35 = 34,359,738,368` subsets** with `C_3D >= 1`, closing `p_i >= 19` unconditionally with exact margin `+993` at `(18, 18, 18)`).
- **`Erdos7K6Uncond17.lean`** (`k = 6`, **unconditional** exact charging theorem tightened to all `p_0..p_5 >= 16`, `q_i = p_i - 1 >= 15`, distinct primes **`>= 17`**): `claim1_two_axis_m1_s_nonneg`, `claim2_orbit0..claim2_orbit4`, `claim3_three_axis_111`, `base64_ge15_ok`, `k6_uncond_charging_ge15_core`, `k6_uncond_charging_primes_ge17` (axis-multiplicity tradeoff `2*b_i + d_i <= 6`, `min(m_i, m_j)=1 => s_lb >= 0`, `2-axis m>=2 => 6*s_lb + C_3D >= 0`, `3-axis (1,1,1) => 5*s_lb + C_3D >= 0`, closing `p_i >= 16` unconditionally with exact margin `+1,494` at `(15, 15, 15)` and `+5,019` at `(16, 16, 16)` / `p_i = 17`).
- **`Erdos7K6Uncond13.lean`** (`k = 6`, **unconditional** exact charging theorem tightened to all `p_0..p_5 >= 13`, `q_i = p_i - 1 >= 12`, distinct primes **`>= 13`** -- a **`13.6x` reduction** from `177`, leaving only `{5, 7, 11}`): `claim_pure_line_s_nonneg`, `claim_line_ax3_orb0..4`, `claim_line_ax34_11_all`, `claim_3axis_11x_orb0..4`, `claim_line_ax5_orb0..4`, `base64_ge12_ok`, `k6_uncond_charging_ge12_core`, `k6_uncond_charging_primes_ge13` (exact `203`-partition Bell(6) DP on axis 5 slashing all `12` lines + `{3,4,5}` from `2,160` to `726`, closing `p_i >= 13` unconditionally with exact margin `+123` at `(12, 12, 12)`, `b = (0, 0, 0)`).
- **`Erdos7K6Uncond11.lean`** + **`verify_k6_ge9_bell6.cpp`** (`k = 6`, Bell(6) charging bound tightened to all `p_0..p_5 >= 10`, `q_i = p_i - 1 >= 9`, distinct primes **`>= 11`** -- a **`17.7x` reduction** from `177`, leaving only `{5, 7}`): `all_five_orbits_ok`, `k6_ge9_orbit_induction`, `k6_all_orbits_primes_ge11`, `k6_ge9_min_margin_all4` (Lean 3-axis `q`-induction + exact zero-float C++17 base certificate over all `13,186,880` `(orbit, g5, P_3, P_4)` configurations at `Q = 9`, min margin `+607,999` on `all4`).
- **`Erdos7K6Bridge7.lean`** + **`verify_k6_ge6_bell6.cpp`** (`k = 6`, Bell(6) bridge certificate for `Q = 6, 7, 8`, i.e., `p_i = 7, 8, 9`, bridging directly into `Erdos7K6Uncond11.lean` at `Q >= 9`): `all_bridge_rows_pass`, `q6_min_margin_3pairs`, `q7_min_margin_3pairs`, `q8_min_margin_all4` (all `4/4` theorems depend on zero axioms; exact zero-float C++17 replay `2.54s`, `ALL_OK`, `15/15` `(Q, orbit)` PASS, single-line-pair drops).
- **`Erdos7K7No34.lean`** (`k = 7`, unconditional 3D/4D-conflict-obligation pillars, zero enumeration, zero `decide`): `pop7_and_add_or`, `pop7_disj_add`, `pop7_eq_zero_imp_eq_zero`, `no_c34_pair_disj`, `k7_sts_deg_le1`, `k7_quad_disj_deg_le1`, `k7_no_two_quads_disj`, `k7_no_c34_pair_tri_disj`, `k7_sts_s_nonneg`, `k7_quad_peel_step`, `k7_case_f2_eq_3_s_nonneg`, `k7_case_f2_eq_2_f3_eq_1_s_nonneg`, `k7_case_f2_eq_1_s_nonneg` (all `13/13` theorems strictly `[propext, Classical.choice, Quot.sound]`, establishing that every `k = 7` negative-excess point must have `C_3 >= 1` or `C_4 >= 1`; documents the explicit `C_3 = 0, C_4 = 44, s = -6` counterexample showing `C_3 = 0` alone fails in `k = 7`).
- **`Erdos7K7Assembly.lean`** (`k = 7`, **end-to-end top-level `F : List Nat` theorem**, zero enumeration, zero `decide`, zero Mathlib): `k7_no_34_conflict_s_nonneg`, `k7_s_neg_imp_3d_or_4d_conflict` (both strictly `[propext, Classical.choice, Quot.sound]`, proving for every `Nodup` list `F` of size-`2,3,4` 7-bit flats with `1 <= F.length` that `s(F) < 0` forces `exists a in F, exists b in F, isC34 a b = true`, closing the prose-assembly gap of `Erdos7K7No34.lean`).
- **`Erdos7GeneralKConflict.lean`** (universal **all `k >= 6`**, zero enumeration, zero `decide`, zero Mathlib): `altSum_pairwise_disj`, `altSum_perm`, `erdos7_general_k_s_nonneg`, `erdos7_general_k_s_neg_imp_conflict` (all `4/4` theorems strictly `[propext, Classical.choice, Quot.sound]`, proving via the Euler-characteristic link-simplex argument that if `|x| >= 3` and `C_{<= k-3}(F) = 0`, then `lk(x)` is a pairwise-disjoint simplex with `altSum(lk(x)) in {0, 1}`, so removing `x` preserves or decreases `altSum`; hence every negative-excess point `s(F) < 0` in dimension `k >= 6` must contain a conflict pair with `|a u b| <= k - 3`).
- **`Erdos7BitmaskConflict.lean`** (concrete **`Nat` bitmasks, all `k >= 6` + `k = 6, 7, 8`**, zero enumeration, zero `decide`, zero Mathlib): `bitmask_s_neg_imp_conflict`, `bitmask_k6_s_neg_imp_c3`, `bitmask_k7_s_neg_imp_c34`, `bitmask_k8_s_neg_imp_c345` (all `4/4` theorems strictly `[propext, Classical.choice, Quot.sound]`, instantiating `Erdos7GeneralKConflict` on arbitrary-width `Nat` bitmasks `popk k`, strictly strengthening `Erdos7K7Assembly` to all flat sizes `2..7`, and giving the first formal `k = 8` conflict-obligation theorem).
- **`Erdos7K7Exact.lean`** (`k = 7`, **unconditional charging pillars for all `p_0..p_6 >= 163,844`**, `q_i >= 163,843`, zero Mathlib, zero `sorry`, zero `native_decide`, zero C++17): `k7_triv_lower_s`, `k7_subset4_charging_ok`, `k7_subset3_good_ratio_ok`, `k7_3d_space_charging_ge608`, `k7_4d_space_charging_ge163843`, `k7_exact_charging_primes_ge163844` (all `6/6` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`, proving `M2_max = 525`, exact `2^11` and `2^4` subset checks, 3D `P_e` charging for all `q_i >= 608`, and 4D `Q_f` charging for all `q_i >= 163,843`, closing `u(p0..p6) = cyclic_IE(q0..q6)` together with `Erdos7CyclicK.lean`, `Erdos7K7Assembly.lean`, `Erdos7BitmaskConflict.lean`, and `PROOF_NOTE_K7_EXACT.md`).
- **`Erdos7K7Sharp2228.lean`** (`k = 7`, **unconditional sharp charging pillars tightened `73.6x` to all `p_0..p_6 >= 2,228`**, `q_i >= 2,227`, zero Mathlib, zero `sorry`, zero `native_decide`, zero C++17): `k7_compl3_bound_ok`, `k7_compl4_bound_ok`, `k7_cauchy_schwarz_7`, `k7_f2_bound_ge5`, `k7_global_s_add_7c_nonneg`, `k7_sharp_3d_ge83`, `k7_sharp_4d_ge2227`, `k7_sharp_charging_primes_ge2228` (all `8/8` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`, proving `s(F) + 7 * C_{3,4}(F) >= 0` across all `2^91` subsets via complement bounds and 7-variable Cauchy-Schwarz; 3D `P_e`: `608 -> 83`, 4D `Q_f`: `163,843 -> 2,227`).
- **`Erdos7K7Sharp210.lean`** (`k = 7`, **unconditional weighted charging pillars tightened `780.2x` to all `p_0..p_6 >= 210`**, `q_i >= 209`, zero Mathlib, zero `sorry`, zero `native_decide`, zero C++17): `k7_global_s_add_7c3_c4_nonneg`, `k7_subset4_c4_ratio_ok`, `k7_subset3_c3_ratio_ok`, `k7_pointwise_charge_valid`, `k7_pointwise_good_q4_valid`, `k7_210_3d_ge83`, `k7_210_4d_ge209`, `k7_sharp_charging_primes_ge210` (all `8/8` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]`, separating `P_e` (`+1/2` / `-7`) and `Q_f` (`+1/4` via `4*s >= C_4` / `-1`) with zero double-counting; 3D `P_e`: `q_i >= 83`, 4D `Q_f`: `q_i >= 209`).

**Scope note:** The first three Lean files formalize the exact 3D/4D CRT box formulas directly; `Erdos7CyclicK.lean` formalizes the general-`k` range bound and intersection dichotomy; `Erdos7Pqrst.lean` formalizes the three core Petersen-graph and conflict-plane positivity pillars for `k = 5, p_i >= 5` (the 5D CRT bijection, `25`-pair baseline identity, degree-1 reduction, and double-counting sum live in `PROOF_NOTE_K5.md`); `Erdos7K6.lean` formalizes the four exact `KG(6,2)` bitmask, off-plane, and `1,024`-shape charging lemmas (note: header line 18 mentions `kg62_g_bound`, which is verified over all `32,768` subgraphs in companion Python rather than Lean); `Erdos7Pqrstu.lean` formalizes the unconditional `k = 6` structural reduction proving every `s(F) < 0` point lies on a 3D conflict space; `Erdos7K6Exact.lean` formalizes the four numerical/combinatorial charging pillars closing `u(p0..p5) = cyclic_IE(q0..q5)` for all `p_0..p_5 >= 177` (the 6D CRT bijection, degree-1 reduction, and double-counting sum `Delta_{2,3} >= sum_e sum_{P_e} s/C_3D` live in `PROOF_NOTE_K6_EXACT.md`); `Erdos7K6Sharp.lean` formalizes the `KG(5,2)` `5*s + C_3D >= 0` check, degree-`<= 1` peeling step, and sharp `p_i >= 18` (`primes >= 19`) arithmetic bound conditional on `4*s + 3*C_3D >= 0` on 3-axis/line points (verified over `2,000` hill-climbs; later found to have a `s_lb = -2, C_3D = 2` counterexample on `(2,2,2)` matchings plus a complementary triple pair `{T, T^c}`, where `4*s_lb + 3*C_3D = -2 < 0` while `s_lb + C_3D = 0 >= 0`); `Erdos7K6Uncond19.lean` removes that assumption **unconditionally** via an exact `2^15 x 10` decomposition proving `s_lb + C_3D >= 0` across all `2^35 = 34,359,738,368` subsets of `{0..5}` with `C_3D >= 1`, keeping the exact same prime threshold **`p_i >= 19`**; `Erdos7K6Uncond17.lean` tightens that unconditional threshold to **`p_i >= 16` (distinct primes `>= 17`)** via the axis-multiplicity tradeoff `2*b_i + d_i <= 6` (note: `checkOrbit2Axis` omits 6 valid same-axis `C_3D` pairs, making the checked inequality strictly stronger and therefore still soundly proving `6*s_lb + true_C_3D >= 0`); `Erdos7K6Uncond13.lean` tightens it further to **`p_i >= 13` (distinct primes `>= 13`)** via pure-line/line+axis3 positivity, `3-axis (1,1,2..6)` `7*s_lb + 2*C_3D >= 0` (with all 9 exact same-axis `C_3D` pairs), and exact `203`-partition Bell(6) DP on axis 5; `Erdos7K6Uncond11.lean` tightens it to **`p_i >= 10` (distinct primes `>= 11`)** by combining Lean's 3-axis `q`-induction with the zero-float C++17 `Q = 9` base certificate `verify_k6_ge9_bell6.cpp` (`13,186,880` configs, `0.06s`, `ALL_OK`; note `Erdos7K6Uncond13.lean` remains the sharpest 100% Lean-only threshold); `Erdos7K6Bridge7.lean` + `verify_k6_ge6_bell6.cpp` bridge the remaining **`Q = 6, 7, 8` (`p_i = 7, 8, 9`)** under single-line-pair drops (minor comment nit in `verify_k6_ge6_bell6.cpp:14-16`: mentions `Q >= 10` and printing the universal margin, whereas `Erdos7K6Uncond11` starts at `Q >= 9` and the code does not print that line). Because the `k = 6` cyclic-index witness assigns values in `{1..5}`, it requires `p_i >= 6`, so `p_i = 5` is a separate formula regime. For `k = 7`, `Erdos7K7No34.lean` formally proves all `13` structural pillars and `Int`/`Nat` case-closure lemmas individually, and `Erdos7K7Assembly.lean` closes the end-to-end top-level `F : List Nat` assembly (`k7_no_34_conflict_s_nonneg`, `k7_s_neg_imp_3d_or_4d_conflict`) in core Lean 4. For all `k >= 6`, `Erdos7GeneralKConflict.lean` is parameterized over an abstract flat type `(size, disj, unionSize)` with standard set-algebra hypotheses so the link-simplex theorem applies uniformly without specializing to fixed-width bitmasks, and `Erdos7BitmaskConflict.lean` instantiates that interface concretely on plain `Nat` bitmasks of arbitrary width `k >= 6` with exact corollaries for `k = 6, 7, 8`. The identification of residues modulo `M` (and each divisor `d > 1` of `M`) with the product box for pairwise coprime factors is the standard Chinese Remainder Theorem bijection.

## Verification

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7Pqr.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7Pqrs.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7_3qrs.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7CyclicK.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7Pqrst.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K6.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7Pqrstu.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K6Exact.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K6Sharp.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K6Uncond19.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K6Uncond17.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K6Uncond13.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K6Uncond11.lean
clang++ -O3 -std=c++17 verify_k6_ge9_bell6.cpp -o verify_k6_ge9_bell6 && ./verify_k6_ge9_bell6
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K6Bridge7.lean
clang++ -O3 -std=c++17 verify_k6_ge6_bell6.cpp -o verify_k6_ge6_bell6 && ./verify_k6_ge6_bell6
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K7No34.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K7Assembly.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7GeneralKConflict.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7BitmaskConflict.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K7Exact.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K7Sharp2228.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7K7Sharp210.lean
```

- All twenty-one Lean files exit `0`, `0` errors, `0` warnings.
- Zero Mathlib, zero `sorry`, zero `native_decide`.
- `#print axioms` reports only subsets of `[propext, Classical.choice, Quot.sound]` for all 120 exported theorems.

## Files

- `Erdos7Pqr.lean`: standalone core Lean 4 v4.37.1 proof for `k = 3`.
- `Erdos7Pqrs.lean`: standalone core Lean 4 v4.37.1 proof for `k = 4`, `p_i >= 4`.
- `Erdos7_3qrs.lean`: standalone core Lean 4 v4.37.1 proof for `k = 4`, `p1 = 3`.
- `Erdos7CyclicK.lean`: standalone core Lean 4 v4.37.1 general-`k` cyclic-index flat packing theorem.
- `Erdos7Pqrst.lean`: standalone core Lean 4 v4.37.1 Petersen-graph charging and conflict-plane positivity proof for `k = 5`, `p_i >= 5`.
- `Erdos7K6.lean`: standalone core Lean 4 v4.37.1 `KG(6,2)` charging pillars for `k = 6`, `p_i >= 6`.
- `Erdos7Pqrstu.lean`: standalone core Lean 4 v4.37.1 unconditional `k = 6` 3D-conflict-obligation theorem.
- `Erdos7K6Exact.lean`: standalone core Lean 4 v4.37.1 exact `k = 6` charging proof for all `p_0..p_5 >= 177`.
- `Erdos7K6Sharp.lean`: standalone core Lean 4 v4.37.1 sharp `k = 6` charging bound for all `p_0..p_5 >= 18` (superseded by `Erdos7K6Uncond19.lean`).
- `Erdos7K6Uncond19.lean`: standalone core Lean 4 v4.37.1 **unconditional** `k = 6` charging theorem for all `p_0..p_5 >= 19` (all `2^35` subsets via exact `2^15 x 10` decomposition).
- `Erdos7K6Uncond17.lean`: standalone core Lean 4 v4.37.1 **unconditional** `k = 6` charging theorem for all `p_0..p_5 >= 16` (distinct primes **`>= 17`**, axis-multiplicity tradeoff `2*b_i + d_i <= 6`).
- `Erdos7K6Uncond13.lean`: standalone core Lean 4 v4.37.1 **unconditional** `k = 6` charging theorem for all `p_0..p_5 >= 13` (distinct primes **`>= 13`**, exact `203`-partition Bell(6) DP).
- `Erdos7K6Uncond11.lean`: standalone core Lean 4 v4.37.1 `k = 6` `q`-induction theorem for all `p_0..p_5 >= 10` (distinct primes **`>= 11`**), paired with exact zero-float C++17 base certificate `verify_k6_ge9_bell6.cpp`.
- `verify_k6_ge9_bell6.cpp`: standalone zero-float C++17 verifier for the `5` `OrbitCert` base bounds at `Q = 9` (`13,186,880` configs, `0.06s`).
- `Erdos7K6Bridge7.lean`: standalone core Lean 4 v4.37.1 certificate wrapper for `Q = 6, 7, 8` (`p_i = 7, 8, 9`, `0` axioms), paired with `verify_k6_ge6_bell6.cpp`.
- `verify_k6_ge6_bell6.cpp`: standalone zero-float C++17 verifier for the `15` `(Q, orbit)` single-line-pair bridge bounds at `Q = 6, 7, 8` (`2.54s`).
- `Erdos7K7No34.lean`: standalone core Lean 4 v4.37.1 `k = 7` 3D/4D-conflict-obligation pillars (zero enumeration, zero `decide`, `13/13` std-3 theorems).
- `Erdos7K7Assembly.lean`: standalone core Lean 4 v4.37.1 end-to-end top-level `F : List Nat` proof of `k7_no_34_conflict_s_nonneg` and `k7_s_neg_imp_3d_or_4d_conflict` (`2/2` std-3 theorems).
- `Erdos7GeneralKConflict.lean`: standalone core Lean 4 v4.37.1 universal all-`k >= 6` conflict-obligation theorem (`4/4` std-3 theorems, zero enumeration, zero `decide`).
- `Erdos7BitmaskConflict.lean`: standalone core Lean 4 v4.37.1 concrete `Nat`-bitmask instantiation for all `k >= 6` plus exact `k = 6, 7, 8` corollaries (`4/4` std-3 theorems, zero enumeration, zero `decide`).
- `Erdos7K7Exact.lean`: standalone core Lean 4 v4.37.1 unconditional `k = 7` charging pillars for all `p_0..p_6 >= 163,844` (`6/6` std-3-or-fewer theorems, zero C++17).
- `Erdos7K7Sharp2228.lean`: standalone core Lean 4 v4.37.1 unconditional sharp `k = 7` charging pillars tightened `73.6x` to all `p_0..p_6 >= 2,228` (`8/8` std-3-or-fewer theorems, zero C++17).
- `Erdos7K7Sharp210.lean`: standalone core Lean 4 v4.37.1 unconditional weighted `k = 7` charging pillars tightened `780.2x` to all `p_0..p_6 >= 210` (`8/8` std-3-or-fewer theorems, zero C++17).
- `CHANGELOG.md`: per-commit changelog.
- `PROOF_NOTE.md`, `PROOF_NOTE_K4.md`, `PROOF_NOTE_3QRS.md`, `PROOF_NOTE_CYCLIC_K.md`, `PROOF_NOTE_K5.md`, `PROOF_NOTE_K6.md`, `PROOF_NOTE_K6_3D.md`, `PROOF_NOTE_K6_EXACT.md`, `PROOF_NOTE_K6_SHARP.md`, `PROOF_NOTE_K6_UNCOND19.md`, `PROOF_NOTE_K6_UNCOND17.md`, `PROOF_NOTE_K6_UNCOND13.md`, `PROOF_NOTE_K6_UNCOND11.md`, `PROOF_NOTE_K6_BRIDGE7.md`, `PROOF_NOTE_K7_NO34.md`, `PROOF_NOTE_K7_EXACT.md`, `PROOF_NOTE_K7_SHARP2228.md`, `PROOF_NOTE_K7_SHARP210.md`, `PROOF_NOTE_GENERAL_K_CONFLICT.md`, `PROOF_NOTE_BITMASK_CONFLICT.md`, `PHASE_TRANSITION_3QRST.md`, `PHASE_TRANSITION_5PQRSTU.md`: concise proof summaries and transition notes.
- `SHA256SUMS.txt`: SHA-256 checksums for all files.
- `LICENSE`: MIT license.

## Author

Jarett Dunn (`@staccoverflow`)
