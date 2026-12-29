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

**Scope note:** The first three Lean files formalize the exact 3D/4D CRT box formulas directly; `Erdos7CyclicK.lean` formalizes the general-`k` range bound and intersection dichotomy; `Erdos7Pqrst.lean` formalizes the three core Petersen-graph and conflict-plane positivity pillars for `k = 5, p_i >= 5` (the 5D CRT bijection, `25`-pair baseline identity, degree-1 reduction, and double-counting sum live in `PROOF_NOTE_K5.md`). The identification of residues modulo `M` (and each divisor `d > 1` of `M`) with the product box for pairwise coprime factors is the standard Chinese Remainder Theorem bijection.

## Verification

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7Pqr.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7Pqrs.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7_3qrs.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7CyclicK.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7Pqrst.lean
```

- All five exit `0`, `0` errors, `0` warnings.
- Zero Mathlib, zero `sorry`, zero `native_decide`.
- `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for all 14 exported theorems.

## Files

- `Erdos7Pqr.lean`: standalone core Lean 4 v4.37.1 proof for `k = 3`.
- `Erdos7Pqrs.lean`: standalone core Lean 4 v4.37.1 proof for `k = 4`, `p_i >= 4`.
- `Erdos7_3qrs.lean`: standalone core Lean 4 v4.37.1 proof for `k = 4`, `p1 = 3`.
- `Erdos7CyclicK.lean`: standalone core Lean 4 v4.37.1 general-`k` cyclic-index flat packing theorem.
- `Erdos7Pqrst.lean`: standalone core Lean 4 v4.37.1 Petersen-graph charging and conflict-plane positivity proof for `k = 5`, `p_i >= 5`.
- `PROOF_NOTE.md`, `PROOF_NOTE_K4.md`, `PROOF_NOTE_3QRS.md`, `PROOF_NOTE_CYCLIC_K.md`, `PROOF_NOTE_K5.md`: concise proof summaries.
- `SHA256SUMS.txt`: SHA-256 checksums for all files.
- `LICENSE`: MIT license.

## Author

Jarett Dunn (`@staccoverflow`)
