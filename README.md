# erdos-7-pqr-lean

Unconditional proofs and standalone zero-Mathlib **Lean 4 (v4.37.1)** formalizations of exact squarefree covering formulas for Erdos Problem #7 (`u(M)` = minimum number of residues modulo `M` left uncovered after removing one residue class modulo each divisor `d > 1` of `M`):

1. **Three-factor formula (`Erdos7Pqr.lean`):** For all pairwise coprime `p, q, r >= 3` (in particular, all distinct odd primes `p < q < r`, previously conjectural in Ozturk 2026 / OEIS A399152):
   ```text
   u(p * q * r) = p * q * r - p * q - p * r - q * r + 1
   ```
2. **Four-factor formula (`Erdos7Pqrs.lean`):** For all pairwise coprime `p1, p2, p3, p4 >= 4` (in particular, all distinct primes `5 <= p1 < p2 < p3 < p4`):
   ```text
   u(p1 * p2 * p3 * p4) = p1*p2*p3*p4 - (p1*p2*p3 + p1*p2*p4 + p1*p3*p4 + p2*p3*p4) + (p1+p2+p3+p4) + 1
   ```

## What is formally proved

- **`Erdos7Pqr.lean`** (on `[0, p) x [0, q) x [0, r)` for all `p, q, r >= 3`):
  - `Erdos7Pqr.erdos7_pqr_lower`, `Erdos7Pqr.erdos7_pqr_upper`, `Erdos7Pqr.erdos7_pqr_exact_3d`.
  - Explicit witness `optCover`: planes `x=0, y=0, z=0`, lines `(x,y)=(1,1)`, `(x,z)=(2,1)`, `(y,z)=(2,2)`, point `(1,2,1)`.
- **`Erdos7Pqrs.lean`** (on `[0, p1) x [0, p2) x [0, p3) x [0, p4)` for all `p1, p2, p3, p4 >= 4`):
  - `Erdos7Pqrs.erdos7_pqrs_lower`, `Erdos7Pqrs.erdos7_pqrs_upper`, `Erdos7Pqrs.erdos7_pqrs_exact_4d`.
  - Mandatory pair-excess lower bound (`sumExcess >= 3` from the 3 complementary codim-2 pairs `F12/F34`, `F13/F24`, `F14/F23`).
  - Explicit witness `optCover4` using only `{0, 1, 2, 3}`, with excess exactly `3` at `(1,1,3,3)`, `(2,3,1,2)`, `(3,2,2,1)`.

**Scope note:** Both Lean files formalize the exact 3D/4D CRT box formulas directly. The identification of residues modulo `M` (and each divisor `d > 1` of `M`) with the product box for pairwise coprime factors is the standard Chinese Remainder Theorem bijection.

## Verification

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7Pqr.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7Pqrs.lean
```

- Both exit `0`, `0` errors, `0` warnings.
- Zero Mathlib, zero `sorry`, zero `native_decide`.
- `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for all 6 exported theorems.

## Files

- `Erdos7Pqr.lean`: standalone core Lean 4 v4.37.1 proof for `k = 3`.
- `Erdos7Pqrs.lean`: standalone core Lean 4 v4.37.1 proof for `k = 4`.
- `PROOF_NOTE.md`: concise `k = 3` proof summary.
- `PROOF_NOTE_K4.md`: concise `k = 4` proof summary.
- `SHA256SUMS.txt`: SHA-256 checksums for all files.
- `LICENSE`: MIT license.

## Author

Jarett Dunn (`@staccoverflow`)
