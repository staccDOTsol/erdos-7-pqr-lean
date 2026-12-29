# erdos-7-pqr-lean

Unconditional proof and standalone zero-Mathlib **Lean 4 (v4.37.1)** formalization of the exact three-prime covering formula for Erdos Problem #7:

```text
u(p * q * r) = p * q * r - p * q - p * r - q * r + 1
```

for all pairwise coprime integers `p, q, r >= 3` (in particular, all distinct odd primes `p < q < r`).

Previously listed as conjectural in Ozturk (2026, OEIS A399152), where `u(M)` is the minimum number of residues modulo `M` left uncovered after removing one residue class modulo each divisor `d > 1` of `M`.

## What is formally proved

`Erdos7Pqr.lean` proves the exact lower and upper bounds on the 3D box `[0, p) x [0, q) x [0, r)` for all `p, q, r >= 3`:

- `Erdos7Pqr.erdos7_pqr_lower`: every 7-class configuration (3 axis-aligned planes, 3 axis-aligned lines, 1 point) leaves at least `p*q*r - p*q - p*r - q*r + 1` points uncovered.
- `Erdos7Pqr.erdos7_pqr_upper`: the explicit pairwise-disjoint witness `optCover` (planes `x=0, y=0, z=0`, lines `(x,y)=(1,1)`, `(x,z)=(2,1)`, `(y,z)=(2,2)`, point `(1,2,1)`) leaves exactly `p*q*r - p*q - p*r - q*r + 1` points uncovered.
- `Erdos7Pqr.erdos7_pqr_exact_3d`: combined exact equality statement.

**Scope note:** `Erdos7Pqr.lean` formalizes the exact 3D CRT box formula directly on `[0, p) x [0, q) x [0, r)`. The identification of residues modulo `p*q*r` (and each divisor `d in {p, q, r, pq, pr, qr, pqr}`) with the 3D box for pairwise coprime `p, q, r` is the standard Chinese Remainder Theorem bijection.

## Verification

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos7Pqr.lean
```

- Exit code `0`, `0` errors, `0` warnings.
- Zero Mathlib, zero `sorry`, zero `native_decide`.
- `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for all three theorems.

## Files

- `Erdos7Pqr.lean`: standalone core Lean 4 v4.37.1 formalization.
- `PROOF_NOTE.md`: concise mathematical proof summary.
- `SHA256SUMS.txt`: SHA-256 checksums for all files.
- `LICENSE`: MIT license.

## Author

Jarett Dunn (`@staccoverflow`)
