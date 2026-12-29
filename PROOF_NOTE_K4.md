# Exact Unconditional Proof of the Four-Prime Formula for Erdos Problem #7

**Theorem (for all pairwise coprime integers `p1, p2, p3, p4 >= 4`, in particular all distinct primes `5 <= p1 < p2 < p3 < p4`):**

$$u(p_1 p_2 p_3 p_4) = p_1 p_2 p_3 p_4 - (p_1 p_2 p_3 + p_1 p_2 p_4 + p_1 p_3 p_4 + p_2 p_3 p_4) + (p_1 + p_2 + p_3 + p_4) + 1.$$

This extends the three-prime formula (`Erdos7Pqr.lean`) to four distinct primes `>= 5` (and also yields the general `+3` lower bound for all `p1, p2, p3, p4 >= 3` via `anyPair_le`).

## Proof (CRT 4D Box Geometry + Mandatory Pair Excess)

Identify $\mathbb{Z}/(p_1 p_2 p_3 p_4)\mathbb{Z} \cong \prod_{i=1}^4 \mathbb{Z}/p_i\mathbb{Z}$ via the Chinese Remainder Theorem. After removing the 4 codimension-1 hyperplanes $x_i = a_i$, the remaining box $S$ has size $\prod_{i=1}^4 (p_i - 1)$.

There are 11 remaining divisors:
- 6 codimension-2 flats: $F_{12}, F_{13}, F_{14}, F_{23}, F_{24}, F_{34}$,
- 4 codimension-3 lines: $T_{123}, T_{124}, T_{134}, T_{234}$,
- 1 point: $P$.

**Lower bound (`sumExcess >= 3`):**
- If any codimension-2 flat hits a hyperplane (or lies outside the box), its intersection with $S$ is empty, losing at least $(p_i - 1)(p_j - 1) \ge 3 \cdot 3 = 9 \ge 3$ (in fact $\ge 4 \ge 3$ for all $p_i \ge 3$).
- Otherwise all 6 codimension-2 flats lie strictly inside $S$. The 3 complementary pairs always intersect inside $S$ at:
  - $q_1 \in F_{12} \cap F_{34}$,
  - $q_2 \in F_{13} \cap F_{24}$,
  - $q_3 \in F_{14} \cap F_{23}$.
  If $q_1, q_2, q_3$ are distinct, the multiplicity excess is at least $1 + 1 + 1 = 3$. If any two coincide (say $q_1 = q_2$), that single point lies in 4 flats, contributing excess at least $4 - 1 = 3$.

Hence $|\bigcup_{i=1}^{11} F_i| \le \sum_{i=1}^{11} |F_i| - 3$, giving:
$$u(p_1 p_2 p_3 p_4) \ge \prod_{i=1}^4 (p_i - 1) - \sum_{|I|\ge 2} \prod_{i \notin I}(p_i - 1) + 3 = p_1 p_2 p_3 p_4 - e_3(p) + e_1(p) + 1.$$

**Exact achievability (`optCover4`, uses only `{0, 1, 2, 3}`):**
- Hyperplanes: $x_i = 0$ ($i = 1, 2, 3, 4$).
- 6 pairs: $F_{12}: (1,1,*,*)$, $F_{13}: (2,*,1,*)$, $F_{14}: (3,*,*,1)$, $F_{23}: (*,2,2,*)$, $F_{24}: (*,3,*,2)$, $F_{34}: (*,*,3,3)$.
- 4 triples: $T_{123}: (1,2,1,*)$, $T_{124}: (1,3,*,1)$, $T_{134}: (2,*,3,1)$, $T_{234}: (*,2,3,2)$.
- 1 point: $P: (1,2,3,1)$.

The excess over the 6 pairs is **exact** `3` (solely at the three distinct points $(1,1,3,3)$, $(2,3,1,2)$, $(3,2,2,1)$), and all 4 triples and $P$ are pairwise disjoint from each other and from all 6 pairs.

## General-`k` Packing Remark (for `p_i >= 2^{k-1}`)

For any `k >= 2` and pairwise coprime `p_1, ..., p_k >= 2^{k-1}`, assigning each flat `F_I` (`|I| >= 2`) a private residue in `{1, ..., 2^{k-1} - 1}` on every fixed coordinate yields an exact inclusion-exclusion upper bound over families of pairwise-disjoint blocks of size `>= 2`.

## Verification (`Erdos7Pqrs.lean`)

Verified in **core Lean 4 v4.37.1** (`-DautoImplicit=false`, `14s`), **zero Mathlib, zero `sorry`, zero `native_decide`, zero errors, zero warnings**:
- `Erdos7Pqrs.erdos7_pqrs_lower`: `[propext, Classical.choice, Quot.sound]`
- `Erdos7Pqrs.erdos7_pqrs_upper`: `[propext, Classical.choice, Quot.sound]`
- `Erdos7Pqrs.erdos7_pqrs_exact_4d`: `[propext, Classical.choice, Quot.sound]`

Scope note: Lean proves the exact 4D CRT box formula on `[0,p1) x [0,p2) x [0,p3) x [0,p4)`. The 1D-to-4D identification for pairwise coprime `p1, p2, p3, p4` is the standard Chinese Remainder Theorem bijection.

Attribution: solo `@staccoverflow`.
