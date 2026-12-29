# Exact Unconditional Proof of the Three-Prime Formula for Erdos Problem #7

**Theorem (for all pairwise coprime integers `p, q, r >= 3`, in particular all distinct odd primes `p < q < r`):**

$$u(pqr) = pqr - pq - pr - qr + 1.$$

Previously listed as **conjectural** in Ozturk (2026, OEIS A399152) and only numerically verified on 19 triples in `erdos_pi_bloom/p_7/`.

## Proof (CRT 3D Box Geometry)

Identify $\mathbb{Z}/pqr\mathbb{Z} \cong \mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/q\mathbb{Z} \times \mathbb{Z}/r\mathbb{Z}$ via the Chinese Remainder Theorem. The 7 nontrivial divisors $\{p, q, r, pq, pr, qr, pqr\}$ of $pqr$ correspond to:
- 3 axis-aligned planes: $x = a_x$, $y = a_y$, $z = a_z$ (mod $p, q, r$);
- 3 axis-aligned lines: $(x, y) = (b_x, b_y)$, $(x, z) = (c_x, c_z)$, $(y, z) = (d_y, d_z)$ (mod $pq, pr, qr$);
- 1 point: $(x, y, z) = (e_x, e_y, e_z)$ (mod $pqr$).

Let $S = \{x \neq a_x\} \times \{y \neq a_y\} \times \{z \neq a_z\}$. Clearly $|S| = (p - 1)(q - 1)(r - 1)$.

**Lower bound:** Inside $S$, the three lines and point satisfy:
- $|S \cap L_z| \le r - 1$,
- $|S \cap L_y| \le q - 1$,
- $|S \cap L_x| \le p - 1$,
- $|S \cap \{P\}| \le 1$.

By the union bound,
$$|S \setminus (L_z \cup L_y \cup L_x \cup \{P\})| \ge (p-1)(q-1)(r-1) - ((p-1) + (q-1) + (r-1) + 1) = pqr - pq - pr - qr + 1.$$

**Exact achievability (for all $p, q, r \ge 3$):** Since $\{1, 2\} \subseteq \{1, \ldots, m-1\}$ for every $m \ge 3$, take the explicit witness `optCover`:
- Planes: $x = 0$, $y = 0$, $z = 0$;
- Lines: $L_z: (x, y) = (1, 1)$, $L_y: (x, z) = (2, 1)$, $L_x: (y, z) = (2, 2)$;
- Point: $P = (1, 2, 1)$.

In $S$, these four sets have exact sizes $r-1$, $q-1$, $p-1$, $1$ and are **pairwise disjoint** ($L_z \cap L_y$: $x=1\neq 2$; $L_z \cap L_x$: $y=1\neq 2$; $L_y \cap L_x$: $z=1\neq 2$; $P \notin L_z$ as $y=2\neq 1$, $P \notin L_y$ as $x=1\neq 2$, $P \notin L_x$ as $z=1\neq 2$). Hence the number of uncovered points is **exactly** $pqr - pq - pr - qr + 1$.

## Formal Verification (`Erdos7Pqr.lean`)

Verified in **core Lean 4 v4.37.1** (`-DautoImplicit=false`), **zero Mathlib, zero `sorry`, zero `native_decide`, zero errors, zero warnings**:
- `Erdos7Pqr.erdos7_pqr_lower`: `[propext, Classical.choice, Quot.sound]`
- `Erdos7Pqr.erdos7_pqr_upper`: `[propext, Classical.choice, Quot.sound]`
- `Erdos7Pqr.erdos7_pqr_exact_3d`: `[propext, Classical.choice, Quot.sound]`

Note: The Lean file proves the exact lower and upper bounds on the 3D CRT box `[0,p) x [0,q) x [0,r)`. The identification with 1D modular arithmetic on `[0, pqr)` for pairwise coprime `p, q, r` is the standard Chinese Remainder Theorem bijection.

Attribution: solo `@staccoverflow`.
