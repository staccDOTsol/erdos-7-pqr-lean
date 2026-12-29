# Exact Unconditional Proof of `u(3 * q * r * s)` for Erdos Problem #7

**Theorem (for all pairwise coprime integers `3, q, r, s` with `5 <= q <= r <= s`, in particular all distinct odd primes `3 < q < r < s`):**

$$u(3qrs) = 2qrs - 3(qr + qs + rs) + 2q + r + s + 3.$$

Combined with `Erdos7Pqr.lean` (`k = 3`, all `p, q, r >= 3`) and `Erdos7Pqrs.lean` (`k = 4`, all `p1, p2, p3, p4 >= 4`), this completely determines `u(M)` for **every** squarefree odd integer `M` with `omega(M) in {3, 4}`!

## Proof (4D CRT Box + Pigeonhole Line Excess `E >= q + 2`)

Identify $\mathbb{Z}/(3qrs)\mathbb{Z} \cong \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/q\mathbb{Z} \times \mathbb{Z}/r\mathbb{Z} \times \mathbb{Z}/s\mathbb{Z}$. After removing the 4 hyperplanes $x_i = a_i$, $|S| = 2(q-1)(r-1)(s-1)$.

**Lower bound (`sumExcess >= q + 2`):**
- If any of the 6 codimension-2 flats misses $S$, its loss is at least $2(q-1) = 2q - 2 \ge q + 3 > q + 2$ (for $q \ge 5$).
- Otherwise all 6 codimension-2 flats lie strictly inside $S$. Since $\{0, 1, 2\} \setminus \{a_1\}$ has only **2** elements, by pigeonhole at least two of $\{F_{12}, F_{13}, F_{14}\}$ share the same $x_1$-coordinate:
  - If all three share $x_1 = u$, then $L_{134} = F_{13} \cap F_{14}$ ($q-1$ points) and at least 3 distinct points of $L_{123} \setminus L_{134}$ (since $s - 1 \ge 4$) yield excess $\ge (q - 1) + 3 = q + 2$.
  - If exactly two share $x_1 = u$ (say $F_{13}, F_{14}$, line $L$ of size $q - 1$; the other two cases have sizes $r - 1, s - 1 \ge q - 1$) and the third ($F_{12}$) has $x_1 = v \neq u$, then $q_1 \in F_{12} \cap F_{34}$ lies outside $L$, and each of $F_{13} \cap F_{24}$ and $F_{14} \cap F_{23}$ yields a distinct excess point outside $L$ (detouring along $F_{14} \cap F_{24}$ or $F_{13} \cap F_{23}$ when it falls on $L$, using $r, s \ge 5$), giving excess $\ge (q - 1) + 3 = q + 2$.

**Exact achievability (`optCover3qrs`, uses `{0,1,2}` on `x1`, `{0..3}` on `x2,x3`, `{0..4}` on `x4`):**
- Hyperplanes: $x_i = 0$.
- 6 pairs: $F_{12}: (2,1,*,*)$, $F_{13}: (1,*,1,*)$, $F_{14}: (1,*,*,1)$, $F_{23}: (*,2,2,*)$, $F_{24}: (*,3,*,2)$, $F_{34}: (*,*,3,3)$.
- 4 triples: $T_{123}: (2,2,1,*)$, $T_{124}: (2,3,*,1)$, $T_{134}: (1,*,3,4)$, $T_{234}: (*,2,3,2)$.
- 1 point: $P: (1,1,2,2)$.

Excess over the 6 pairs is **exact** `q + 2` (`L = {(1,y,1,1) : y != 0}` plus `(2,1,3,3)`, `(1,3,1,2)`, `(1,2,2,1)`), and all 4 triples and $P$ are pairwise disjoint from each other and from all 6 pairs.

## Verification (`Erdos7_3qrs.lean`)

Verified in **core Lean 4 v4.37.1** (`-DautoImplicit=false`, `23s`), **zero Mathlib, zero `sorry`, zero `native_decide`, zero errors, zero warnings**:
- `Erdos7_3qrs.erdos7_3qrs_lower`: `[propext, Classical.choice, Quot.sound]`
- `Erdos7_3qrs.erdos7_3qrs_upper`: `[propext, Classical.choice, Quot.sound]`
- `Erdos7_3qrs.erdos7_3qrs_exact_4d`: `[propext, Classical.choice, Quot.sound]`

Scope note: Lean proves the exact 4D CRT box formula on `[0,3) x [0,q) x [0,r) x [0,s)`. The 1D-to-4D identification for pairwise coprime `3, q, r, s` is the standard Chinese Remainder Theorem bijection.

Attribution: solo `@staccoverflow`.
