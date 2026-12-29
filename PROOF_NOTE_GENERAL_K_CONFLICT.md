# Universal All-`k` Conflict-Obligation Theorem (`Erdos7GeneralKConflict.lean`)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7GeneralKConflict.lean](Erdos7GeneralKConflict.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7GeneralKConflict.lean` (zero Mathlib, zero `sorry`, zero `native_decide`, zero `decide`, zero brute-force enumeration!)

## Theorem

For **EVERY `k >= 6`** and **EVERY** non-empty duplicate-free finite list `F` of flats of `{0, ..., k - 1}` of size `>= 2`, defining the inclusion-exclusion excess via the Euler characteristic of the disjointness clique complex:

```text
altSum(F) = sum_{S subset F, S != empty, pairwise disjoint} (-1)^{|S| - 1}
s(F)      = altSum(F) - 1
```

If **no** two distinct intersecting flats `A, B in F` satisfy `|A u B| <= k - 3`, then:

```text
s(F) >= 0   (i.e. altSum(F) >= 1)
```

Equivalently: **every negative-excess point `s(F) < 0` in dimension `k >= 6` MUST lie on a conflict space of union size `<= k - 3`!**

This unifies `k = 6` (`Erdos7Pqrstu.lean`: `|A u B| <= 3`), `k = 7` (`Erdos7K7Assembly.lean`: `|A u B| <= 4`), and ALL `k >= 6` simultaneously in a single 4-line Euler-characteristic / link-simplex proof!

## Proof

1. **Link identity (`altSum_cons`):** for any `x in F`,
   `altSum(F) = altSum(F \ {x}) + 1 - altSum(lk(x))`,
   where `lk(x) = {y in F \ {x} : x cap y = empty}`.
2. **Simplex link (`|x| >= 3`):** any two distinct `y_1, y_2 in lk(x)` lie inside `{0..k-1} \ x` (size `k - |x| <= k - 3`), so `|y_1 u y_2| <= k - 3`, forcing `y_1 cap y_2 = empty`. Thus `lk(x)` is a pairwise-disjoint simplex.
3. **Euler characteristic of a simplex (`altSum_pairwise_disj`):** `altSum(L) = 1` if `L != empty`, else `0`. Removing `x` preserves `altSum` when `lk(x) != empty` and drops it by `1` when `lk(x) = empty`.
4. **Base case:** once only size-`2` flats remain, `|a u b| <= 3 <= k - 3` (since `k >= 6`) forces all remaining flats to be pairwise disjoint (`altSum = 1`). If no size-`2` flats remain, the last element removed has `lk = empty` (`altSum = 1`).
