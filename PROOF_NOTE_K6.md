# Kneser-Graph KG(6,2) Charging Pillars for Erdos Problem #7 (k = 6, p_i >= 6)

Standalone zero-Mathlib Lean 4 (`v4.37.1`) formalization: [Erdos7K6.lean](Erdos7K6.lean)

- Author: `@staccoverflow`
- License: MIT
- Compiler check: `lean -DautoImplicit=false Erdos7K6.lean` (exit code 0, 0 errors, 0 warnings, 15s, 0 `sorry`, 0 `native_decide`, 0 Mathlib / `Std` imports)

## Context

In `k = 6`, the `57` subsets of `{0, 1, 2, 3, 4, 5}` of size `>= 2` consist of:
- `15` size-2 subsets (forming the Kneser graph `KG(6, 2)`: `45` disjoint pairs, `15` disjoint `(2, 2, 2)` triples)
- `20` size-3 subsets
- `15` size-4 subsets (each disjoint only from its unique complementary `2`-set: degree `1`)
- `6` size-5 subsets (degree `0`)
- `1` size-6 subset (degree `0`)

For all pairwise coprime `p_0..p_5 >= 6` (`q_i = p_i - 1 >= 5`), the canonical cyclic-index witness of [Erdos7CyclicK.lean](Erdos7CyclicK.lean) gives the exact inclusion-exclusion upper bound (`4779` for `(6, 6, 6, 6, 6, 6)`, verified by brute force on all `5^6 = 15,625` points; `4,039,421` for `(7, 11, 13, 17, 19, 23)`).

For any point `x` with `m >= 2` size-2 flats containing it, define:
- `M2(x)` = number of disjoint pairs of size-2 flats containing `x`
- `M3(x)` = number of disjoint `(2, 2, 2)` triples of size-2 flats containing `x`
- `C(x) = m * (m - 1) / 2 - M2(x)` (number of conflict pairs `{a, b}, {a, c}` sharing `a`)
- `s(x) = (m - 1) - M2(x) + M3(x)` (exact contribution to `Delta_2`)

and the pure-integer charging weight (units of `1/3`):

```text
g6(m, M2, M3) = -2  if s < 0
              =  3  if m = 2, C = 1
              =  2  if m = 3, C = 3
              =  1  if m = 3, C = 2
              =  0  otherwise
```

## Formally Proved in Lean 4 (`Erdos7K6.lean`)

1. **`Erdos7K6.disjMask_exact`** (`[propext, Classical.choice]`): exact agreement of the precomputed `15`-vertex `KG(6, 2)` disjoint-neighbor bitmask table with `(pairBits i &&& pairBits j) == 0`.
2. **`Erdos7K6.trisList_exact`** (`[propext, Classical.choice]`): verifies all `15` disjoint `(2, 2, 2)` triples partition `{0..5}`.
3. **`Erdos7K6.kg62_off_plane_ge`** (`[propext, Classical.choice]`): on a 3D conflict space `P_e` (`e = {{0, 1}, {0, 2}}`, free coordinates `{3, 4, 5}`), any point off all `9` coordinate planes and all `3` coordinate lines has `g6 = 3` (if `{1, 2}` absent) or `g6 = 2` (if `{1, 2}` present).
4. **`Erdos7K6.kg62_no_line_shapes`** (`[propext, Classical.choice, Quot.sound]`): over all `2^10 = 1,024` no-line local configurations on `P_e`:
   - `(1-plane)` If `sorted(k3, k4, k5) = (0, 0, 1)`, then `5 * s >= 2 * C`.
   - `(Type D)` If some `k_i = 0` and `s < 0`, then at least two axes have `k_j >= 2` (by pigeonhole `2 + 2 = 4 > 3`, at most one coordinate per axis can have `k_j >= 2`).
   - `(Type C)` If `k3, k4, k5 >= 1`, then `16 * s >= -5 * C`.

## Honest Scope Note

`Erdos7K6.lean` proves the four exact `KG(6, 2)` bitmask, off-plane, and `1,024`-shape charging lemmas above. In companion Python checks (not yet formalized in Lean), we verified `3 * s >= g6 * C` over all `32,768` induced subgraphs of `KG(6, 2)` (`bad = 0`), and `sum_{P_e} (s / C) >= +23.338` over `3,000` adversarial `q = 5` configs (`+56.979` at `q = 6`). Closing the full universal `k = 6` lower bound `u(p_0..p_5)` additionally requires handling the `20` size-3 flats (which have degree `4` in the disjointness graph, unlike `k = 5` where degree `<= 1` reduction drops them cleanly).
