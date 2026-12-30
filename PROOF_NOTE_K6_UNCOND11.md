# k = 6 Bell(6) coefficients at Q = 9

[Lean](Erdos7K6Uncond11.lean) proves an **affine inequality** for five rows and all natural numbers `q3, q4, q5 >= 9`. The [C++17 companion](verify_k6_ge9_bell6.cpp) computes the coefficients at `(9, 9, 9)` only. Applying them to arbitrary conflict spaces still requires the reductions below.

## Finite model shared by both sweeps

The starting mask selects flats from `01, 02, 12, 012` in that bit order. For each free axis `i = 3, 4, 5`, six bits represent `0i, 1i, 2i, 01i, 02i, 12i`. Each partition assigns **all six labels** to nonempty, pairwise disjoint blocks. A block represents coincident planes at one coordinate value. A partition with `b` blocks has `Q - b` additional values with mask zero.

Adding the next label as a singleton or to one existing block generates every partition once. Removing that label recovers a unique predecessor and choice. The verifiers check for 203 distinct partitions, comparing blocks without regard to order, each covering bits 0 through 5 exactly once.

For a set of flats `F`, let `M2` count unordered disjoint pairs and `C` count unordered intersecting pairs with union size three. Every starting mask already has a conflict, so `C > 0`. The integer score is

```text
raw(F) = floor(10000 * (|F| - 1 - M2) / C)
r(F)   = min(10000, raw(F))
```

Division rounds toward negative infinity. At most 26 flats in the two sweeps give at most 325 pairs. Even a bound of `326 * 10000` per raw score times `9^3` cells fits signed 64-bit arithmetic.

For each orbit and `g5 = 0..63`, minimize the sum of `r` on a slice over all `203^2` ordered pairs `(P3, P4)`. For each `P5`, add these minima for its blocks and count the empty slice with multiplicity `Q - |P5|`. The least such sum is `lb3d`. At `Q = 9` this takes `5 * 64 * 203^2 = 13,186,880` pair evaluations followed by `5 * 203 = 1,015` fifth-axis sums.

Different slices can choose different minimizing partitions. This relaxation gives a lower bound for a common pair of partitions. It need not be attainable. A feasible sample would only establish its own value. Neither a common minimizing witness nor global optimality follows from this sweep.

## Base certificate

All scores are in units of 1/10,000. `freeSlice` is the minimum for `g5 = 0`. `worstRow` minimizes a one-axis sum over the 64 masks and 203 partitions per orbit, or 64,960 row evaluations total. `worstBr` minimizes the starting score after adding only `g5` over the same 64 masks.

| Mask | Orbit | lb3d | Margin | freeSlice | worstRow | worstBr |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| 3 | `2pairs` | 4,388,872 | +2,208,872 | 586,662 | 15,353 | 2,500 |
| 9 | `pair+tri` | 5,656,782 | +3,476,782 | 695,380 | 32,220 | 4,444 |
| 7 | `3pairs` | 3,170,064 | +990,064 | 412,987 | 9,612 | 1,666 |
| 11 | `2pairs+tri` | 3,767,888 | +1,587,888 | 464,665 | 20,594 | 3,000 |
| 15 | `all4` | 2,787,999 | **+607,999** | 345,545 | 13,290 | 2,000 |

Each row requires `lb3d >= 2,180,000`, `9 * worstRow >= 80,000`, `freeSlice >= 80,000` and `worstBr > 0`. The smallest row increment is `9 * 9,612 = 86,508`. The margin subtracts the base cost `20,000 * (12 * 9 + 1)`.

## Lean conclusion and external assumptions

For each passing certificate, `Erdos7K6Uncond11.k6_ge9_orbit_induction` proves the following for `d_i = q_i - 9`.

```text
20000 * (4 * (q3 + q4 + q5) + 1)
  <= lb3d + (d3 + d4) * (9 * worstRow) + d5 * freeSlice
```

The left side grows by 80,000 per unit in any axis. The corollary `k6_all_orbits_primes_ge11` substitutes `q_i = p_i - 1` for three natural numbers `p3, p4, p5 >= 11`. It neither tests primality nor quantifies over six-prime coverings.

For a row in `allCerts` and the same size hypotheses, `ge9_nonneg` concludes `0 <= planeSum - loss` **if** the plane sum is at least the right side above and the loss is at most the left side. The coefficient check alone cannot supply these two hypotheses.

Using this arithmetic to bound a covering still requires three arguments.

1. Reduce every conflict space to the five orbit representatives and the full six-label partitions, justifying axis symmetry. The [geometric description](PROOF_NOTE_K6_EXACT.md) allows **at most** six planes per axis. Mask zero represents an unoccupied coordinate value. A globally absent plane needs a separate argument.
2. Show that enlarging the box preserves the lower bound with the stated increments for every admissible configuration, including unequal axis lengths.
3. Justify the line and point cost for the actual intersections. This uses at most `4 * (q3 + q4 + q5) + 1` affected cells and a post-hit score of at least `-10000`, including simultaneous hits. [Erdos7K6Uncond19.lean](Erdos7K6Uncond19.lean) checks a 15-bit predicate and complementary-pair lemmas. The [reduction](PROOF_NOTE_K6_UNCOND19.md) to that predicate from arbitrary flat sets remains external to this certificate.

Run `python3 -I -B ci/verify.py` from the checkout root to compare the fresh results with the Lean tables and reviewed contract. The [Q = 6, 7, 8 sweep](PROOF_NOTE_K6_BRIDGE7.md) uses a different line calculation.
