# k = 6 Bell(6) checks for Q = 6, 7, 8

**15 of 15 single-family margins are nonnegative. The universal cost leaves 9 rows unresolved.** [Lean](Erdos7K6Bridge7.lean) checks the stored table. The [C++17 companion](verify_k6_ge6_bell6.cpp) computes the bounds only at `(q3, q4, q5) = (Q, Q, Q)` for these three values of `Q`.

## Sweep and hypotheses

The [shared model](PROOF_NOTE_K6_UNCOND11.md#finite-model-shared-by-both-sweeps) fixes the five starting masks, all 203 partitions of **six** labels per axis and integer scale 10,000. The `lb3d` computation takes `3 * 5 * 64 * 203^2 = 39,560,640` partition-pair evaluations and `3 * 5 * 203 = 3,045` fifth-axis sums. Independent slice minima may be incompatible with any single choice of partitions. They give a relaxed lower bound without certifying feasibility or optimality for the original problem.

For the line calculation, vary `g3, g4 = 0..63` independently and a nonempty mask `bl = 1..15` on `34, 034, 134, 234`. For each `g5 = 0..63`, compute `max(0, r(before) - raw(after))` with only that line family added. Sum over each fifth-axis partition, including the empty values. This gives `3 * 5 * 64^2 * 15 * 203 = 187,084,800` line sums. Let `D` be the maximum per row.

- `PASS` requires `single margin = lb3d - (12 * D + 20,000) >= 0`. Multiplying by 12 and adding one point allowance does **not** check simultaneous hits from different line families.
- `COVERED` means `universal margin = lb3d - 20,000 * (12 * Q + 1) >= 0`. This comparison assumes the [universal per-cell drop bound](PROOF_NOTE_K6_UNCOND11.md#lean-conclusion-and-external-assumptions). A negative margin is `UNRESOLVED`. It shows that this estimate is insufficient and gives no counterexample to the covering formula.

## Signed margins

The universal costs for `Q = 6, 7, 8` are respectively 1,460,000, 1,700,000 and 1,940,000. Bold entries mark the minimum **single-family** margin for each Q.

| Q | Orbit | lb3d | D | 12D + 20,000 | Single margin | Universal margin |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| 6 | `2pairs` | 949,130 | 69,332 | 851,984 | +97,146 | -510,870 |
| 6 | `pair+tri` | 1,415,517 | 75,002 | 920,024 | +495,493 | -44,483 |
| 6 | `3pairs` | 705,354 | 50,037 | 620,444 | **+84,910** | -754,646 |
| 6 | `2pairs+tri` | 924,539 | 57,192 | 706,304 | +218,235 | -535,461 |
| 6 | `all4` | 678,774 | 39,576 | 494,912 | +183,862 | -781,226 |
| 7 | `2pairs` | 1,739,304 | 79,332 | 971,984 | +767,320 | +39,304 |
| 7 | `pair+tri` | 2,430,986 | 85,002 | 1,040,024 | +1,390,962 | +730,986 |
| 7 | `3pairs` | 1,277,234 | 56,703 | 700,436 | **+576,798** | -422,766 |
| 7 | `2pairs+tri` | 1,602,266 | 65,192 | 802,304 | +799,962 | -97,734 |
| 7 | `all4` | 1,180,353 | 44,576 | 554,912 | +625,441 | -519,647 |
| 8 | `2pairs` | 2,866,044 | 89,332 | 1,091,984 | +1,774,060 | +926,044 |
| 8 | `pair+tri` | 3,823,636 | 95,002 | 1,160,024 | +2,663,612 | +1,883,636 |
| 8 | `3pairs` | 2,085,472 | 63,369 | 780,428 | +1,305,044 | +145,472 |
| 8 | `2pairs+tri` | 2,536,717 | 73,192 | 898,304 | +1,638,413 | +596,717 |
| 8 | `all4` | 1,873,428 | 49,576 | 614,912 | **+1,258,516** | -66,572 |

## What remains open

`Erdos7K6Bridge7.bridge_nonneg` takes a row in the table, an integer plane sum at least `lb3d` and an integer loss at most `12 * D + 20,000`. It concludes that the plane sum minus the loss is nonnegative. The checks of keys, minima and signed shortfalls concern the table itself.

Applying these rows requires the reduction to complete partitions and the five orbits, plus a bound for simultaneous line-family intersections and an extension to mixed axis lengths. The equal-size calculations do not establish the case of a prime 7 among larger primes. The cyclic witness uses values 1 through 5 and cannot be applied directly at `p_i = 5`.

Run `python3 -I -B ci/verify.py` from the checkout root. A successful replay requires all expected rows and counts, including the nine signed shortfalls. The gate fails on a mismatch.
