# P0 backfill for erdos-7-pqr-lean

**Local results on 2026-12-30** · Base revision `4bce89935c4b1dfd33d28d6f5e12a3737627fdc1` plus the working-tree changes in this manifest.

All 41 Lean modules compiled under Lean 4.37.1. Both full C++ sweeps exited 0 with empty stderr and matched the compiled Lean rows byte for byte. The nine negative universal margins remain open.

## Local verification

**PASS** · `python3 -I -B ci/verify.py` ran from the checkout root and returned **exit 0** on 2026-12-30 at 21:39:39 UTC. It checked 41 modules, 2,980 exact theorem records and both full sweeps in 5 minutes 23 seconds. All 94 file checks passed before and after the run.

Local tools were Python 3.14.8 and Apple Clang 21.0.0 as `g++`, with `-std=c++17 -O2 -Wall -Wextra -Werror`.

The separate clean build for contract review checked all 600 explicit theorem names against the compiled inventory and cross-checked all 236 source `#print axioms` results. The 2,980 records include 2,380 generated helpers. Of these 2,980 records, 450 use no axioms and the remaining 2,530 use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The sole local proof option raises the heartbeat limit for `Erdos7_3qrs.pair_excess_3qrs_ge`.

## What the gate checks

The supplied workflow and Lean pin are unchanged. The adapted [gate](ci/verify.py) builds the two Bell(6) tables and [statement checks](ci/Bell6Spec.lean) first, then replays both default C++17 invocations. The remaining standalone Lean modules build in parallel, each with a separate axiom probe. Compiler warnings are errors. The [contract](ci/contract.json) fixes the complete theorem inventory, exact transitive axiom sets and both output streams. The [manifest](SHA256SUMS.txt) covers 94 files, including this report. The gate checks it before and after execution.

The [shared enumerator](bell6.hpp) validates 203 distinct, unordered partitions before indexing fixed arrays. Every block is nonempty, blocks are disjoint and their union is all six labels. The code checks positive denominators, rounds negative quotients down, uses scale 10,000 and counts actual iterations. Each companion must reproduce the compiled Lean table in canonical `(Q, mask, orbit)` order, down to the signed margins, verdicts and summary counts.

| Equal axes | Keys | P3/P4 evaluations | P5 sums | Additional work |
| --- | ---: | ---: | ---: | --- |
| Q = 6, 7, 8 | 15 | 39,560,640 | 3,045 | 58,982,400 pointwise drops and 187,084,800 line sums |
| Q = 9 | 5 | 13,186,880 | 1,015 | 64,960 row evaluations |

- [Q = 6, 7, 8](PROOF_NOTE_K6_BRIDGE7.md) have minimum single-family margins of **84,910**, **576,798** and **1,258,516**. Lean checks attainment and comparison against every row for each Q.
- The universal cost leaves **nine unresolved rows**. All five at Q = 6 fall short, as do `3pairs`, `2pairs+tri` and `all4` at Q = 7, and `all4` at Q = 8. The `all4` margins at Q = 7 and 8 are −519,647 and −66,572. The gate requires these exact shortfalls.
- [Q = 9](PROOF_NOTE_K6_UNCOND11.md) has minimum base margin **607,999**. Both implementations require a base of at least 2,180,000, `9 * worstRow >= 80000`, `freeSlice >= 80000` and `worstBr > 0`. The smallest row increment is 86,508.

## Evidence and limits

An independent local enumeration using restricted-growth strings and direct pair counting reproduced all 20 relaxed bounds, 15 maximum single-family drops and five sets of Q = 9 coefficients. Independent slice minima allow incompatible choices of P3 and P4. A feasible sample establishes only its own value. No optimum for the covering problem follows.

`bridge_nonneg` and `ge9_nonneg` explicitly require a lower bound on the actual plane sum and an upper bound on the actual loss. The orbit and full-partition reduction, including absent planes, simultaneous line-family intersections and extension to unequal axes remain external. The Q = 9 theorem proves an affine inequality. These calculations do not settle the mixed-prime cases or the separate regime at prime 5.

In isolated copies, stale checksums, a one-unit change to a Lean coefficient after rehashing, an incorrect orbit, a weakened positivity check, a changed axiom set and a reversed expected universal margin each caused exit 1. Partition count, duplicate, overlap and coverage mutations also failed. Both binaries rejected extra arguments. Restoring the old nonnegative-only row test failed the compile-time boundary check.

| Companion stdout | SHA-256 |
| --- | --- |
| `verify_k6_ge6_bell6.cpp` | `00319ffac2b95bd0587cc04fcb084e5e735665a02248d40282e30b178ffe939f` |
| `verify_k6_ge9_bell6.cpp` | `86d33a28eaaaacd7b776947136e725abcfe592bea168bf105abb4bfd05ffad3c` |

Only local macOS verification was in scope. No push, hosted workflow run or Linux compiler check was performed.
