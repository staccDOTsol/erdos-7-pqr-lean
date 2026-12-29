# The `p_1 = 5` Regime for Erdos Problem #7 (`k = 6`): `u(5 * p_1 * p_2 * p_3 * p_4 * p_5)`

- Author: `@staccoverflow`
- License: MIT
- Companion to [Erdos7CyclicK.lean](Erdos7CyclicK.lean) and [PHASE_TRANSITION_3QRST.md](PHASE_TRANSITION_3QRST.md).

## Why `p_1 = 5` (`q_0 = 4`) Leaves the Pure `k = 6` Cyclic Regime

For `k = 6`, the canonical cyclic-index witness of [Erdos7CyclicK.lean](Erdos7CyclicK.lean) assigns coordinate values in `{0, 1, 2, 3, 4}` (shifted from `{1, 2, 3, 4, 5}`). That fits inside `[0, q_i)` iff `p_i >= 6` (`q_i >= 5`).

When `p_0 = 5` (`q_0 = 4`), coordinate `0` has only `4` available values `{0, 1, 2, 3}`. By pigeonhole on the `5` size-2 flats `(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)`, **at least two size-2 flats containing coordinate `0` must share the same `x_0` value**.

## Exact Witness and Redundancy-Avoidance Trick

Assume `q_0 = 4` and `q_1 <= q_2 <= q_3 <= q_4 <= q_5` with `q_4, q_5 >= 6` (which holds for all distinct primes `5 < p_1 < p_2 < p_3 < p_4 < p_5`, since `p_4 >= 17, p_5 >= 19`).

1. Start from the canonical `57`-flat cyclic-index witness in `{0, 1, 2, 3, 4}^6`.
2. Merge `(0, 5)` onto `x_0 = 3` (colliding with `(0, 4) = (3, 0)`): set `(0, 5) = (3, 0)`.
   - Notice: a naive remap `(0, 5): (4, 0) -> (3, 0)` also leaves `(0, 4, 5) = (3, 4, 0)` overlapping `(0, 5)` inside `x_0 = 3`, **doubling** the excess to `2 * cyclic_IE(q_1, q_2, q_3)` (`+218` on `(4, 5, 5, 5, 5, 5)`).
3. **Avoid the double penalty** by lifting `(0, 4, 5)` to `(3, 5, 5)` using the unused 6th value `5` on coordinates `4` and `5` (valid whenever `q_4, q_5 >= 6`).
   - Now `(0, 4, 5)` is completely disjoint from `(0, 4)`, `(0, 5)`, and every other flat in the cyclic packing!
   - The **only** pairwise collision in the entire `57`-flat witness is `(0, 4) cap (0, 5)` (`x_0 = 3, x_4 = 0, x_5 = 0`), whose uncovered count inside `{1, 2, 3}` is exactly `cyclic_IE(q_1, q_2, q_3) = q_1 * q_2 * q_3 - q_1 - q_2 - q_3 - 1`.

## Upper-Bound Formula & Exact Brute-Force Verification

For all pairwise coprime `p_0 = 5`, `p_1..p_5` with `5 <= q_1 <= q_2 <= q_3 <= q_4 <= q_5` and `q_4, q_5 >= 6`:

```text
u(5 * p_1 * p_2 * p_3 * p_4 * p_5)
  <= cyclic_IE(4, q_1, q_2, q_3, q_4, q_5) + cyclic_IE(q_1, q_2, q_3)
```

where `cyclic_IE(q_1, q_2, q_3) = q_1 * q_2 * q_3 - q_1 - q_2 - q_3 - 1`.

Exact brute-force verification on `(q_0..q_5) = (4, 5, 5, 5, 6, 6)` (`18,000` points):

- `cyclic_IE(4, 5, 5, 5, 6, 6) = 5,897`
- `cyclic_IE(5, 5, 5) = 109`
- Predicted `5,897 + 109 = 6,006`
- Exact brute-force uncovered count of the witness = **`6,006`** (**`diff = +0`**)
- Naive remap comparison on `(4, 5, 5, 5, 5, 5)` (`cyclic_IE = 3,095`):
  - `x_0: 4 -> 0`: `3,489` (`+394`)
  - `x_0: 4 -> 1`: `3,419` (`+324`)
  - `x_0: 4 -> 2`: `3,361` (`+266`)
  - `x_0: 4 -> 3`: `3,313` (`+218 = 2 * 109`)
  - lifting `(0, 4, 5) -> (3, 3, 4)`: `3,228` (`+133`)

## Honest Scope Note

This note establishes the exact upper-bound witness and verifies it by exhaustive enumeration on `(4, 5, 5, 5, 6, 6)`. Proving the matching general lower bound `u(5 * p_1 * p_2 * p_3 * p_4 * p_5) >= cyclic_IE(4, q_1..q_5) + cyclic_IE(q_1, q_2, q_3)` in Lean 4 remains open.
