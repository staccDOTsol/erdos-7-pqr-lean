# Phase Transition in u(3 * q * r * s * t) (Erdos Problem #7)

Brief note documenting the structural phase transition observed in the 5-factor case with `p_0 = 3` (`q_0 = 2`) and `5 <= q <= r <= s <= t` (`q_1 = q - 1 <= q_2 = r - 1 <= q_3 = s - 1 <= q_4 = t - 1`, all `q_i >= 4`).

- Author: `@staccoverflow`
- Status: exact leading-order transition and finite witness measurements (not yet formalized in Lean).

## Mechanism

In the 5D CRT box `S = {1, 2} x {1..q_1} x {1..q_2} x {1..q_3} x {1..q_4}`, the `26` flats decompose into `11` flats not containing coordinate `0` and `15` flats containing coordinate `0`.

In particular, the `4` size-2 flats `{0, 1}, {0, 2}, {0, 3}, {0, 4}` must partition between the two slices `x_0 = 1` and `x_0 = 2`:

1. **`(2, 2)` split** (rearrangement minimum `{1, 4} | {2, 3}`):
   Creates two 2D conflict planes of sizes `q_2 * q_3` and `q_1 * q_4`, giving leading quadratic excess:
   ```text
   q_1 * q_4 + q_2 * q_3
   ```
   (over the `k = 5` disjoint-pair baseline `B(q) = prod(q_i) - sum_{|B| >= 2} prod_{l notin B}(q_l) + 3 * sum(q_i) + 10`).

2. **`(1, 3)` split** (`{1} | {2, 3, 4}`):
   Creates three 2D conflict planes inside slice `x_0 = 2` of sizes `q_1 * q_2`, `q_1 * q_3`, and `q_1 * q_4`, giving leading quadratic excess:
   ```text
   q_1 * (q_2 + q_3 + q_4)
   ```

## Exact Leading Crossover

Comparing the two quadratic terms:

```text
q_1 * (q_2 + q_3 + q_4) < q_1 * q_4 + q_2 * q_3
  <=> q_1 * (q_2 + q_3) < q_2 * q_3
  <=> 1 / (q - 1) > 1 / (r - 1) + 1 / (s - 1)
```

For example, for `(3, 5, 11, 13, 17)` (`q_1..q_4 = 4, 10, 12, 16`), the `(1, 3)` split gives leading quadratic excess `4 * 38 = 152`, strictly smaller than the `(2, 2)` split `64 + 120 = 184`.

Unlike `k = 4` (`Erdos7_3qrs.lean`, where `u(3 * q * r * s)` has the single uniform formula with excess `q + 2` for all `5 <= q <= r <= s`), `u(3 * q * r * s * t)` changes regime across this boundary.

## Measured Finite Values (`(2, 2)` regime)

| `(3, q, r, s, t)` | `q_1..q_4` | Baseline `B(q)` | Best witness | Excess | `q_1*q_4 + q_2*q_3` |
| :--- | :--- | ---: | ---: | ---: | ---: |
| `(3, 5, 5, 5, 5)` | `(4, 4, 4, 4)` | `-19` | `53` | `72` | `32` |
| `(3, 7, 7, 7, 7)` | `(6, 6, 6, 6)` | `1093` | `1231` | `138` | `72` |
| `(3, 7, 7, 7, 9)` | `(6, 6, 6, 8)` | `1633` | `1791` | `158` | `84` |
| `(3, 7, 7, 9, 9)` | `(6, 6, 8, 8)` | `2401` | `2575` | `174` | `96` |
| `(3, 7, 9, 9, 9)` | `(6, 8, 8, 8)` | `3485` | `3679` | `194` | `108` |

(The `q_1 = 6` rows use the clean explicit `(2, 2)` construction with all `11` non-`0` flats following the cyclic-index rule of `Erdos7CyclicK.lean` in `{2, 3, 4}` and distinct fresh values in `{5, 6}` on the cross size-3 flats; they are upper bounds.)
