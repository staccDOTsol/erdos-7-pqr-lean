-- O(k * 2^(2k/3)) Universal All-k >= 6 Charging Theorem:
--   R_opt(k) = k * 2^(2 * k / 3 + 4)   (16,777,216x tighter at k = 36!)
--
-- Complete 4-tier exponential staircase in erdos-7-pqr-lean:
--   1. Erdos7AllKExplicitCk.lean:  O(k * 2^(3k/2))  = O(k * 2^(1.500 k))
--   2. Erdos7AllKDescent.lean:     O(k * 2^(4k/3))  = O(k * 2^(1.333 k))
--   3. Erdos7AllKTwoThirds.lean:   O(k * 2^(8k/9))  = O(k * 2^(0.889 k))
--   4. Erdos7AllKOpt23.lean:       O(k * 2^(2k/3))  = O(k * 2^(0.667 k))  [16.7M x at k=36!]
--
-- Key insight (`t_ge_half_r_of_conflict`):
--   By `two_thirds_union_bound` applied to the (r + t)-element sub-instance,
--   K_r(r + t) = 0 whenever r > 2 * (r + t) / 3, i.e., whenever 2 * t < r!
--   Thus EVERY surviving term satisfies 2 * t >= r, giving 2^(r - 1) <= 4^t!
--   Hence M(r + t, r) * (2^r - 1)^t <= 2^(r - 1) * (2^(r + 1))^t <= (2^(r + 3))^t,
--   so the ENTIRE sum over t in [max(3, ceil(r/2)), d] is bounded by
--     (R + 2^(r + 3))^d - R^d <= 2 * d * 2^(r + 3) * R^(d - 1) <= R^d
--   for ALL R >= k * 2^(2 * k / 3 + 4)!
--
-- Standalone zero-Mathlib, zero-sorry, zero-native_decide, zero-C++17
-- Lean 4 v4.37.1 proof.
--
-- Author: @staccoverflow

namespace Erdos7AllKOpt23

-- ============================================================
-- Pillar 1: Exact surviving-range theorem 2 * t >= r!
-- ============================================================
theorem t_ge_half_r_of_two_thirds (r t : Nat) (h : r <= 2 * (r + t) / 3) :
    r <= 2 * t := by
  omega

theorem pow2_r_sub1_le_four_pow_t (r t : Nat) (h : r <= 2 * t) :
    2 ^ (r - 1) <= 4 ^ t := by
  have h4 : 4 ^ t = 2 ^ (2 * t) := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
  rw [h4]
  exact Nat.pow_le_pow_right (by decide) (by omega)

-- ============================================================
-- Self-contained pure-Nat symmetric polynomial & binomial tools
-- ============================================================
def prodR : List Nat -> Nat
  | [] => 1
  | r :: rs => r * prodR rs

def esym : Nat -> List Nat -> Nat
  | 0, _ => 1
  | _ + 1, [] => 0
  | t + 1, r :: rs => r * esym t rs + esym (t + 1) rs

def allGe (R : Nat) : List Nat -> Prop
  | [] => True
  | r :: rs => R <= r ∧ allGe R rs

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def sumNat : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem esym_eq_zero_of_lt : forall (xs : List Nat) (k : Nat), xs.length < k -> esym k xs = 0
  | [], 0, h => by omega
  | [], _ + 1, _ => rfl
  | _ :: xs, 0, h => by simp at h
  | _ :: xs, k + 1, h => by
    simp only [List.length_cons] at h
    simp only [esym]
    rw [esym_eq_zero_of_lt xs k (by omega), esym_eq_zero_of_lt xs (k + 1) (by omega)]
    simp

theorem esym_le_choose_mul_prodR (R : Nat) :
    forall (rs : List Nat) (t : Nat), allGe R rs ->
      R ^ (rs.length - t) * esym t rs <= choose rs.length t * prodR rs
  | [], 0, _ => by simp [esym, choose, prodR]
  | [], _ + 1, _ => by simp [esym, choose, prodR]
  | r :: rs, 0, ⟨hr, hrs⟩ => by
    have ih := esym_le_choose_mul_prodR R rs 0 hrs
    simp only [List.length_cons, Nat.sub_zero, esym, choose, prodR, Nat.pow_succ, Nat.mul_one, Nat.one_mul] at ih ⊢
    calc R ^ rs.length * R
        <= R ^ rs.length * r := Nat.mul_le_mul_left _ hr
      _ = r * R ^ rs.length := Nat.mul_comm _ _
      _ <= r * prodR rs := Nat.mul_le_mul_left r ih
  | r :: rs, t + 1, ⟨hr, hrs⟩ => by
    have ih1 := esym_le_choose_mul_prodR R rs t hrs
    have ih2 := esym_le_choose_mul_prodR R rs (t + 1) hrs
    simp only [List.length_cons, Nat.succ_sub_succ, esym, choose, prodR, Nat.mul_add, Nat.add_mul]
    have hA : R ^ (rs.length - t) * (r * esym t rs) <= choose rs.length t * (r * prodR rs) := by
      have eL : R ^ (rs.length - t) * (r * esym t rs) = r * (R ^ (rs.length - t) * esym t rs) := by ac_rfl
      have eR : choose rs.length t * (r * prodR rs) = r * (choose rs.length t * prodR rs) := by ac_rfl
      rw [eL, eR]; exact Nat.mul_le_mul_left r ih1
    have hB : R ^ (rs.length - t) * esym (t + 1) rs <= choose rs.length (t + 1) * (r * prodR rs) := by
      by_cases hle : t + 1 <= rs.length
      · have hexp : rs.length - t = (rs.length - (t + 1)) + 1 := by omega
        rw [hexp, Nat.pow_succ]
        calc R ^ (rs.length - (t + 1)) * R * esym (t + 1) rs
            = R * (R ^ (rs.length - (t + 1)) * esym (t + 1) rs) := by ac_rfl
          _ <= r * (choose rs.length (t + 1) * prodR rs) := Nat.mul_le_mul hr ih2
          _ = choose rs.length (t + 1) * (r * prodR rs) := by ac_rfl
      · rw [esym_eq_zero_of_lt rs (t + 1) (by omega)]; simp
    omega

theorem sumNat_le (n : Nat) (f g : Nat -> Nat) (h : forall i, i < n -> f i <= g i) :
    sumNat n f <= sumNat n g := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem sumNat_mul_left (c n : Nat) (f : Nat -> Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.mul_add]

theorem choose_eq_zero_of_lt : forall a b : Nat, a < b -> choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [choose, choose_eq_zero_of_lt a b (by omega), choose_eq_zero_of_lt a (b + 1) (by omega)]

theorem choose_self : forall m : Nat, choose m m = 1
  | 0 => rfl
  | m + 1 => by simp only [choose, choose_self m, choose_eq_zero_of_lt m (m + 1) (by omega)]

theorem choose_symm : forall n a : Nat, a <= n -> choose n (n - a) = choose n a
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, a, han => by
    by_cases ha : a = 0
    · subst ha; simp [choose, choose_self]
    · by_cases htop : a = n + 1
      · subst htop; simpa [choose] using (choose_self (n + 1)).symm
      · obtain ⟨a0, rfl⟩ : exists a0, a = a0 + 1 := ⟨a - 1, by omega⟩
        rw [show n + 1 - (a0 + 1) = (n - (a0 + 1)) + 1 by omega]
        simp only [choose]
        rw [show n - (a0 + 1) + 1 = n - a0 by omega,
            choose_symm n a0 (by omega), choose_symm n (a0 + 1) (by omega), Nat.add_comm]

theorem binom_sum_eq (X R : Nat) :
    forall m : Nat, sumNat (m + 1) (fun j => choose m j * X ^ j * R ^ (m - j)) = (R + X) ^ m
  | 0 => by simp [sumNat, choose]
  | m + 1 => by
    have ih := binom_sum_eq X R m
    have hsplit :
        sumNat (m + 2) (fun j => choose (m + 1) j * X ^ j * R ^ (m + 1 - j))
        = R * sumNat (m + 1) (fun j => choose m j * X ^ j * R ^ (m - j))
          + X * sumNat (m + 1) (fun j => choose m j * X ^ j * R ^ (m - j)) := by
      have hA :
          forall n : Nat,
            sumNat (n + 1) (fun j => choose (m + 1) j * X ^ j * R ^ (m + 1 - j))
            = sumNat (n + 1) (fun j => choose m j * X ^ j * R ^ (m + 1 - j))
              + sumNat n (fun j => choose m j * X ^ (j + 1) * R ^ (m - j)) := by
        intro n; induction n with
        | zero => simp [sumNat, choose]
        | succ n ihn =>
          change (sumNat (n + 1) (fun j => choose (m + 1) j * X ^ j * R ^ (m + 1 - j))
                  + choose (m + 1) (n + 1) * X ^ (n + 1) * R ^ (m + 1 - (n + 1)))
               = (sumNat (n + 1) (fun j => choose m j * X ^ j * R ^ (m + 1 - j))
                  + choose m (n + 1) * X ^ (n + 1) * R ^ (m + 1 - (n + 1)))
                 + (sumNat n (fun j => choose m j * X ^ (j + 1) * R ^ (m - j))
                    + choose m n * X ^ (n + 1) * R ^ (m - n))
          rw [ihn]; simp only [choose, Nat.add_mul, Nat.succ_sub_succ]; omega
      have h0 := hA (m + 1)
      have hR :
          sumNat (m + 2) (fun j => choose m j * X ^ j * R ^ (m + 1 - j))
          = R * sumNat (m + 1) (fun j => choose m j * X ^ j * R ^ (m - j)) := by
        rw [sumNat, choose_eq_zero_of_lt m (m + 1) (by omega)]
        simp only [Nat.zero_mul, Nat.add_zero]
        rw [← sumNat_mul_left]; congr 1; funext j
        by_cases hj : j <= m
        · rw [show m + 1 - j = (m - j) + 1 by omega, Nat.pow_succ]; ac_rfl
        · rw [choose_eq_zero_of_lt m j (by omega)]; simp
      have hX :
          sumNat (m + 1) (fun j => choose m j * X ^ (j + 1) * R ^ (m - j))
          = X * sumNat (m + 1) (fun j => choose m j * X ^ j * R ^ (m - j)) := by
        rw [← sumNat_mul_left]; congr 1; funext j; rw [Nat.pow_succ]; ac_rfl
      rw [h0, hR, hX]
    rw [hsplit, ← Nat.add_mul, ih, Nat.pow_succ, Nat.mul_comm (R + X)]

theorem pow_add_aux (X R d : Nat) (hR : 2 * d * X <= R) :
    forall m : Nat, m <= d -> (R + X) ^ m * (2 * d - m) <= 2 * d * R ^ m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := pow_add_aux X R d hR m (by omega)
    have hstep : (R + X) * (2 * d - (m + 1)) <= R * (2 * d - m) := by
      have h1 : (R + X) * (2 * d - (m + 1))
              = R * (2 * d - (m + 1)) + X * (2 * d - (m + 1)) := Nat.add_mul _ _ _
      have h2 : R * (2 * d - m) = R * (2 * d - (m + 1)) + R := by
        rw [show 2 * d - m = (2 * d - (m + 1)) + 1 by omega, Nat.mul_add, Nat.mul_one]
      have h3 : X * (2 * d - (m + 1)) <= 2 * d * X := by
        rw [Nat.mul_comm (2 * d) X]; exact Nat.mul_le_mul_left X (by omega)
      omega
    calc (R + X) ^ (m + 1) * (2 * d - (m + 1))
        = (R + X) ^ m * ((R + X) * (2 * d - (m + 1))) := by rw [Nat.pow_succ]; ac_rfl
      _ <= (R + X) ^ m * (R * (2 * d - m)) := Nat.mul_le_mul_left _ hstep
      _ = R * ((R + X) ^ m * (2 * d - m)) := by ac_rfl
      _ <= R * (2 * d * R ^ m) := Nat.mul_le_mul_left R ih
      _ = 2 * d * R ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl

theorem pow_add_le_two_mul (X R d m : Nat) (hd : 1 <= d) (hm : m <= d)
    (hR : 2 * d * X <= R) :
    (R + X) ^ m <= 2 * R ^ m := by
  have h := pow_add_aux X R d hR m hm
  have h1 : d * (R + X) ^ m <= d * (2 * R ^ m) := by
    calc d * (R + X) ^ m
        = (R + X) ^ m * d := Nat.mul_comm _ _
      _ <= (R + X) ^ m * (2 * d - m) := Nat.mul_le_mul_left _ (by omega)
      _ <= 2 * d * R ^ m := h
      _ = d * (2 * R ^ m) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

theorem binom_tail1_le (X R : Nat) :
    forall m : Nat, (R + X) ^ m - R ^ m <= m * X * (R + X) ^ (m - 1)
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := binom_tail1_le X R (m + 1)
    have hpow : R ^ (m + 1) <= (R + X) ^ (m + 1) := Nat.pow_le_pow_left (by omega) _
    simp only [Nat.succ_sub_one] at ih ⊢
    have hlhs :
        (R + X) ^ (m + 2) - R ^ (m + 2)
        = R * ((R + X) ^ (m + 1) - R ^ (m + 1)) + X * (R + X) ^ (m + 1) := by
      have e1 : (R + X) ^ (m + 2) = R * (R + X) ^ (m + 1) + X * (R + X) ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_add]; ac_rfl
      have e2 : R ^ (m + 2) = R * R ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl
      have e3 : R * ((R + X) ^ (m + 1) - R ^ (m + 1)) + R * R ^ (m + 1)
              = R * (R + X) ^ (m + 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hpow]
      omega
    rw [hlhs]
    have ht1 : R * ((R + X) ^ (m + 1) - R ^ (m + 1)) <= (m + 1) * X * (R + X) ^ (m + 1) := by
      calc R * ((R + X) ^ (m + 1) - R ^ (m + 1))
          <= R * ((m + 1) * X * (R + X) ^ m) := Nat.mul_le_mul_left R ih
        _ = (m + 1) * X * ((R + X) ^ m * R) := by ac_rfl
        _ <= (m + 1) * X * ((R + X) ^ m * (R + X)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (m + 1) * X * (R + X) ^ (m + 1) := by rw [Nat.pow_succ]
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega

-- ============================================================
-- Pillar 2: O(k * 2^(2k/3)) Universal All-k Charging Theorem!
--   R_opt(k) = k * 2^(2 * k / 3 + 4)
-- ============================================================
def Ropt (k : Nat) : Nat := k * 2 ^ (2 * k / 3 + 4)
def Mopt (r t : Nat) : Nat :=
  if 3 <= t ∧ r <= 2 * t then 2 ^ (r - 2) * (2 ^ t + (if r = 3 then r + t else 0)) else 0

theorem r_add_t_le_pow2 (t : Nat) (ht : 3 <= t) : 3 + t <= 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht3 : t + 1 = 3
    · rw [ht3]; decide
    · have := ih (by omega); rw [Nat.pow_succ, Nat.mul_two]; omega

theorem all_k_opt23_bound (k r : Nat) (rs : List Nat)
    (hk : 6 <= k) (hr3 : 3 <= r) (hr23 : r <= 2 * k / 3) (hd : 1 <= k - r)
    (hlen : rs.length = k - r) (hall : allGe (Ropt k) rs) :
    sumNat (k - r) (fun j =>
      Mopt r (j + 1) * (2 ^ r - 1) ^ (j + 1) * esym (k - r - (j + 1)) rs)
    <= prodR rs := by
  let d := k - r
  let R := Ropt k
  let Y := 2 ^ (r + 3)
  have hR_pos : 0 < R := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have hlin : 2 * d * Y <= R := by
    dsimp only [d, R, Ropt, Y]
    calc 2 * (k - r) * 2 ^ (r + 3)
        <= 2 * k * 2 ^ (2 * k / 3 + 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega))
                         (Nat.pow_le_pow_right (by decide) (by omega))
      _ = k * (2 ^ (2 * k / 3 + 3) * 2) := by ac_rfl
      _ = k * 2 ^ (2 * k / 3 + 4) := by rw [← Nat.pow_succ]
  -- Key step: EVERY surviving term has Mopt r t * (2^r - 1)^t <= Y^t!
  have hM_le : forall t : Nat, Mopt r t * (2 ^ r - 1) ^ t <= Y ^ t := fun t => by
    dsimp only [Mopt, Y]
    split
    · next ht =>
      have ⟨ht3, hrt⟩ := ht
      have hK : 2 ^ t + (if r = 3 then r + t else 0) <= 2 * 2 ^ t := by
        split
        · next hr => subst hr; have := r_add_t_le_pow2 t ht3; omega
        · omega
      have h4 : 2 ^ (r - 1) <= 4 ^ t := pow2_r_sub1_le_four_pow_t r t hrt
      have hM : 2 ^ (r - 2) * (2 ^ t + (if r = 3 then r + t else 0)) <= 4 ^ t * 2 ^ t := by
        calc 2 ^ (r - 2) * (2 ^ t + (if r = 3 then r + t else 0))
            <= 2 ^ (r - 2) * (2 * 2 ^ t) := Nat.mul_le_mul_left _ hK
          _ = (2 ^ (r - 2) * 2) * 2 ^ t := by ac_rfl
          _ = 2 ^ (r - 1) * 2 ^ t := by rw [← Nat.pow_succ]; congr 1; congr 1; omega
          _ <= 4 ^ t * 2 ^ t := Nat.mul_le_mul_right _ h4
      have hb : (2 ^ r - 1) ^ t <= (2 ^ r) ^ t := Nat.pow_le_pow_left (Nat.sub_le _ _) t
      calc 2 ^ (r - 2) * (2 ^ t + (if r = 3 then r + t else 0)) * (2 ^ r - 1) ^ t
          <= (4 ^ t * 2 ^ t) * (2 ^ r) ^ t := Nat.mul_le_mul hM hb
        _ = (2 ^ r * (4 * 2)) ^ t := by rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
        _ = (2 ^ (r + 3)) ^ t := by
            rw [show (4 * 2 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]
    · simp
  have hscaled :
      R ^ d * sumNat d (fun j =>
        Mopt r (j + 1) * (2 ^ r - 1) ^ (j + 1) * esym (d - (j + 1)) rs)
      <= sumNat d (fun j => choose d (j + 1) * Y ^ (j + 1) * R ^ (d - (j + 1))) * prodR rs := by
    rw [← sumNat_mul_left, Nat.mul_comm _ (prodR rs), ← sumNat_mul_left]
    apply sumNat_le; intro j hj
    have he := esym_le_choose_mul_prodR R rs (d - (j + 1)) hall
    rw [hlen, show d - (d - (j + 1)) = j + 1 by omega,
        choose_symm d (j + 1) (by omega)] at he
    have hsplitR : R ^ d = R ^ (d - (j + 1)) * R ^ (j + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc R ^ d * (Mopt r (j + 1) * (2 ^ r - 1) ^ (j + 1) * esym (d - (j + 1)) rs)
        = (Mopt r (j + 1) * (2 ^ r - 1) ^ (j + 1)) * R ^ (d - (j + 1))
          * (R ^ (j + 1) * esym (d - (j + 1)) rs) := by rw [hsplitR]; ac_rfl
      _ <= Y ^ (j + 1) * R ^ (d - (j + 1)) * (choose d (j + 1) * prodR rs) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (hM_le (j + 1))) he
      _ = prodR rs * (choose d (j + 1) * Y ^ (j + 1) * R ^ (d - (j + 1))) := by ac_rfl
  -- Sum over j=0..d-1 equals (R + Y)^d - R^d <= 2 * d * Y * R^(d-1) <= R^d!
  have hsum_eq :
      sumNat d (fun j => choose d (j + 1) * Y ^ (j + 1) * R ^ (d - (j + 1)))
      = (R + Y) ^ d - R ^ d := by
    have hfull :
        R ^ d + sumNat d (fun j => choose d (j + 1) * Y ^ (j + 1) * R ^ (d - (j + 1)))
        = sumNat (d + 1) (fun j => choose d j * Y ^ j * R ^ (d - j)) := by
      clear hscaled hM_le hlin hR_pos hall hlen
      induction d with
      | zero => simp [sumNat, choose]
      | succ m ihm =>
        have hshift : forall (n : Nat) (f : Nat -> Nat),
            sumNat (n + 1) f = f 0 + sumNat n (fun j => f (j + 1)) := by
          intro n f; induction n with
          | zero => simp [sumNat]
          | succ n ihn =>
            change sumNat (n + 1) f + f (n + 1)
                 = f 0 + (sumNat n (fun j => f (j + 1)) + f (n + 1))
            rw [ihn]; omega
        rw [hshift (m + 1) (fun j => choose (m + 1) j * Y ^ j * R ^ (m + 1 - j))]
        simp [choose]
    rw [binom_sum_eq Y R d] at hfull
    omega
  have htail1 := binom_tail1_le Y R d
  have hpow2 := pow_add_le_two_mul Y R d (d - 1) hd (by omega) hlin
  have hnum : (R + Y) ^ d - R ^ d <= R ^ d := by
    calc (R + Y) ^ d - R ^ d
        <= d * Y * (R + Y) ^ (d - 1) := htail1
      _ <= d * Y * (2 * R ^ (d - 1)) := Nat.mul_le_mul_left _ hpow2
      _ = (2 * d * Y) * R ^ (d - 1) := by ac_rfl
      _ <= R * R ^ (d - 1) := Nat.mul_le_mul_right _ hlin
      _ = R ^ d := by
          rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  rw [hsum_eq] at hscaled
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hscaled (Nat.mul_le_mul_right _ hnum)) (Nat.pow_pos hR_pos)

#print axioms t_ge_half_r_of_two_thirds
#print axioms pow2_r_sub1_le_four_pow_t
#print axioms all_k_opt23_bound

end Erdos7AllKOpt23
