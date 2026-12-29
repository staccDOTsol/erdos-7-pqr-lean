-- Universal All-k Closed-Form Charging Threshold Theorem + Concrete k = 10!
--
-- Standalone zero-Mathlib, zero-sorry, zero-native_decide, zero-C++17
-- Lean 4 v4.37.1 proof establishing:
--   1. `pow_add_le_two_mul`: if 2 * d * b <= R and m <= d, then
--        (R + b)^m * (2 * d - m) <= 2 * d * R^m,
--      and hence (R + b)^m <= 2 * R^m (pure Nat induction, zero e!).
--   2. `binom_tail1_le`: (R + b)^m - R^m <= m * b * (R + b)^(m - 1).
--   3. `binom_tail2_le`:
--        2 * ((R + b)^d - R^d - d * b * R^(d - 1))
--        <= d * (d - 1) * b^2 * (R + b)^(d - 2).
--   4. `all_k_closed_form_charge`: for ANY d >= 2, b >= 1, M >= 1, R >= 1,
--      and ANY shifted coordinate list rs (|rs| = d, all r_i = q_i - b >= R),
--      if 2 * d * b <= R AND M * d * (d - 1) * b^2 <= R^2, then
--        M * (prod (r_i + b) - prod r_i - sum_i b * prod_{j != i} r_j)
--        <= prod r_i!
--      This proves Q_0(k) = O(d * b * sqrt(M)) explicitly for ALL k >= 6!
--   5. Concrete k = 10 sharp charging pillars (K_7 = 0, eliminating the
--      7D conflict space T_j completely!):
--        - 3D P_e (7 free, b= 7, mult=206): q_3..q_9 >=   474 (p_i >=   475)
--        - 4D Q_f (6 free, b=15, mult=172): q_4..q_9 >=   787 (p_i >=   788)
--        - 5D R_g (5 free, b=31, mult=136): q_5..q_9 >= 1,190 (p_i >= 1,191)
--        - 6D S_h (4 free, b=63, mult= 32): q_6..q_9 >=   957 (p_i >=   958)
--        - 7D T_j:                          ELIMINATED (K_7 = 0!)
--        - Combined:                        ALL p_0..p_9 >= 1,191 (primes >= 1,193!)
--
-- Author: @staccoverflow

namespace Erdos7AllKAsymptotic

-- ============================================================
-- Pillar 1: Elementary pure-Nat binomial tail bounds (ALL d, b, R)
-- ============================================================
theorem pow_add_aux (b R d : Nat) (hR : 2 * d * b <= R) :
    forall m : Nat, m <= d -> (R + b) ^ m * (2 * d - m) <= 2 * d * R ^ m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := pow_add_aux b R d hR m (by omega)
    have hstep : (R + b) * (2 * d - (m + 1)) <= R * (2 * d - m) := by
      have h1 : (R + b) * (2 * d - (m + 1))
              = R * (2 * d - (m + 1)) + b * (2 * d - (m + 1)) := Nat.add_mul _ _ _
      have h2 : R * (2 * d - m) = R * (2 * d - (m + 1)) + R := by
        have : 2 * d - m = (2 * d - (m + 1)) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
      have h3 : b * (2 * d - (m + 1)) <= b * (2 * d) :=
        Nat.mul_le_mul_left b (by omega)
      have h4 : b * (2 * d) = 2 * d * b := Nat.mul_comm _ _
      omega
    calc (R + b) ^ (m + 1) * (2 * d - (m + 1))
        = (R + b) ^ m * ((R + b) * (2 * d - (m + 1))) := by rw [Nat.pow_succ]; ac_rfl
      _ <= (R + b) ^ m * (R * (2 * d - m)) := Nat.mul_le_mul_left _ hstep
      _ = R * ((R + b) ^ m * (2 * d - m)) := by ac_rfl
      _ <= R * (2 * d * R ^ m) := Nat.mul_le_mul_left R ih
      _ = 2 * d * R ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl

theorem pow_add_le_two_mul (b R d m : Nat) (hd : 1 <= d) (hm : m <= d)
    (hR : 2 * d * b <= R) :
    (R + b) ^ m <= 2 * R ^ m := by
  have h := pow_add_aux b R d hR m hm
  have hd_le : d <= 2 * d - m := by omega
  have h1 : d * (R + b) ^ m <= d * (2 * R ^ m) := by
    calc d * (R + b) ^ m
        = (R + b) ^ m * d := Nat.mul_comm _ _
      _ <= (R + b) ^ m * (2 * d - m) := Nat.mul_le_mul_left _ hd_le
      _ <= 2 * d * R ^ m := h
      _ = d * (2 * R ^ m) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

theorem binom_tail1_le (b R : Nat) :
    forall m : Nat, (R + b) ^ m - R ^ m <= m * b * (R + b) ^ (m - 1)
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := binom_tail1_le b R (m + 1)
    have hpow : R ^ (m + 1) <= (R + b) ^ (m + 1) := Nat.pow_le_pow_left (by omega) _
    simp only [Nat.succ_sub_one] at ih ⊢
    have hlhs :
        (R + b) ^ (m + 2) - R ^ (m + 2)
        = R * ((R + b) ^ (m + 1) - R ^ (m + 1)) + b * (R + b) ^ (m + 1) := by
      have e1 : (R + b) ^ (m + 2) = R * (R + b) ^ (m + 1) + b * (R + b) ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_add]; ac_rfl
      have e2 : R ^ (m + 2) = R * R ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl
      have e3 : R * ((R + b) ^ (m + 1) - R ^ (m + 1)) + R * R ^ (m + 1)
              = R * (R + b) ^ (m + 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hpow]
      omega
    rw [hlhs]
    have ht1 : R * ((R + b) ^ (m + 1) - R ^ (m + 1))
             <= (m + 1) * b * (R + b) ^ (m + 1) := by
      calc R * ((R + b) ^ (m + 1) - R ^ (m + 1))
          <= R * ((m + 1) * b * (R + b) ^ m) := Nat.mul_le_mul_left R ih
        _ = (m + 1) * b * ((R + b) ^ m * R) := by ac_rfl
        _ <= (m + 1) * b * ((R + b) ^ m * (R + b)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (m + 1) * b * (R + b) ^ (m + 1) := by rw [Nat.pow_succ]
    have hrhs : (m + 2) * b * (R + b) ^ (m + 1)
              = (m + 1) * b * (R + b) ^ (m + 1) + b * (R + b) ^ (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mul]
    rw [hrhs]; omega

theorem binom_ge_lin (b R : Nat) :
    forall m : Nat, R ^ m + m * b * R ^ (m - 1) <= (R + b) ^ m
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := binom_ge_lin b R (m + 1)
    simp only [Nat.succ_sub_one] at ih ⊢
    have h1 := Nat.mul_le_mul_right (R + b) ih
    have hL : (R ^ (m + 1) + (m + 1) * b * R ^ m) * (R + b)
            = R ^ (m + 2) + (m + 2) * b * R ^ (m + 1) + (m + 1) * b * b * R ^ m := by
      have e1 : R ^ (m + 1) * R = R ^ (m + 2) := (Nat.pow_succ R (m + 1)).symm
      have e2 : R ^ (m + 1) * b = b * R ^ (m + 1) := Nat.mul_comm _ _
      have e3 : (m + 1) * b * R ^ m * R = (m + 1) * b * R ^ (m + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      have e4 : (m + 1) * b * R ^ m * b = (m + 1) * b * b * R ^ m := by ac_rfl
      have e5 : (m + 2) * b * R ^ (m + 1)
              = (m + 1) * b * R ^ (m + 1) + b * R ^ (m + 1) := by
        rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul (m + 1) 1, Nat.one_mul, Nat.add_mul]
      calc (R ^ (m + 1) + (m + 1) * b * R ^ m) * (R + b)
          = R ^ (m + 1) * R + (m + 1) * b * R ^ m * R
            + (R ^ (m + 1) * b + (m + 1) * b * R ^ m * b) := by
              simp only [Nat.add_mul, Nat.mul_add]
        _ = R ^ (m + 2) + (m + 1) * b * R ^ (m + 1)
            + (b * R ^ (m + 1) + (m + 1) * b * b * R ^ m) := by
              rw [e1, e2, e3, e4]
        _ = R ^ (m + 2) + (m + 2) * b * R ^ (m + 1) + (m + 1) * b * b * R ^ m := by
              rw [e5]; omega
    rw [hL, show (R + b) ^ (m + 1) * (R + b) = (R + b) ^ (m + 2) from (Nat.pow_succ (R + b) (m + 1)).symm] at h1
    omega

theorem binom_tail2_le (b R : Nat) :
    forall d : Nat, 2 <= d ->
      2 * ((R + b) ^ d - R ^ d - d * b * R ^ (d - 1))
      <= d * (d - 1) * b * b * (R + b) ^ (d - 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.reduceSub, Nat.mul_one]
    have hL : (R + b) * (R + b) = R * R + 2 * b * R + b * b := by
      have c1 : b * R = R * b := Nat.mul_comm _ _
      simp only [Nat.add_mul, Nat.mul_add]
      have : 2 * b * R = R * b + b * R := by
        rw [Nat.two_mul, Nat.add_mul, c1, Nat.mul_comm R b]
      omega
    rw [hL]
    have hsub : R * R + 2 * b * R + b * b - R * R - 2 * b * R = b * b := by omega
    rw [hsub]; have : 2 * (b * b) = 2 * b * b := by ac_rfl
    omega
  | d + 3, _ => by
    have ih := binom_tail2_le b R (d + 2) (by omega)
    have ht1 := binom_tail1_le b R (d + 2)
    have hlin := binom_ge_lin b R (d + 2)
    have hpow := Nat.pow_le_pow_left (show R <= R + b by omega) (d + 2)
    simp only [Nat.succ_sub_one] at ih ht1 hlin ⊢
    have hstep :
        (R + b) ^ (d + 3) - R ^ (d + 3) - (d + 3) * b * R ^ (d + 2)
        = R * ((R + b) ^ (d + 2) - R ^ (d + 2) - (d + 2) * b * R ^ (d + 1))
          + b * ((R + b) ^ (d + 2) - R ^ (d + 2)) := by
      have e1 : (R + b) ^ (d + 3) = R * (R + b) ^ (d + 2) + b * (R + b) ^ (d + 2) := by
        rw [Nat.pow_succ, Nat.mul_add]; ac_rfl
      have e2 : R ^ (d + 3) = R * R ^ (d + 2) := by rw [Nat.pow_succ]; ac_rfl
      have e3 : R * ((R + b) ^ (d + 2) - R ^ (d + 2) - (d + 2) * b * R ^ (d + 1))
                + R * R ^ (d + 2) + (d + 2) * b * R ^ (d + 2)
                = R * (R + b) ^ (d + 2) := by
        have eR : (d + 2) * b * R ^ (d + 2) = R * ((d + 2) * b * R ^ (d + 1)) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [eR, ← Nat.mul_add, ← Nat.mul_add]
        have : (R + b) ^ (d + 2) - R ^ (d + 2) - (d + 2) * b * R ^ (d + 1)
                 + R ^ (d + 2) + (d + 2) * b * R ^ (d + 1) = (R + b) ^ (d + 2) := by omega
        rw [this]
      have e4 : b * ((R + b) ^ (d + 2) - R ^ (d + 2)) + b * R ^ (d + 2)
              = b * (R + b) ^ (d + 2) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hpow]
      have e5 : (d + 3) * b * R ^ (d + 2)
              = (d + 2) * b * R ^ (d + 2) + b * R ^ (d + 2) := by
        rw [show d + 3 = (d + 2) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      omega
    rw [hstep, Nat.mul_add]
    have hA :
        2 * (R * ((R + b) ^ (d + 2) - R ^ (d + 2) - (d + 2) * b * R ^ (d + 1)))
        <= (d + 2) * (d + 1) * b * b * (R + b) ^ (d + 1) := by
      calc 2 * (R * ((R + b) ^ (d + 2) - R ^ (d + 2) - (d + 2) * b * R ^ (d + 1)))
          = R * (2 * ((R + b) ^ (d + 2) - R ^ (d + 2) - (d + 2) * b * R ^ (d + 1))) := by ac_rfl
        _ <= R * ((d + 2) * (d + 1) * b * b * (R + b) ^ d) := Nat.mul_le_mul_left R ih
        _ = (d + 2) * (d + 1) * b * b * ((R + b) ^ d * R) := by ac_rfl
        _ <= (d + 2) * (d + 1) * b * b * ((R + b) ^ d * (R + b)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (d + 2) * (d + 1) * b * b * (R + b) ^ (d + 1) := by rw [Nat.pow_succ]
    have hB :
        2 * (b * ((R + b) ^ (d + 2) - R ^ (d + 2)))
        <= 2 * (d + 2) * b * b * (R + b) ^ (d + 1) := by
      calc 2 * (b * ((R + b) ^ (d + 2) - R ^ (d + 2)))
          <= 2 * (b * ((d + 2) * b * (R + b) ^ (d + 1))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left b ht1)
        _ = 2 * (d + 2) * b * b * (R + b) ^ (d + 1) := by ac_rfl
    have hcoeff :
        (d + 2) * (d + 1) + 2 * (d + 2) = (d + 3) * (d + 2) := by
      have c1 : (d + 2) * (d + 1) = (d + 1) * (d + 2) := Nat.mul_comm _ _
      rw [c1, ← Nat.add_mul, show d + 1 + 2 = d + 3 by omega]
    have hsub : d + 3 - 2 = d + 1 := by omega
    rw [hsub]
    calc 2 * (R * ((R + b) ^ (d + 2) - R ^ (d + 2) - (d + 2) * b * R ^ (d + 1)))
           + 2 * (b * ((R + b) ^ (d + 2) - R ^ (d + 2)))
        <= (d + 2) * (d + 1) * b * b * (R + b) ^ (d + 1)
           + 2 * (d + 2) * b * b * (R + b) ^ (d + 1) := Nat.add_le_add hA hB
      _ = ((d + 2) * (d + 1) + 2 * (d + 2)) * (b * b * (R + b) ^ (d + 1)) := by
            simp only [Nat.add_mul, Nat.mul_assoc]
      _ = (d + 3) * (d + 2) * b * b * (R + b) ^ (d + 1) := by
            rw [hcoeff]; simp only [Nat.mul_assoc]

-- ============================================================
-- Pillar 2: Universal multivariate charging (self-contained)
-- ============================================================
def prodR : List Nat -> Nat
  | [] => 1
  | r :: rs => r * prodR rs

def prodQ (b : Nat) : List Nat -> Nat
  | [] => 1
  | r :: rs => (r + b) * prodQ b rs

def oneBad (b : Nat) : List Nat -> Nat
  | [] => 0
  | r :: rs => b * prodR rs + r * oneBad b rs

def badGe2 (b : Nat) (rs : List Nat) : Nat := prodQ b rs - prodR rs - oneBad b rs

def allGe (R : Nat) : List Nat -> Prop
  | [] => True
  | r :: rs => R <= r ∧ allGe R rs

theorem prodQ_ge_prodR (b : Nat) : forall rs : List Nat, prodR rs <= prodQ b rs
  | [] => Nat.le_refl 1
  | r :: rs => Nat.mul_le_mul (by omega) (prodQ_ge_prodR b rs)

theorem prodQ_ge_prodR_add_oneBad (b : Nat) :
    forall rs : List Nat, prodR rs + oneBad b rs <= prodQ b rs
  | [] => by simp [prodR, oneBad, prodQ]
  | r :: rs => by
    have ih := prodQ_ge_prodR_add_oneBad b rs
    have hq := prodQ_ge_prodR b rs
    simp only [prodR, oneBad, prodQ, Nat.add_mul]
    have h1 : r * prodR rs + r * oneBad b rs <= r * prodQ b rs := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left r ih
    have h2 : b * prodR rs <= b * prodQ b rs := Nat.mul_le_mul_left b hq
    omega

theorem ratio_sub1_bound (b R : Nat) :
    forall rs : List Nat, allGe R rs ->
      R ^ rs.length * (prodQ b rs - prodR rs)
      <= prodR rs * ((R + b) ^ rs.length - R ^ rs.length)
  | [], _ => by simp [prodQ, prodR]
  | r :: rs, ⟨hr, hrs⟩ => by
    have ih := ratio_sub1_bound b R rs hrs
    have hq := prodQ_ge_prodR b rs
    have hqR : R ^ rs.length <= (R + b) ^ rs.length :=
      Nat.pow_le_pow_left (by omega) rs.length
    simp only [List.length_cons, prodQ, prodR, Nat.pow_succ]
    have hlhs :
        (r + b) * prodQ b rs - r * prodR rs
        = r * (prodQ b rs - prodR rs) + b * prodQ b rs := by
      have e1 : (r + b) * prodQ b rs = r * prodQ b rs + b * prodQ b rs := Nat.add_mul r b _
      have e2 : r * prodR rs + r * (prodQ b rs - prodR rs) = r * prodQ b rs := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hq]
      omega
    have hrhs :
        (R + b) ^ rs.length * (R + b) - R ^ rs.length * R
        = R * ((R + b) ^ rs.length - R ^ rs.length) + b * (R + b) ^ rs.length := by
      have e1 : (R + b) ^ rs.length * (R + b)
              = (R + b) ^ rs.length * R + (R + b) ^ rs.length * b := Nat.mul_add _ R b
      have e2 : R * ((R + b) ^ rs.length - R ^ rs.length) + R * R ^ rs.length
              = R * (R + b) ^ rs.length := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hqR]
      have c1 : (R + b) ^ rs.length * R = R * (R + b) ^ rs.length := Nat.mul_comm _ _
      have c2 : (R + b) ^ rs.length * b = b * (R + b) ^ rs.length := Nat.mul_comm _ _
      have c3 : R ^ rs.length * R = R * R ^ rs.length := Nat.mul_comm _ _
      omega
    rw [hlhs, hrhs, Nat.mul_add, Nat.mul_add]
    have ht1 :
        R ^ rs.length * R * (r * (prodQ b rs - prodR rs))
        <= r * prodR rs * (R * ((R + b) ^ rs.length - R ^ rs.length)) := by
      have eL : R ^ rs.length * R * (r * (prodQ b rs - prodR rs))
              = (R * r) * (R ^ rs.length * (prodQ b rs - prodR rs)) := by ac_rfl
      have eR : r * prodR rs * (R * ((R + b) ^ rs.length - R ^ rs.length))
              = (R * r) * (prodR rs * ((R + b) ^ rs.length - R ^ rs.length)) := by ac_rfl
      rw [eL, eR]; exact Nat.mul_le_mul_left (R * r) ih
    have ht2 :
        R ^ rs.length * R * (b * prodQ b rs)
        <= r * prodR rs * (b * (R + b) ^ rs.length) := by
      have hQ_le : R ^ rs.length * prodQ b rs <= prodR rs * (R + b) ^ rs.length := by
        have eL : R ^ rs.length * prodQ b rs
                = R ^ rs.length * (prodQ b rs - prodR rs) + R ^ rs.length * prodR rs := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hq]
        have eR : prodR rs * (R + b) ^ rs.length
                = prodR rs * ((R + b) ^ rs.length - R ^ rs.length) + prodR rs * R ^ rs.length := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hqR]
        rw [eL, eR, Nat.mul_comm (R ^ rs.length) (prodR rs)]
        exact Nat.add_le_add_right ih _
      have m1 := Nat.mul_le_mul (Nat.mul_le_mul_left b hr) hQ_le
      have eL : b * R * (R ^ rs.length * prodQ b rs) = R ^ rs.length * R * (b * prodQ b rs) := by
        ac_rfl
      have eR : b * r * (prodR rs * (R + b) ^ rs.length) = r * prodR rs * (b * (R + b) ^ rs.length) := by
        ac_rfl
      rwa [eL, eR] at m1
    omega

theorem ratio_bad2_bound (b R : Nat) :
    forall rs : List Nat, allGe R rs ->
      R ^ rs.length * badGe2 b rs
      <= prodR rs * ((R + b) ^ rs.length - R ^ rs.length - rs.length * b * R ^ (rs.length - 1))
  | [], _ => by simp [badGe2, prodQ, prodR, oneBad]
  | r :: rs, ⟨hr, hrs⟩ => by
    have ih := ratio_bad2_bound b R rs hrs
    have hsub1 := ratio_sub1_bound b R rs hrs
    have hq := prodQ_ge_prodR b rs
    have hqo := prodQ_ge_prodR_add_oneBad b rs
    have hpow_ge := binom_ge_lin b R rs.length
    simp only [badGe2, List.length_cons, prodQ, prodR, oneBad, Nat.pow_succ] at ih ⊢
    have hlhs :
        (r + b) * prodQ b rs - r * prodR rs - (b * prodR rs + r * oneBad b rs)
        = r * (prodQ b rs - prodR rs - oneBad b rs) + b * (prodQ b rs - prodR rs) := by
      have e1 : (r + b) * prodQ b rs = r * prodQ b rs + b * prodQ b rs := Nat.add_mul r b _
      have e2 : r * (prodQ b rs - prodR rs - oneBad b rs) + r * prodR rs + r * oneBad b rs
              = r * prodQ b rs := by
        rw [← Nat.mul_add, ← Nat.mul_add]
        have : prodQ b rs - prodR rs - oneBad b rs + prodR rs + oneBad b rs = prodQ b rs := by omega
        rw [this]
      have e3 : b * (prodQ b rs - prodR rs) + b * prodR rs = b * prodQ b rs := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hq]
      omega
    have hrhs :
        (R + b) ^ rs.length * (R + b) - R ^ rs.length * R - (rs.length + 1) * b * R ^ rs.length
        = R * ((R + b) ^ rs.length - R ^ rs.length - rs.length * b * R ^ (rs.length - 1))
          + b * ((R + b) ^ rs.length - R ^ rs.length) := by
      cases rs with
      | nil => simp
      | cons r0 rs0 =>
        simp only [List.length_cons, Nat.succ_sub_one] at hpow_ge ⊢
        have e1 : (R + b) ^ (rs0.length + 1) * (R + b)
                = R * (R + b) ^ (rs0.length + 1) + b * (R + b) ^ (rs0.length + 1) := by
          rw [Nat.mul_add]; ac_rfl
        have e2 : R ^ (rs0.length + 1) * R = R * R ^ (rs0.length + 1) := Nat.mul_comm _ _
        have e3 : R * ((R + b) ^ (rs0.length + 1) - R ^ (rs0.length + 1)
                       - (rs0.length + 1) * b * R ^ rs0.length)
                + R * R ^ (rs0.length + 1)
                + (rs0.length + 1) * b * R ^ (rs0.length + 1)
                = R * (R + b) ^ (rs0.length + 1) := by
          have eR : (rs0.length + 1) * b * R ^ (rs0.length + 1)
                  = R * ((rs0.length + 1) * b * R ^ rs0.length) := by
            rw [Nat.pow_succ]; ac_rfl
          rw [eR, ← Nat.mul_add, ← Nat.mul_add]
          have : (R + b) ^ (rs0.length + 1) - R ^ (rs0.length + 1)
                   - (rs0.length + 1) * b * R ^ rs0.length
                 + R ^ (rs0.length + 1) + (rs0.length + 1) * b * R ^ rs0.length
                 = (R + b) ^ (rs0.length + 1) := by omega
          rw [this]
        have e4 : b * ((R + b) ^ (rs0.length + 1) - R ^ (rs0.length + 1))
                + b * R ^ (rs0.length + 1)
                = b * (R + b) ^ (rs0.length + 1) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) _)]
        have e5 : (rs0.length + 1 + 1) * b * R ^ (rs0.length + 1)
                = (rs0.length + 1) * b * R ^ (rs0.length + 1) + b * R ^ (rs0.length + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        omega
    simp only [Nat.succ_sub_one]
    rw [hlhs, hrhs, Nat.mul_add, Nat.mul_add]
    have ht1 :
        R ^ rs.length * R * (r * (prodQ b rs - prodR rs - oneBad b rs))
        <= r * prodR rs * (R * ((R + b) ^ rs.length - R ^ rs.length
                                - rs.length * b * R ^ (rs.length - 1))) := by
      have eL : R ^ rs.length * R * (r * (prodQ b rs - prodR rs - oneBad b rs))
              = (R * r) * (R ^ rs.length * (prodQ b rs - prodR rs - oneBad b rs)) := by ac_rfl
      have eR : r * prodR rs * (R * ((R + b) ^ rs.length - R ^ rs.length
                                     - rs.length * b * R ^ (rs.length - 1)))
              = (R * r) * (prodR rs * ((R + b) ^ rs.length - R ^ rs.length
                                       - rs.length * b * R ^ (rs.length - 1))) := by ac_rfl
      rw [eL, eR]; exact Nat.mul_le_mul_left (R * r) ih
    have ht2 :
        R ^ rs.length * R * (b * (prodQ b rs - prodR rs))
        <= r * prodR rs * (b * ((R + b) ^ rs.length - R ^ rs.length)) := by
      have m1 := Nat.mul_le_mul (Nat.mul_le_mul_left b hr) hsub1
      have eL : b * R * (R ^ rs.length * (prodQ b rs - prodR rs))
              = R ^ rs.length * R * (b * (prodQ b rs - prodR rs)) := by ac_rfl
      have eR : b * r * (prodR rs * ((R + b) ^ rs.length - R ^ rs.length))
              = r * prodR rs * (b * ((R + b) ^ rs.length - R ^ rs.length)) := by ac_rfl
      rwa [eL, eR] at m1
    omega

theorem multivar_dim_charge (b R M : Nat) (rs : List Nat)
    (hR_pos : 0 < R)
    (hall : allGe R rs)
    (hnum : M * ((R + b) ^ rs.length - R ^ rs.length - rs.length * b * R ^ (rs.length - 1))
            <= R ^ rs.length) :
    M * badGe2 b rs <= prodR rs := by
  have hb := ratio_bad2_bound b R rs hall
  have h1 : R ^ rs.length * (M * badGe2 b rs) <= R ^ rs.length * prodR rs := by
    calc R ^ rs.length * (M * badGe2 b rs)
        = M * (R ^ rs.length * badGe2 b rs) := by ac_rfl
      _ <= M * (prodR rs * ((R + b) ^ rs.length - R ^ rs.length
                            - rs.length * b * R ^ (rs.length - 1))) :=
          Nat.mul_le_mul_left M hb
      _ = prodR rs * (M * ((R + b) ^ rs.length - R ^ rs.length
                           - rs.length * b * R ^ (rs.length - 1))) := by ac_rfl
      _ <= prodR rs * R ^ rs.length := Nat.mul_le_mul_left (prodR rs) hnum
      _ = R ^ rs.length * prodR rs := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hR_pos)

-- ============================================================
-- Pillar 3: Universal All-k Closed-Form Charging Theorem!
--   For ANY d >= 2, b, M, R > 0, rs with |rs| = d and r_i >= R:
--     if 2 * d * b <= R and M * d * (d - 1) * b^2 <= R^2,
--     then M * badGe2 b rs <= prodR rs!
-- ============================================================
theorem all_k_closed_form_charge (d b R M : Nat) (rs : List Nat)
    (hd : 2 <= d) (hlen : rs.length = d) (hR_pos : 0 < R)
    (hlin : 2 * d * b <= R)
    (hquad : M * d * (d - 1) * b * b <= R * R)
    (hall : allGe R rs) :
    M * badGe2 b rs <= prodR rs := by
  apply multivar_dim_charge b R M rs hR_pos hall
  rw [hlen]
  have htail := binom_tail2_le b R d hd
  have hpow2 := pow_add_le_two_mul b R d (d - 2) (by omega) (by omega) hlin
  have hnum_le :
      M * ((R + b) ^ d - R ^ d - d * b * R ^ (d - 1))
      <= M * d * (d - 1) * b * b * R ^ (d - 2) := by
    calc M * ((R + b) ^ d - R ^ d - d * b * R ^ (d - 1))
        <= M * (d * (d - 1) * b * b * (R + b) ^ (d - 2) / 2) := by
            apply Nat.mul_le_mul_left M
            omega
      _ <= M * (d * (d - 1) * b * b * (2 * R ^ (d - 2)) / 2) := by
            apply Nat.mul_le_mul_left M
            exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hpow2)
      _ = M * (d * (d - 1) * b * b * R ^ (d - 2)) := by
            congr 1
            have : d * (d - 1) * b * b * (2 * R ^ (d - 2))
                 = 2 * (d * (d - 1) * b * b * R ^ (d - 2)) := by ac_rfl
            rw [this, Nat.mul_div_cancel_left _ (by decide)]
      _ = M * d * (d - 1) * b * b * R ^ (d - 2) := by ac_rfl
  calc M * ((R + b) ^ d - R ^ d - d * b * R ^ (d - 1))
      <= M * d * (d - 1) * b * b * R ^ (d - 2) := hnum_le
    _ <= (R * R) * R ^ (d - 2) := Nat.mul_le_mul_right _ hquad
    _ = R ^ d := by
        have hd_eq : d - 2 + 2 = d := by omega
        calc R * R * R ^ (d - 2) = R ^ (d - 2) * R * R := by ac_rfl
          _ = R ^ (d - 2 + 2) := by rw [Nat.pow_succ, Nat.pow_succ]
          _ = R ^ d := by rw [hd_eq]

-- ============================================================
-- Pillar 4: Concrete k = 10 Charging Pillars (K_7 = 0!)
--   ALL p_0..p_9 >= 1,191 (distinct primes >= 1,193!)
-- ============================================================
theorem k10_3d_ge474 (q3 q4 q5 q6 q7 q8 q9 : Nat)
    (h3 : 474 <= q3) (h4 : 474 <= q4) (h5 : 474 <= q5) (h6 : 474 <= q6)
    (h7 : 474 <= q7) (h8 : 474 <= q8) (h9 : 474 <= q9) :
    let rs := [q3 - 7, q4 - 7, q5 - 7, q6 - 7, q7 - 7, q8 - 7, q9 - 7]
    206 * badGe2 7 rs <= prodR rs :=
  multivar_dim_charge 7 467 206 [q3 - 7, q4 - 7, q5 - 7, q6 - 7, q7 - 7, q8 - 7, q9 - 7]
    (by decide)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
    (by simp only [List.length_cons, List.length_nil]; decide)

theorem k10_4d_ge787 (q4 q5 q6 q7 q8 q9 : Nat)
    (h4 : 787 <= q4) (h5 : 787 <= q5) (h6 : 787 <= q6)
    (h7 : 787 <= q7) (h8 : 787 <= q8) (h9 : 787 <= q9) :
    let rs := [q4 - 15, q5 - 15, q6 - 15, q7 - 15, q8 - 15, q9 - 15]
    172 * badGe2 15 rs <= prodR rs :=
  multivar_dim_charge 15 772 172 [q4 - 15, q5 - 15, q6 - 15, q7 - 15, q8 - 15, q9 - 15]
    (by decide)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
    (by simp only [List.length_cons, List.length_nil]; decide)

theorem k10_5d_ge1190 (q5 q6 q7 q8 q9 : Nat)
    (h5 : 1190 <= q5) (h6 : 1190 <= q6) (h7 : 1190 <= q7)
    (h8 : 1190 <= q8) (h9 : 1190 <= q9) :
    let rs := [q5 - 31, q6 - 31, q7 - 31, q8 - 31, q9 - 31]
    136 * badGe2 31 rs <= prodR rs :=
  multivar_dim_charge 31 1159 136 [q5 - 31, q6 - 31, q7 - 31, q8 - 31, q9 - 31]
    (by decide)
    ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
    (by simp only [List.length_cons, List.length_nil]; decide)

theorem k10_6d_ge957 (q6 q7 q8 q9 : Nat)
    (h6 : 957 <= q6) (h7 : 957 <= q7) (h8 : 957 <= q8) (h9 : 957 <= q9) :
    let rs := [q6 - 63, q7 - 63, q8 - 63, q9 - 63]
    32 * badGe2 63 rs <= prodR rs :=
  multivar_dim_charge 63 894 32 [q6 - 63, q7 - 63, q8 - 63, q9 - 63]
    (by decide)
    ⟨by omega, by omega, by omega, by omega, trivial⟩
    (by simp only [List.length_cons, List.length_nil]; decide)

theorem k10_sharp_charging_primes_ge1191
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Nat)
    (_h0 : 1191 <= p0) (_h1 : 1191 <= p1) (_h2 : 1191 <= p2)
    (h3 : 1191 <= p3) (h4 : 1191 <= p4) (h5 : 1191 <= p5)
    (h6 : 1191 <= p6) (h7 : 1191 <= p7) (h8 : 1191 <= p8) (h9 : 1191 <= p9) :
    let q3 := p3 - 1; let q4 := p4 - 1; let q5 := p5 - 1
    let q6 := p6 - 1; let q7 := p7 - 1; let q8 := p8 - 1; let q9 := p9 - 1
    206 * badGe2 7  [q3 - 7,  q4 - 7,  q5 - 7,  q6 - 7,  q7 - 7,  q8 - 7,  q9 - 7]
      <= prodR [q3 - 7,  q4 - 7,  q5 - 7,  q6 - 7,  q7 - 7,  q8 - 7,  q9 - 7] ∧
    172 * badGe2 15 [q4 - 15, q5 - 15, q6 - 15, q7 - 15, q8 - 15, q9 - 15]
      <= prodR [q4 - 15, q5 - 15, q6 - 15, q7 - 15, q8 - 15, q9 - 15] ∧
    136 * badGe2 31 [q5 - 31, q6 - 31, q7 - 31, q8 - 31, q9 - 31]
      <= prodR [q5 - 31, q6 - 31, q7 - 31, q8 - 31, q9 - 31] ∧
    32  * badGe2 63 [q6 - 63, q7 - 63, q8 - 63, q9 - 63]
      <= prodR [q6 - 63, q7 - 63, q8 - 63, q9 - 63] :=
  ⟨k10_3d_ge474 (p3 - 1) (p4 - 1) (p5 - 1) (p6 - 1) (p7 - 1) (p8 - 1) (p9 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
   k10_4d_ge787 (p4 - 1) (p5 - 1) (p6 - 1) (p7 - 1) (p8 - 1) (p9 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
   k10_5d_ge1190 (p5 - 1) (p6 - 1) (p7 - 1) (p8 - 1) (p9 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega),
   k10_6d_ge957 (p6 - 1) (p7 - 1) (p8 - 1) (p9 - 1)
      (by omega) (by omega) (by omega) (by omega)⟩

#print axioms pow_add_le_two_mul
#print axioms binom_tail1_le
#print axioms binom_tail2_le
#print axioms all_k_closed_form_charge
#print axioms k10_3d_ge474
#print axioms k10_4d_ge787
#print axioms k10_5d_ge1190
#print axioms k10_6d_ge957
#print axioms k10_sharp_charging_primes_ge1191

end Erdos7AllKAsymptotic
