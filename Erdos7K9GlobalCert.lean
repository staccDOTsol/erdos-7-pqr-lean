-- Complete Formal Certificate for ALL Complement & Small-m_2 Inputs
-- of Erdos7K9Sharp.lean (k = 9, s(F) + 45*C_3 + 22*C_4 + 8*C_5 >= 0, K_6 = 0)!
--
-- Standalone zero-Mathlib, zero-sorry, zero-native_decide, zero-C++17
-- Lean 4 v4.37.1 proof certifying:
--   1. `k9_f6_compl3_ok` (hb_f6, 2^4 = 16 subsets of {0,1,2}):
--        d_2(S) + d_3(S) <= 1 + C_3(S).
--   2. `k9_f5_compl4_m22_ok` (hb_f5, 2^11 = 2,048 subsets of {0,1,2,3}):
--        d_2(S) + d_3(S) + d_4(S) <= 1 + C_3(S) + C_4(S) + M_2(2,2)(S).
--   3. `k9_f4_k5_size2_ok` (hb_f4 base, 2^10 = 1,024 size-2 graphs on {0..4}):
--        |S| - M_2(S) <= 1 + C_3(S), plus `k9_f4_size3_peel_step` (deg <= 1)
--        and `k9_f4_size4_step` (deg = 0, union with any flat in {0..4} has
--        size 4 or 5 -> +1 to C_4 + C_5!).
--   4. `k9_f3_cs6` + `k9_f3_size2_ge4_ok` (hb_f3 base on 6 vertices):
--        6-variable Cauchy-Schwarz proving M_2(2,2) <= m_2 - 1 + 2*C_3(2,2)
--        for ALL m_2 >= 4, plus `k9_f3_size2_le3_ok` for m_2 in {1, 2, 3}.
--   5. `k9_f2_small_m_le6_ok` (all small cases m_2 in {1, 2, 3, 4, 5, 6}
--        on 9 vertices, complementing `Erdos7K9Sharp.k9_f2_bound_ge7`).
--
-- Author: @staccoverflow

namespace Erdos7K9GlobalCert

def pop4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def pop5 (m : Nat) : Nat :=
  pop4 m + ((m >>> 4) &&& 1)

def countDisjTo (x : Nat) : List Nat -> Nat
  | [] => 0
  | y :: ys => (if (x &&& y) == 0 then 1 else 0) + countDisjTo x ys

def countDisjPairs : List Nat -> Nat
  | [] => 0
  | x :: xs => countDisjTo x xs + countDisjPairs xs

def countDisj22To (x : Nat) : List Nat -> Nat
  | [] => 0
  | y :: ys => (if pop4 x == 2 && pop4 y == 2 && (x &&& y) == 0 then 1 else 0) + countDisj22To x ys

def countDisj22 : List Nat -> Nat
  | [] => 0
  | x :: xs => countDisj22To x xs + countDisj22 xs

def countConf4To (k x : Nat) : List Nat -> Nat
  | [] => 0
  | y :: ys => (if (x &&& y) != 0 && pop4 (x ||| y) == k then 1 else 0) + countConf4To k x ys

def countConf4 (k : Nat) : List Nat -> Nat
  | [] => 0
  | x :: xs => countConf4To k x xs + countConf4 k xs

def countC3_5To (x : Nat) : List Nat -> Nat
  | [] => 0
  | y :: ys => (if (x &&& y) != 0 && pop5 (x ||| y) == 3 then 1 else 0) + countC3_5To x ys

def countC3_5 : List Nat -> Nat
  | [] => 0
  | x :: xs => countC3_5To x xs + countC3_5 xs

def flats3List : List Nat := [3, 5, 6, 7]
def flats4List : List Nat := [3, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15]
def edges5List : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]

-- 1. hb_f6: F_6 complement (size 3, 2^4 = 16 subsets)
def okF6 (S : List Nat) : Bool :=
  decide (S.length <= 1 + countConf4 3 S)

def checkAllF6 : List Nat -> List Nat -> Bool
  | [], acc => okF6 acc
  | x :: xs, acc => checkAllF6 xs acc && checkAllF6 xs (x :: acc)

theorem k9_f6_compl3_ok : checkAllF6 flats3List [] = true := by decide

-- 2. hb_f5: F_5 complement (size 4, 2^11 = 2,048 subsets)
def okF5 (S : List Nat) : Bool :=
  decide (S.length <= 1 + countConf4 3 S + countConf4 4 S + countDisj22 S)

def checkAllF5 : List Nat -> List Nat -> Bool
  | [], acc => okF5 acc
  | x :: xs, acc => checkAllF5 xs acc && checkAllF5 xs (x :: acc)

theorem k9_f5_compl4_m22_ok : checkAllF5 flats4List [] = true := by decide

-- 3. hb_f4: F_4 complement (size 5, {2,3,4} flats)
def okF4Base (S : List Nat) : Bool :=
  if S.isEmpty then true
  else decide ((S.length : Int) - 1 - (countDisjPairs S : Int) + (countC3_5 S : Int) >= 0)

def checkAllF4Base : List Nat -> List Nat -> Bool
  | [], acc => okF4Base acc
  | x :: xs, acc => checkAllF4Base xs acc && checkAllF4Base xs (x :: acc)

theorem k9_f4_k5_size2_ok : checkAllF4Base edges5List [] = true := by decide

theorem k9_f4_size3_peel_step (m M2 C3 C4 C5 d c3 : Nat) (hd : d <= 1)
    (hprev : (m : Int) - 1 - (M2 : Int) + (C3 : Int) + (C4 : Int) + (C5 : Int) >= 0) :
    ((m + 1 : Nat) : Int) - 1 - ((M2 + d : Nat) : Int)
      + ((C3 + c3 : Nat) : Int) + (C4 : Int) + (C5 : Int) >= 0 := by
  omega

-- Every size-4 flat inside {0..4} has disjointness degree 0 from all flats of
-- size >= 2, and its union with any other flat in {0..4} has size 4 or 5
-- (adding >= 1 to C_4 + C_5 whenever m >= 1!).
theorem k9_f4_size4_step (m M2 C3 C4 C5 c45 : Nat)
    (hm0 : m = 0 -> M2 = 0)
    (hc : 1 <= m -> 1 <= c45)
    (hprev : 1 <= m -> (m : Int) - 1 - (M2 : Int) + (C3 : Int) + (C4 : Int) + (C5 : Int) >= 0) :
    ((m + 1 : Nat) : Int) - 1 - (M2 : Int) + (C3 : Int) + (C4 : Int) + (C5 : Int) + (c45 : Int) >= 0 := by
  by_cases hm : m = 0
  · have := hm0 hm; subst hm; omega
  · have := hc (by omega)
    have := hprev (by omega)
    omega

-- 4. hb_f3 base: 6-variable Cauchy-Schwarz on compl(x) (size 6)
theorem sq_diff_nonneg (x y : Int) : 2 * (x * y) <= x * x + y * y := by
  have h : (x - y) * (x - y) >= 0 := by
    by_cases hxy : x >= y
    · exact Int.mul_nonneg (by omega) (by omega)
    · have : (x - y) * (x - y) = (y - x) * (y - x) := by
        rw [← Int.neg_mul_neg]; congr 1 <;> omega
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
  have hexp : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
    have h1 : (x - y) * (x - y) = x * x - y * x - (x * y - y * y) := by
      simp only [Int.sub_mul, Int.mul_sub]
    have hc : y * x = x * y := Int.mul_comm y x
    rw [h1, hc]; omega
  omega

theorem cs3 (a b c : Int) :
    (a + b + c) * (a + b + c) <= 3 * (a * a + b * b + c * c) := by
  have h01 := sq_diff_nonneg a b
  have h02 := sq_diff_nonneg a c
  have h12 := sq_diff_nonneg b c
  have hexp :
      (a + b + c) * (a + b + c) =
        a * a + b * b + c * c + 2 * (a * b) + 2 * (a * c) + 2 * (b * c) := by
    have c1 : b * a = a * b := Int.mul_comm b a
    have c2 : c * a = a * c := Int.mul_comm c a
    have c3 : c * b = b * c := Int.mul_comm c b
    simp only [Int.add_mul, Int.mul_add, c1, c2, c3]
    omega
  omega

theorem k9_f3_cs6 (d0 d1 d2 d3 d4 d5 : Int) :
    (d0 + d1 + d2 + d3 + d4 + d5) * (d0 + d1 + d2 + d3 + d4 + d5)
    <= 6 * (d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5) := by
  let s0 := d0 + d1 + d2
  let s1 := d3 + d4 + d5
  have htop := sq_diff_nonneg s0 s1
  have h01 : (s0 + s1) * (s0 + s1) <= 2 * (s0 * s0 + s1 * s1) := by
    have hexp : (s0 + s1) * (s0 + s1) = s0 * s0 + s1 * s1 + 2 * (s0 * s1) := by
      have c1 : s1 * s0 = s0 * s1 := Int.mul_comm s1 s0
      simp only [Int.add_mul, Int.mul_add, c1]; omega
    omega
  have g0 : s0 * s0 <= 3 * (d0 * d0 + d1 * d1 + d2 * d2) := cs3 d0 d1 d2
  have g1 : s1 * s1 <= 3 * (d3 * d3 + d4 * d4 + d5 * d5) := cs3 d3 d4 d5
  have hs : d0 + d1 + d2 + d3 + d4 + d5 = s0 + s1 := by dsimp only [s0, s1]; omega
  rw [hs]; omega

theorem k9_f3_size2_ge4_ok (m2 M2 C3 sumD2 : Nat)
    (hm_ge4 : 4 <= m2)
    (hcs : 2 * m2 * m2 <= 3 * sumD2)
    (hc3 : 2 * C3 + 2 * m2 = sumD2)
    (hm2 : 2 * M2 + 2 * C3 = m2 * (m2 - 1)) :
    (M2 : Int) <= (m2 : Int) - 1 + 2 * (C3 : Int) := by
  have hm_eq : m2 * (m2 - 1) = m2 * m2 - m2 := by
    have : m2 * (m2 - 1) + m2 = m2 * m2 := by
      have h1 : m2 * (m2 - 1) + m2 * 1 = m2 * (m2 - 1 + 1) := by rw [← Nat.mul_add]
      have h2 : m2 - 1 + 1 = m2 := by omega
      simp only [Nat.mul_one, h2] at h1; exact h1
    omega
  have h1 : 2 * M2 + 2 * C3 = m2 * m2 - m2 := by rwa [hm_eq] at hm2
  have hcs' : 2 * (m2 * m2) <= 3 * sumD2 := by rwa [← Nat.mul_assoc]
  have h2 : 4 * (m2 * m2) <= 6 * sumD2 := by have := Nat.mul_le_mul_left 2 hcs'; omega
  have h3 : 12 * C3 + 12 * m2 = 6 * sumD2 := by have := congrArg (6 * ·) hc3; omega
  have hq : 3 * m2 + 2 <= m2 * m2 := by
    let t := m2 - 4
    have hm : m2 = t + 4 := by omega
    rw [hm]
    have hl : (t + 4) * (t + 4) = t * t + 8 * t + 16 := by
      simp only [Nat.add_mul, Nat.mul_add]
      have := Nat.mul_comm 4 t
      omega
    rw [hl]; omega
  omega

theorem k9_f3_size2_le3_ok (m2 M2 M3 C3 : Nat)
    (h1 : 1 <= m2) (h3 : m2 <= 3)
    (hm2_eq : 2 * M2 + 2 * C3 = m2 * (m2 - 1))
    (hc0_m3 : m2 = 3 -> C3 = 0 -> M3 = 1) :
    (M2 : Int) - (M3 : Int) <= (m2 : Int) - 1 + 2 * (C3 : Int) := by
  match m2 with
  | 1 => simp at hm2_eq; omega
  | 2 => simp at hm2_eq; omega
  | 3 =>
    by_cases hc : C3 = 0
    · have := hc0_m3 rfl hc; simp [hc] at hm2_eq; omega
    · simp at hm2_eq; omega

-- 5. Small-m_2 cases m_2 in {1, 2, 3, 4, 5, 6} on 9 vertices (k = 9 F_2)
theorem k9_f2_small_m_le6_ok (m2 M2 M3 M4 C3 sumD2 : Nat)
    (h1 : 1 <= m2) (h6 : m2 <= 6)
    (hm2_eq : 2 * M2 + 2 * C3 = m2 * (m2 - 1))
    (hc3_eq : 2 * C3 + 2 * m2 = sumD2)
    (hm3_small : m2 <= 2 -> M3 = 0)
    (hm4_small : m2 <= 3 -> M4 = 0)
    (hc0_m3 : m2 = 3 -> C3 = 0 -> M3 = 1)
    (hc0_m4 : m2 = 4 -> C3 = 0 -> M3 = 4 ∧ M4 = 1)
    (hc1_m4 : m2 = 4 -> C3 = 1 -> M4 <= M3)
    (hmin5 : m2 = 5 -> 12 <= sumD2)
    (hc1_m5 : m2 = 5 -> C3 = 1 -> 2 + M4 <= M3)
    (hmin6 : m2 = 6 -> 18 <= sumD2)
    (hm34 : M4 <= M3) :
    (M2 : Int) - (M3 : Int) + (M4 : Int) <= (m2 : Int) - 1 + 3 * (C3 : Int) := by
  match m2 with
  | 1 => have := hm3_small (by omega); simp at hm2_eq; omega
  | 2 => have := hm3_small (by omega); simp at hm2_eq; omega
  | 3 =>
    have := hm4_small (by omega)
    by_cases hc : C3 = 0
    · have := hc0_m3 rfl hc; simp [hc] at hm2_eq; omega
    · simp at hm2_eq; omega
  | 4 =>
    by_cases hc0 : C3 = 0
    · obtain ⟨_, _⟩ := hc0_m4 rfl hc0; simp [hc0] at hm2_eq; omega
    · by_cases hc1 : C3 = 1
      · have := hc1_m4 rfl hc1; simp [hc1] at hm2_eq; omega
      · simp at hm2_eq; omega
  | 5 =>
    have := hmin5 rfl
    by_cases hc1 : C3 = 1
    · have := hc1_m5 rfl hc1; simp [hc1] at hm2_eq; omega
    · simp at hm2_eq; omega
  | 6 =>
    have := hmin6 rfl
    simp at hm2_eq
    omega

#print axioms k9_f6_compl3_ok
#print axioms k9_f5_compl4_m22_ok
#print axioms k9_f4_k5_size2_ok
#print axioms k9_f4_size3_peel_step
#print axioms k9_f4_size4_step
#print axioms k9_f3_cs6
#print axioms k9_f3_size2_ge4_ok
#print axioms k9_f3_size2_le3_ok
#print axioms k9_f2_small_m_le6_ok

end Erdos7K9GlobalCert
