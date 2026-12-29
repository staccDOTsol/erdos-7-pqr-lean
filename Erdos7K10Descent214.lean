-- Unconditional Dimensional-Descent k = 10 Charging Pillars: ALL p_0..p_9 >= 214!
-- (q_i >= 213, distinct primes >= 223 -- a 5.6x reduction from
--  Erdos7AllKAsymptotic.lean's p_i >= 1,191, and a 383.4x reduction from
--  Erdos7AllKExplicitCk.lean's uniform bound p_i >= 82,049!)
--
-- Exact k = 10 binomials (assigning M_2(a, b) with a <= b to F_b, K_7 = 0):
--   K_3 = C(7,7)+C(7,6)+C(7,5)+C(7,4)+C(7,3)+4 = 1+7+21+35+35+4 = 103 (mult=206)
--   K_4 = C(6,6)+C(6,5)+C(6,4)+C(6,3)+1        = 1+6+15+20+1    =  43 (mult=172)
--   K_5 = C(5,5)+C(5,4)+C(5,3)+1               = 1+5+10+1       =  17 (mult=136)
--   K_6 = C(4,4)+1                             = 1+1            =   2 (mult= 32)
--   K_7 = 0                                    (7D T_j ELIMINATED!)
--
-- Dimensional-Descent thresholds (standalone zero-Mathlib Lean 4 v4.37.1, zero C++17):
--   - 6D S_h (4 free, b=63, k<=9->0, k=10->32):      q_6..q_9 >= 213 (p_i >= 214)
--   - 5D R_g (5 free, b=31, k<=8->0, k=9->48, 136):  q_5..q_9 >= 158 (p_i >= 159)
--   - 4D Q_f (6 free, b=15, 4, 4, 68, 172):          q_4..q_9 >=  88 (p_i >=  89)
--   - 3D P_e (7 free, b= 7, 2, 14, 36, 90, 206):     q_3..q_9 >=  47 (p_i >=  48)
--   - 7D T_j:                                        ELIMINATED (K_7 = 0!)
--   - Combined:                                      ALL p_0..p_9 >= 214 (primes >= 223!)
--
-- Author: @staccoverflow

namespace Erdos7K10Descent214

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

theorem k10_exact_K_coeffs :
    choose 7 7 + choose 7 6 + choose 7 5 + choose 7 4 + choose 7 3 + 4 = 103 ∧
    choose 6 6 + choose 6 5 + choose 6 4 + choose 6 3 + 1 = 43 ∧
    choose 5 5 + choose 5 4 + choose 5 3 + 1 = 17 ∧
    choose 4 4 + 1 = 2 := by decide

-- ============================================================
-- Pillar 1: 6D S_h (4 free, b = 63) at q_6..q_9 >= 213 (p_i >= 214!)
--   t <= 3 all have K_6 = 0 (from k <= 9)!
-- ============================================================
theorem k10_214_6d_ge213 (q6 q7 q8 q9 : Nat)
    (h6 : 213 <= q6) (h7 : 213 <= q7) (h8 : 213 <= q8) (h9 : 213 <= q9) :
    32 * 63 ^ 4 <= (q6 - 63) * (q7 - 63) * (q8 - 63) * (q9 - 63) := by
  have h1 : 32 * 63 ^ 4 <= 150 ^ 4 := by decide
  have h2 : 150 ^ 4 <= (q6 - 63) * (q7 - 63) * (q8 - 63) * (q9 - 63) := by
    have m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 150 <= q6 - 63 by omega)
      (show 150 <= q7 - 63 by omega)) (show 150 <= q8 - 63 by omega)) (show 150 <= q9 - 63 by omega)
    simpa [Nat.pow_succ, Nat.mul_assoc] using m
  exact Nat.le_trans h1 h2

-- ============================================================
-- Pillar 2: 5D R_g (5 free, b = 31) at q_5..q_9 >= 158 (p_i >= 159!)
-- ============================================================
theorem k10_214_5d_ge158 (q5 q6 q7 q8 q9 : Nat)
    (h5 : 158 <= q5) (h6 : 158 <= q6) (h7 : 158 <= q7) (h8 : 158 <= q8) (h9 : 158 <= q9) :
    let rs := [q5 - 31, q6 - 31, q7 - 31, q8 - 31, q9 - 31]
    48 * 31 ^ 4 * esym 1 rs + 136 * 31 ^ 5 <= prodR rs := by
  let rs := [q5 - 31, q6 - 31, q7 - 31, q8 - 31, q9 - 31]
  have hall : allGe 127 rs := ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
  have he1 : 127 ^ 4 * esym 1 rs <= 5 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose] using esym_le_choose_mul_prodR 127 rs 1 hall
  have he0 : 127 ^ 5 * 1 <= 1 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose, esym] using esym_le_choose_mul_prodR 127 rs 0 hall
  have hnum : 48 * 31 ^ 4 * 5 * 127 + 136 * 31 ^ 5 <= 127 ^ 5 := by decide
  have hscaled :
      127 ^ 5 * (48 * 31 ^ 4 * esym 1 rs + 136 * 31 ^ 5) <= 127 ^ 5 * prodR rs := by
    have hrhs :
        127 ^ 5 * (48 * 31 ^ 4 * esym 1 rs + 136 * 31 ^ 5)
        = (48 * 31 ^ 4 * 127) * (127 ^ 4 * esym 1 rs) + (136 * 31 ^ 5) * (127 ^ 5 * 1) := by
      simp only [Nat.mul_add, Nat.pow_succ, Nat.pow_zero]; omega
    rw [hrhs]
    have u1 := Nat.mul_le_mul_left (48 * 31 ^ 4 * 127) he1
    have u0 := Nat.mul_le_mul_left (136 * 31 ^ 5) he0
    have u_all := Nat.mul_le_mul_right (prodR rs) hnum
    simp only [Nat.add_mul] at u_all
    omega
  exact Nat.le_of_mul_le_mul_left hscaled (by decide : 0 < 127 ^ 5)

-- ============================================================
-- Pillar 3: 4D Q_f (6 free, b = 15) at q_4..q_9 >= 88 (p_i >= 89!)
-- ============================================================
theorem k10_214_4d_ge88 (q4 q5 q6 q7 q8 q9 : Nat)
    (h4 : 88 <= q4) (h5 : 88 <= q5) (h6 : 88 <= q6)
    (h7 : 88 <= q7) (h8 : 88 <= q8) (h9 : 88 <= q9) :
    let rs := [q4 - 15, q5 - 15, q6 - 15, q7 - 15, q8 - 15, q9 - 15]
    4 * 15 ^ 3 * esym 3 rs + 4 * 15 ^ 4 * esym 2 rs
      + 68 * 15 ^ 5 * esym 1 rs + 172 * 15 ^ 6 <= prodR rs := by
  let rs := [q4 - 15, q5 - 15, q6 - 15, q7 - 15, q8 - 15, q9 - 15]
  have hall : allGe 73 rs := ⟨by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
  have he3 : 73 ^ 3 * esym 3 rs <= 20 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose] using esym_le_choose_mul_prodR 73 rs 3 hall
  have he2 : 73 ^ 4 * esym 2 rs <= 15 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose] using esym_le_choose_mul_prodR 73 rs 2 hall
  have he1 : 73 ^ 5 * esym 1 rs <= 6 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose] using esym_le_choose_mul_prodR 73 rs 1 hall
  have he0 : 73 ^ 6 * 1 <= 1 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose, esym] using esym_le_choose_mul_prodR 73 rs 0 hall
  have hnum :
      4 * 15 ^ 3 * 20 * 73 ^ 3 + 4 * 15 ^ 4 * 15 * 73 ^ 2
        + 68 * 15 ^ 5 * 6 * 73 + 172 * 15 ^ 6 <= 73 ^ 6 := by decide
  have hscaled :
      73 ^ 6 * (4 * 15 ^ 3 * esym 3 rs + 4 * 15 ^ 4 * esym 2 rs
                + 68 * 15 ^ 5 * esym 1 rs + 172 * 15 ^ 6)
      <= 73 ^ 6 * prodR rs := by
    have hrhs :
        73 ^ 6 * (4 * 15 ^ 3 * esym 3 rs + 4 * 15 ^ 4 * esym 2 rs
                  + 68 * 15 ^ 5 * esym 1 rs + 172 * 15 ^ 6)
        = (4 * 15 ^ 3 * 73 ^ 3) * (73 ^ 3 * esym 3 rs)
          + (4 * 15 ^ 4 * 73 ^ 2) * (73 ^ 4 * esym 2 rs)
          + (68 * 15 ^ 5 * 73) * (73 ^ 5 * esym 1 rs)
          + (172 * 15 ^ 6) * (73 ^ 6 * 1) := by
      simp only [Nat.mul_add, Nat.pow_succ, Nat.pow_zero]; omega
    rw [hrhs]
    have u3 := Nat.mul_le_mul_left (4 * 15 ^ 3 * 73 ^ 3) he3
    have u2 := Nat.mul_le_mul_left (4 * 15 ^ 4 * 73 ^ 2) he2
    have u1 := Nat.mul_le_mul_left (68 * 15 ^ 5 * 73) he1
    have u0 := Nat.mul_le_mul_left (172 * 15 ^ 6) he0
    have u_all := Nat.mul_le_mul_right (prodR rs) hnum
    simp only [Nat.add_mul] at u_all
    omega
  exact Nat.le_of_mul_le_mul_left hscaled (by decide : 0 < 73 ^ 6)

-- ============================================================
-- Pillar 4: 3D P_e (7 free, b = 7) at q_3..q_9 >= 47 (p_i >= 48!)
-- ============================================================
theorem k10_214_3d_ge47 (q3 q4 q5 q6 q7 q8 q9 : Nat)
    (h3 : 47 <= q3) (h4 : 47 <= q4) (h5 : 47 <= q5) (h6 : 47 <= q6)
    (h7 : 47 <= q7) (h8 : 47 <= q8) (h9 : 47 <= q9) :
    let rs := [q3 - 7, q4 - 7, q5 - 7, q6 - 7, q7 - 7, q8 - 7, q9 - 7]
    2 * 7 ^ 3 * esym 4 rs + 14 * 7 ^ 4 * esym 3 rs + 36 * 7 ^ 5 * esym 2 rs
      + 90 * 7 ^ 6 * esym 1 rs + 206 * 7 ^ 7 <= prodR rs := by
  let rs := [q3 - 7, q4 - 7, q5 - 7, q6 - 7, q7 - 7, q8 - 7, q9 - 7]
  have hall : allGe 40 rs := ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
  have he4 : 40 ^ 3 * esym 4 rs <= 35 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose] using esym_le_choose_mul_prodR 40 rs 4 hall
  have he3 : 40 ^ 4 * esym 3 rs <= 35 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose] using esym_le_choose_mul_prodR 40 rs 3 hall
  have he2 : 40 ^ 5 * esym 2 rs <= 21 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose] using esym_le_choose_mul_prodR 40 rs 2 hall
  have he1 : 40 ^ 6 * esym 1 rs <= 7 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose] using esym_le_choose_mul_prodR 40 rs 1 hall
  have he0 : 40 ^ 7 * 1 <= 1 * prodR rs := by
    simpa [rs, List.length_cons, List.length_nil, choose, esym] using esym_le_choose_mul_prodR 40 rs 0 hall
  have hnum :
      2 * 7 ^ 3 * 35 * 40 ^ 4 + 14 * 7 ^ 4 * 35 * 40 ^ 3 + 36 * 7 ^ 5 * 21 * 40 ^ 2
        + 90 * 7 ^ 6 * 7 * 40 + 206 * 7 ^ 7 <= 40 ^ 7 := by decide
  have hscaled :
      40 ^ 7 * (2 * 7 ^ 3 * esym 4 rs + 14 * 7 ^ 4 * esym 3 rs + 36 * 7 ^ 5 * esym 2 rs
                + 90 * 7 ^ 6 * esym 1 rs + 206 * 7 ^ 7)
      <= 40 ^ 7 * prodR rs := by
    have hrhs :
        40 ^ 7 * (2 * 7 ^ 3 * esym 4 rs + 14 * 7 ^ 4 * esym 3 rs + 36 * 7 ^ 5 * esym 2 rs
                  + 90 * 7 ^ 6 * esym 1 rs + 206 * 7 ^ 7)
        = (2 * 7 ^ 3 * 40 ^ 4) * (40 ^ 3 * esym 4 rs)
          + (14 * 7 ^ 4 * 40 ^ 3) * (40 ^ 4 * esym 3 rs)
          + (36 * 7 ^ 5 * 40 ^ 2) * (40 ^ 5 * esym 2 rs)
          + (90 * 7 ^ 6 * 40) * (40 ^ 6 * esym 1 rs)
          + (206 * 7 ^ 7) * (40 ^ 7 * 1) := by
      simp only [Nat.mul_add, Nat.pow_succ, Nat.pow_zero]; omega
    rw [hrhs]
    have u4 := Nat.mul_le_mul_left (2 * 7 ^ 3 * 40 ^ 4) he4
    have u3 := Nat.mul_le_mul_left (14 * 7 ^ 4 * 40 ^ 3) he3
    have u2 := Nat.mul_le_mul_left (36 * 7 ^ 5 * 40 ^ 2) he2
    have u1 := Nat.mul_le_mul_left (90 * 7 ^ 6 * 40) he1
    have u0 := Nat.mul_le_mul_left (206 * 7 ^ 7) he0
    have u_all := Nat.mul_le_mul_right (prodR rs) hnum
    simp only [Nat.add_mul] at u_all
    omega
  exact Nat.le_of_mul_le_mul_left hscaled (by decide : 0 < 40 ^ 7)

-- ============================================================
-- Combined unconditional k = 10 theorem: ALL p_0..p_9 >= 214!
-- (primes >= 223; 5.6x tighter than 1,191, 383.4x tighter than 82,049!)
-- ============================================================
theorem k10_descent_charging_primes_ge214
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Nat)
    (_h0 : 214 <= p0) (_h1 : 214 <= p1) (_h2 : 214 <= p2)
    (h3 : 214 <= p3) (h4 : 214 <= p4) (h5 : 214 <= p5)
    (h6 : 214 <= p6) (h7 : 214 <= p7) (h8 : 214 <= p8) (h9 : 214 <= p9) :
    let q3 := p3 - 1; let q4 := p4 - 1; let q5 := p5 - 1
    let q6 := p6 - 1; let q7 := p7 - 1; let q8 := p8 - 1; let q9 := p9 - 1
    let rs3 := [q3 - 7, q4 - 7, q5 - 7, q6 - 7, q7 - 7, q8 - 7, q9 - 7]
    let rs4 := [q4 - 15, q5 - 15, q6 - 15, q7 - 15, q8 - 15, q9 - 15]
    let rs5 := [q5 - 31, q6 - 31, q7 - 31, q8 - 31, q9 - 31]
    2 * 7 ^ 3 * esym 4 rs3 + 14 * 7 ^ 4 * esym 3 rs3 + 36 * 7 ^ 5 * esym 2 rs3
      + 90 * 7 ^ 6 * esym 1 rs3 + 206 * 7 ^ 7 <= prodR rs3 ∧
    4 * 15 ^ 3 * esym 3 rs4 + 4 * 15 ^ 4 * esym 2 rs4
      + 68 * 15 ^ 5 * esym 1 rs4 + 172 * 15 ^ 6 <= prodR rs4 ∧
    48 * 31 ^ 4 * esym 1 rs5 + 136 * 31 ^ 5 <= prodR rs5 ∧
    32 * 63 ^ 4 <= (q6 - 63) * (q7 - 63) * (q8 - 63) * (q9 - 63) :=
  ⟨k10_214_3d_ge47 (p3 - 1) (p4 - 1) (p5 - 1) (p6 - 1) (p7 - 1) (p8 - 1) (p9 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
   k10_214_4d_ge88 (p4 - 1) (p5 - 1) (p6 - 1) (p7 - 1) (p8 - 1) (p9 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
   k10_214_5d_ge158 (p5 - 1) (p6 - 1) (p7 - 1) (p8 - 1) (p9 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega),
   k10_214_6d_ge213 (p6 - 1) (p7 - 1) (p8 - 1) (p9 - 1)
      (by omega) (by omega) (by omega) (by omega)⟩

#print axioms k10_exact_K_coeffs
#print axioms k10_214_6d_ge213
#print axioms k10_214_5d_ge158
#print axioms k10_214_4d_ge88
#print axioms k10_214_3d_ge47
#print axioms k10_descent_charging_primes_ge214

end Erdos7K10Descent214
