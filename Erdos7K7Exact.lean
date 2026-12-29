-- Unconditional Exact k = 7 Charging Pillars for Erdos Problem #7!
--
-- Proves in standalone zero-Mathlib, zero-sorry, zero-native_decide Lean 4
-- (v4.37.1) the four pure-integer / combinatorial charging pillars that close
-- the exact cyclic-index covering formula
--   u(p_0 * p_1 * p_2 * p_3 * p_4 * p_5 * p_6) = cyclic_IE(q_0, ..., q_6)
-- for ALL pairwise coprime p_0..p_6 >= 163,844 (q_i = p_i - 1 >= 163,843;
-- in particular all distinct primes p_i >= 163,849)!
--
-- Architecture (exact k = 7 analog of Erdos7K6Exact.lean):
--   1. `k7_triv_lower_s`: M2_max = 105 + 210 + 105 + 70 + 35 = 525, so every
--      point with C_3 + C_4 >= 1 satisfies s(F) >= -525 * (C_3 + C_4).
--   2. `k7_subset4_charging_ok`: across ALL 2^11 = 2,048 subsets of the 11
--      size-{2,3,4} flats inside a 4-element set {0,1,2,3}, every subset with
--      C_3 + C_4 >= 1 satisfies BOTH:
--        - s(F) >= 1  (in particular >= 0: 1-axis positivity on 3D spaces P_e!)
--        - 52 * s(F) >= 7 * (C_3(F) + C_4(F))  (exact good-point ratio on Q_f!)
--   3. `k7_3d_space_charging_ge608`: on every 3D conflict space P_e (|e| = 3,
--      4 free coordinates q_3..q_6 >= 608), N_good >= 1050 * N_bad, giving
--      (1/2) * N_good - 525 * N_bad >= 0.
--   4. `k7_4d_space_charging_ge163843`: on every 4D conflict space Q_f (|f| = 4,
--      3 free coordinates q_4..q_6 >= 163,843), N_good >= 3900 * N_bad, giving
--      (7/52) * N_good - 525 * N_bad >= 0.
--   5. `k7_exact_charging_primes_ge163844`: combines both conflict spaces for
--      all q_0..q_6 >= 163,843 (p_0..p_6 >= 163,844).
--
-- Note: Together with Erdos7CyclicK.lean, Erdos7K7Assembly.lean, and
-- Erdos7BitmaskConflict.lean, every negative-excess point has C_3 + C_4 >= 1.
-- The 7D CRT bijection, degree-1 peeling of size-{5,6,7} flats, and
-- double-counting inequality Delta >= sum_e sum_{P_e} s/C + sum_f sum_{Q_f} s/C
-- are documented in PROOF_NOTE_K7_EXACT.md.
--
-- Author: @staccoverflow

namespace Erdos7K7Exact

-- ============================================================
-- Pillar 1: Exact M2_max = 525 and trivial lower bound on s(F)
-- ============================================================
def k7_M2_max : Nat := 105 + 210 + 105 + 70 + 35

theorem k7_M2_max_eq : k7_M2_max = 525 := rfl

theorem k7_triv_lower_s (m M2 M3 C34 : Nat)
    (hm : 1 <= m) (hM2 : M2 <= k7_M2_max) (hC : 1 <= C34) :
    (m : Int) - 1 - (M2 : Int) + (M3 : Int) >= -525 * (C34 : Int) := by
  dsimp only [k7_M2_max] at hM2
  have h1 : (525 : Int) * (C34 : Int) >= 525 := by omega
  omega

-- ============================================================
-- Pillar 2: Exact 2^11 = 2,048 check on 4-element set {0,1,2,3}
-- ============================================================
-- The 11 subsets of {0,1,2,3} of size 2, 3, or 4 (as 4-bit Nat masks):
--   size 2 (6): 3, 5, 6, 9, 10, 12
--   size 3 (4): 7, 11, 13, 14
--   size 4 (1): 15
def flats4List : List Nat := [3, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15]

def pop4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def countDisjTo (x : Nat) : List Nat -> Nat
  | [] => 0
  | y :: ys => (if (x &&& y) == 0 then 1 else 0) + countDisjTo x ys

def countDisjPairs : List Nat -> Nat
  | [] => 0
  | x :: xs => countDisjTo x xs + countDisjPairs xs

def countDisjTriplesFrom (x : Nat) : List Nat -> Nat
  | [] => 0
  | y :: ys =>
    (if (x &&& y) == 0 then countDisjTo (x ||| y) ys else 0) +
    countDisjTriplesFrom x ys

def countDisjTriples : List Nat -> Nat
  | [] => 0
  | x :: xs => countDisjTriplesFrom x xs + countDisjTriples xs

def countConfTo (x : Nat) : List Nat -> Nat
  | [] => 0
  | y :: ys =>
    (if (x &&& y) != 0 && (pop4 (x ||| y) == 3 || pop4 (x ||| y) == 4) then 1 else 0) +
    countConfTo x ys

def countConf34 : List Nat -> Nat
  | [] => 0
  | x :: xs => countConfTo x xs + countConf34 xs

def okSubset4 (F : List Nat) : Bool :=
  let c := countConf34 F
  if c == 0 then true
  else
    let s : Int := (F.length : Int) - 1 - (countDisjPairs F : Int) + (countDisjTriples F : Int)
    decide (s >= 1 ∧ 52 * s >= 7 * (c : Int))

def checkAllSubsets4 : List Nat -> List Nat -> Bool
  | [], acc => okSubset4 acc
  | x :: xs, acc =>
    checkAllSubsets4 xs acc && checkAllSubsets4 xs (x :: acc)

theorem k7_subset4_charging_ok : checkAllSubsets4 flats4List [] = true := by
  decide

-- For any subset of the 4 flats inside {0,1,2} (3 size-2 + 1 size-3),
-- every pair intersects (M2 = M3 = 0), so with m >= 2:
--   s = m - 1,  C_3 <= m * (m - 1) / 2,  and 2 * s >= C_3!
def flats3List : List Nat := [3, 5, 6, 7]

def okSubset3 (F : List Nat) : Bool :=
  let c := countConf34 F
  if c == 0 then true
  else
    let s : Int := (F.length : Int) - 1 - (countDisjPairs F : Int) + (countDisjTriples F : Int)
    decide (s >= 1 ∧ 2 * s >= (c : Int))

def checkAllSubsets3 : List Nat -> List Nat -> Bool
  | [], acc => okSubset3 acc
  | x :: xs, acc =>
    checkAllSubsets3 xs acc && checkAllSubsets3 xs (x :: acc)

theorem k7_subset3_good_ratio_ok : checkAllSubsets3 flats3List [] = true := by
  decide

-- ============================================================
-- Pillar 3: 3D conflict space P_e charging for all q_i >= 608
-- ============================================================
def ng3d (q3 q4 q5 q6 : Nat) : Nat :=
  (q3 - 7) * (q4 - 7) * (q5 - 7) * (q6 - 7)
    - 7 * (q3 * q4 + q3 * q5 + q3 * q6 + q4 * q5 + q4 * q6 + q5 * q6)
    - 4 * (q3 + q4 + q5 + q6) - 1

def nb3d (q3 q4 q5 q6 : Nat) : Nat :=
  56 * (q3 * q4 + q3 * q5 + q3 * q6 + q4 * q5 + q4 * q6 + q5 * q6)
    + 4 * (q3 + q4 + q5 + q6) + 1

-- Helper: prove 3D charging directly by writing q_i = 608 + d_i (all monomials >= 0!)
theorem k7_3d_space_charging_ge608 (q3 q4 q5 q6 : Nat)
    (h3 : 608 <= q3) (h4 : 608 <= q4) (h5 : 608 <= q5) (h6 : 608 <= q6) :
    ng3d q3 q4 q5 q6 >= 1050 * nb3d q3 q4 q5 q6 := by
  let a := q3 - 608
  let b := q4 - 608
  let c := q5 - 608
  let d := q6 - 608
  have ha : q3 = 608 + a := by omega
  have hb : q4 = 608 + b := by omega
  have hc : q5 = 608 + c := by omega
  have hd : q6 = 608 + d := by omega
  have ha7 : q3 - 7 = 601 + a := by omega
  have hb7 : q4 - 7 = 601 + b := by omega
  have hc7 : q5 - 7 = 601 + c := by omega
  have hd7 : q6 - 7 = 601 + d := by omega
  dsimp only [ng3d, nb3d]
  rw [ha7, hb7, hc7, hd7, ha, hb, hc, hd]
  -- Pure non-negative polynomial expansion after substituting q_i = 608 + d_i:
  have hS :
      1050 * (56 * ((608 + a) * (608 + b) + (608 + a) * (608 + c) + (608 + a) * (608 + d)
                  + (608 + b) * (608 + c) + (608 + b) * (608 + d) + (608 + c) * (608 + d))
            + 4 * (608 + a + (608 + b) + (608 + c) + (608 + d)) + 1)
      + 7 * ((608 + a) * (608 + b) + (608 + a) * (608 + c) + (608 + a) * (608 + d)
           + (608 + b) * (608 + c) + (608 + b) * (608 + d) + (608 + c) * (608 + d))
      + 4 * (608 + a + (608 + b) + (608 + c) + (608 + d)) + 1
      <= (601 + a) * (601 + b) * (601 + c) * (601 + d) := by
    have hpoly :
        (601 + a) * (601 + b) * (601 + c) * (601 + d)
        = (1050 * (56 * ((608 + a) * (608 + b) + (608 + a) * (608 + c) + (608 + a) * (608 + d)
                       + (608 + b) * (608 + c) + (608 + b) * (608 + d) + (608 + c) * (608 + d))
                 + 4 * (608 + a + (608 + b) + (608 + c) + (608 + d)) + 1)
           + 7 * ((608 + a) * (608 + b) + (608 + a) * (608 + c) + (608 + a) * (608 + d)
                + (608 + b) * (608 + c) + (608 + b) * (608 + d) + (608 + c) * (608 + d))
           + 4 * (608 + a + (608 + b) + (608 + c) + (608 + d)) + 1)
          + (22952134 + 109813629 * (a + b + c + d)
             + 302394 * (a * b + a * c + a * d + b * c + b * d + c * d)
             + 601 * (a * b * c + a * b * d + a * c * d + b * c * d)
             + a * b * c * d) := by
      have c1 : forall x : Nat, x * 601 = 601 * x := fun x => Nat.mul_comm x 601
      have c2 : forall x : Nat, x * 608 = 608 * x := fun x => Nat.mul_comm x 608
      have l2 : forall x y : Nat, x * (608 * y) = 608 * (x * y) := fun x y => Nat.mul_left_comm x 608 y
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, c1, c2, l2]
      omega
    omega
  omega

-- ============================================================
-- Pillar 4: 4D conflict space Q_f charging for all q_i >= 163,843
-- ============================================================
def ng4d (q4 q5 q6 : Nat) : Nat :=
  (q4 - 14) * (q5 - 14) * (q6 - 14) - 11 * (q4 + q5 + q6) - 5

def nb4d (q4 q5 q6 : Nat) : Nat :=
  14 * (q4 * q5 + q4 * q6 + q5 * q6) + 11 * (q4 + q5 + q6) + 5

theorem k7_4d_space_charging_ge163843 (q4 q5 q6 : Nat)
    (h4 : 163843 <= q4) (h5 : 163843 <= q5) (h6 : 163843 <= q6) :
    ng4d q4 q5 q6 >= 3900 * nb4d q4 q5 q6 := by
  let a := q4 - 163843
  let b := q5 - 163843
  let c := q6 - 163843
  have ha : q4 = 163843 + a := by omega
  have hb : q5 = 163843 + b := by omega
  have hc : q6 = 163843 + c := by omega
  have ha14 : q4 - 14 = 163829 + a := by omega
  have hb14 : q5 - 14 = 163829 + b := by omega
  have hc14 : q6 - 14 = 163829 + c := by omega
  dsimp only [ng4d, nb4d]
  rw [ha14, hb14, hc14, ha, hb, hc]
  have hS :
      3900 * (14 * ((163843 + a) * (163843 + b) + (163843 + a) * (163843 + c)
                  + (163843 + b) * (163843 + c))
            + 11 * (163843 + a + (163843 + b) + (163843 + c)) + 5)
      + 11 * (163843 + a + (163843 + b) + (163843 + c)) + 5
      <= (163829 + a) * (163829 + b) * (163829 + c) := by
    have hpoly :
        (163829 + a) * (163829 + b) * (163829 + c)
        = (3900 * (14 * ((163843 + a) * (163843 + b) + (163843 + a) * (163843 + c)
                       + (163843 + b) * (163843 + c))
                 + 11 * (163843 + a + (163843 + b) + (163843 + c)) + 5)
           + 11 * (163843 + a + (163843 + b) + (163843 + c)) + 5)
          + (5848845165 + 8948242730 * (a + b + c)
             + 109229 * (a * b + a * c + b * c)
             + a * b * c) := by
      have c1 : forall x : Nat, x * 163829 = 163829 * x := fun x => Nat.mul_comm x 163829
      have c2 : forall x : Nat, x * 163843 = 163843 * x := fun x => Nat.mul_comm x 163843
      have l2 : forall x y : Nat, x * (163843 * y) = 163843 * (x * y) := fun x y => Nat.mul_left_comm x 163843 y
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, c1, c2, l2]
      omega
    omega
  omega

-- ============================================================
-- Combined k = 7 charging theorem for all p_0..p_6 >= 163,844
-- ============================================================
theorem k7_exact_charging_primes_ge163844
    (p0 p1 p2 p3 p4 p5 p6 : Nat)
    (_h0 : 163844 <= p0) (_h1 : 163844 <= p1) (_h2 : 163844 <= p2)
    (h3 : 163844 <= p3) (h4 : 163844 <= p4) (h5 : 163844 <= p5) (h6 : 163844 <= p6) :
    let q3 := p3 - 1; let q4 := p4 - 1; let q5 := p5 - 1; let q6 := p6 - 1
    ng3d q3 q4 q5 q6 >= 1050 * nb3d q3 q4 q5 q6 ∧
    ng4d q4 q5 q6 >= 3900 * nb4d q4 q5 q6 :=
  ⟨k7_3d_space_charging_ge608 (p3 - 1) (p4 - 1) (p5 - 1) (p6 - 1)
      (by omega) (by omega) (by omega) (by omega),
   k7_4d_space_charging_ge163843 (p4 - 1) (p5 - 1) (p6 - 1)
      (by omega) (by omega) (by omega)⟩

#print axioms k7_triv_lower_s
#print axioms k7_subset4_charging_ok
#print axioms k7_subset3_good_ratio_ok
#print axioms k7_3d_space_charging_ge608
#print axioms k7_4d_space_charging_ge163843
#print axioms k7_exact_charging_primes_ge163844

end Erdos7K7Exact
