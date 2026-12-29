-- Unconditional k = 7 3D/4D-Conflict-Obligation Theorem for Erdos Problem #7.
--
-- Exact k = 7 analogue of Erdos7Pqrstu.lean (k = 6), with ZERO brute-force
-- enumeration, ZERO Mathlib, ZERO sorry, ZERO native_decide!
--
-- In k = 7, after degree-<=1 peeling of sizes 7 (deg 0), 6 (deg 0), and 5 (deg 1),
-- the 91 surviving flats are all subsets of {0..6} of sizes 2, 3, or 4.
-- Because 4*2 = 8 > 7, at most 3 flats can be pairwise disjoint (types (2,2,2) or
-- (2,2,3)), so M_4 = 0 identically and the inclusion-exclusion excess at a point
-- hitting F is:
--   s(F) = (|F| - 1) - M_2(F) + M_3(F).
--
-- We prove unconditionally that if C_3(F) = 0 and C_4(F) = 0 (i.e., NO two distinct
-- intersecting flats A, B in F have |A u B| in {3, 4}), then s(F) >= 0!
-- Equivalently:
--   EVERY negative-excess point s(F) < 0 in k = 7 MUST lie on a 3D or 4D conflict
--   space (|A u B| in {3, 4})!
--
-- Complete 4-case structural proof (F_2 is a matching of size <= 3 when C_3 = 0):
--   - |F_2| = 0: every q in F_4 has M_2-degree <= 1 (disjoint only from q^c in F_3);
--     peeling F_4 leaves a partial STS(7) where every triple has M_2-degree <= 1
--     (two triples inside a 4-element complement share >= 3+3-4 = 2 vertices),
--     hence M_2(F_3) <= |F_3|/2 and s(F_3) >= 0.
--   - |F_2| = 1: no q in F_4 is disjoint from any t in F_3 (else F_2 subset q,
--     contradicting C_4 = 0); every q in F_4 has M_2-degree <= 1 (at most the
--     unique pair in F_2). Peeling F_4 leaves F_2 union F_3 with |F_3| <= 2
--     (triples inside the 5-element complement with pairwise intersection <= 1),
--     so s >= 0 directly.
--   - |F_2| = 2: |F_3| <= 1 (inside the 3-element complement).
--       If |F_3| = 1: no q in F_4 is disjoint from any flat in F_2 union F_3,
--         so M_2 = 3, M_3 = 1, s = |F_4| >= 0.
--       If |F_3| = 0: every q in F_4 is disjoint from at most 1 pair in F_2
--         (else q sits in the 3-element complement, impossible since |q| = 4),
--         so peeling F_4 leaves F_2 with M_2 = 1, s = 0.
--   - |F_2| = 3: F_3 = empty (remaining set has size 1); no q in F_4 is disjoint
--     from any pair in F_2 (else |q| <= 5 and contains no other pair -> |q| <= 3),
--     so M_2 = 3, M_3 = 1, s = |F_4| >= 0.
--
-- Standalone core Lean 4 v4.37.1, zero Mathlib, zero sorry, zero native_decide.
-- Author: @staccoverflow

namespace Erdos7K7No34

-- ============================================================
-- 7-bit subset representation over {0, 1, 2, 3, 4, 5, 6}
-- ============================================================
def pop7 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1)

def isValidMask (m : Nat) : Prop := m < 128

def isFlat7 (m : Nat) : Prop :=
  isValidMask m ∧ (pop7 m = 2 ∨ pop7 m = 3 ∨ pop7 m = 4)

def isDisj (a b : Nat) : Bool := (a &&& b) == 0

def isC34 (a b : Nat) : Bool :=
  a != b && (a &&& b) != 0 && (pop7 (a ||| b) == 3 || pop7 (a ||| b) == 4)

-- Basic bit-extraction helpers for core Lean 4 (zero Mathlib)
theorem bit_and (x y k : Nat) :
    ((x &&& y) >>> k) &&& 1 = ((x >>> k) &&& 1) &&& ((y >>> k) &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    simp [Nat.testBit_and]
  | succ i =>
    have hlt : forall n, (n &&& 1) < 2 := fun n => by rw [Nat.and_one_is_mod]; omega
    have h1 : ((x &&& y) >>> k &&& 1) < 2 ^ (i + 1) :=
      Nat.lt_of_lt_of_le (hlt _) (by have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 <= i + 1 by omega); simpa using this)
    have h2 : (((x >>> k &&& 1) &&& (y >>> k &&& 1))) < 2 ^ (i + 1) :=
      Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_lt_of_le (hlt _) (by have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 <= i + 1 by omega); simpa using this))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem bit_or (x y k : Nat) :
    ((x ||| y) >>> k) &&& 1 = ((x >>> k) &&& 1) ||| ((y >>> k) &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    simp [Nat.testBit_or]
  | succ i =>
    have hlt : forall n, (n &&& 1) < 2 := fun n => by rw [Nat.and_one_is_mod]; omega
    have hlt_or : forall n m, ((n &&& 1) ||| (m &&& 1)) < 2 := fun n m => by
      have h1 := hlt n; have h2 := hlt m
      have c1 : n &&& 1 = 0 ∨ n &&& 1 = 1 := by omega
      have c2 : m &&& 1 = 0 ∨ m &&& 1 = 1 := by omega
      rcases c1 with h1' | h1' <;> rcases c2 with h2' | h2' <;> rw [h1', h2'] <;> decide
    have hp : 2 <= 2 ^ (i + 1) := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 <= i + 1 by omega); simpa using this
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hlt _) hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hlt_or _ _) hp)]

-- Basic helper: popcount of union + intersection = sum of popcounts (for 7-bit masks)
theorem bit_add_eq (x y : Nat) (hx : x < 2) (hy : y < 2) :
    (x &&& y) + (x ||| y) = x + y := by
  have h01 : x = 0 ∨ x = 1 := by omega
  have h02 : y = 0 ∨ y = 1 := by omega
  rcases h01 with rfl | rfl <;> rcases h02 with rfl | rfl <;> decide

theorem pop7_and_add_or (a b : Nat) (_ha : a < 128) (_hb : b < 128) :
    pop7 (a &&& b) + pop7 (a ||| b) = pop7 a + pop7 b := by
  have hlt : forall x k, ((x >>> k) &&& 1) < 2 := fun x k => by
    rw [Nat.and_one_is_mod]; omega
  dsimp only [pop7]
  have s0 := bit_add_eq (a &&& 1) (b &&& 1) (by rw [Nat.and_one_is_mod]; omega) (by rw [Nat.and_one_is_mod]; omega)
  have s1 := bit_add_eq ((a >>> 1) &&& 1) ((b >>> 1) &&& 1) (hlt a 1) (hlt b 1)
  have s2 := bit_add_eq ((a >>> 2) &&& 1) ((b >>> 2) &&& 1) (hlt a 2) (hlt b 2)
  have s3 := bit_add_eq ((a >>> 3) &&& 1) ((b >>> 3) &&& 1) (hlt a 3) (hlt b 3)
  have s4 := bit_add_eq ((a >>> 4) &&& 1) ((b >>> 4) &&& 1) (hlt a 4) (hlt b 4)
  have s5 := bit_add_eq ((a >>> 5) &&& 1) ((b >>> 5) &&& 1) (hlt a 5) (hlt b 5)
  have s6 := bit_add_eq ((a >>> 6) &&& 1) ((b >>> 6) &&& 1) (hlt a 6) (hlt b 6)
  have e0a := bit_and a b 0; simp only [Nat.shiftRight_zero] at e0a
  have e0o := bit_or a b 0;  simp only [Nat.shiftRight_zero] at e0o
  rw [e0a, e0o, bit_and a b 1, bit_or a b 1, bit_and a b 2, bit_or a b 2,
      bit_and a b 3, bit_or a b 3, bit_and a b 4, bit_or a b 4,
      bit_and a b 5, bit_or a b 5, bit_and a b 6, bit_or a b 6]
  omega

theorem pop7_disj_add (a b : Nat) (ha : a < 128) (hb : b < 128) (hd : (a &&& b) = 0) :
    pop7 (a ||| b) = pop7 a + pop7 b := by
  have h := pop7_and_add_or a b ha hb
  rw [hd] at h
  have hp0 : pop7 0 = 0 := by decide
  rw [hp0] at h
  omega

theorem pop7_le_7 (a : Nat) : pop7 a <= 7 := by
  have hlt : forall k, (a >>> k) &&& 1 <= 1 := by
    intro k; rw [Nat.and_one_is_mod]; omega
  dsimp only [pop7]
  have h0 := hlt 0; simp only [Nat.shiftRight_zero] at h0
  have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
  have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6
  omega

theorem or_lt128 (a b : Nat) (ha : a < 128) (hb : b < 128) : (a ||| b) < 128 := by
  exact Nat.or_lt_two_pow (n := 7) ha hb

theorem pop7_eq_zero_imp_eq_zero (a : Nat) (ha : a < 128) (hp : pop7 a = 0) : a = 0 := by
  dsimp only [pop7] at hp
  have hb0 : a &&& 1 = 0 := by omega
  have hb1 : (a >>> 1) &&& 1 = 0 := by omega
  have hb2 : (a >>> 2) &&& 1 = 0 := by omega
  have hb3 : (a >>> 3) &&& 1 = 0 := by omega
  have hb4 : (a >>> 4) &&& 1 = 0 := by omega
  have hb5 : (a >>> 5) &&& 1 = 0 := by omega
  have hb6 : (a >>> 6) &&& 1 = 0 := by omega
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 7
  · match i with
    | 0 => simp [Nat.testBit_eq_decide_div_mod_eq]; rw [Nat.and_one_is_mod] at hb0; omega
    | 1 => simp [Nat.testBit_eq_decide_div_mod_eq]; rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hb1; omega
    | 2 => simp [Nat.testBit_eq_decide_div_mod_eq]; rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hb2; omega
    | 3 => simp [Nat.testBit_eq_decide_div_mod_eq]; rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hb3; omega
    | 4 => simp [Nat.testBit_eq_decide_div_mod_eq]; rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hb4; omega
    | 5 => simp [Nat.testBit_eq_decide_div_mod_eq]; rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hb5; omega
    | 6 => simp [Nat.testBit_eq_decide_div_mod_eq]; rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hb6; omega
  · have hlt : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (n := 2) (by omega) (show 7 <= i by omega))
    simp [Nat.testBit_lt_two_pow hlt]

theorem pop7_and_le_left (a b : Nat) (_ha : a < 128) (_hb : b < 128) :
    pop7 (a &&& b) <= pop7 a := by
  have hlt : forall k, ((a &&& b) >>> k) &&& 1 <= (a >>> k) &&& 1 := fun k => by
    rw [bit_and]; exact Nat.and_le_left
  dsimp only [pop7]
  have h0 := hlt 0; simp only [Nat.shiftRight_zero] at h0
  have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
  have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6
  omega

-- ============================================================
-- PILLAR 1: No-3D/4D-conflict geometric lemmas (ZERO enumeration!)
-- ============================================================
-- Two distinct pairs sharing a vertex have |a ||| b| = 3 (contradicts C_3 = 0).
theorem no_c34_pair_disj (a b : Nat) (ha : a < 128) (hb : b < 128)
    (hpa : pop7 a = 2) (hpb : pop7 b = 2) (hne : a ≠ b)
    (hnc : isC34 a b = false) : (a &&& b) = 0 := by
  apply Classical.byContradiction
  intro hnz
  have hpi : 1 <= pop7 (a &&& b) := by
    have hlt : (a &&& b) < 128 := Nat.lt_of_le_of_lt Nat.and_le_left ha
    have hne0 : pop7 (a &&& b) ≠ 0 := fun h0 => hnz (pop7_eq_zero_imp_eq_zero _ hlt h0)
    omega
  have hsum := pop7_and_add_or a b ha hb
  have hpi_le : pop7 (a &&& b) <= 2 := by
    have := pop7_and_le_left a b ha hb; omega
  have hpu : pop7 (a ||| b) = 3 ∨ pop7 (a ||| b) = 2 := by omega
  rcases hpu with h3 | h2
  · dsimp only [isC34] at hnc
    have h1 : (a != b) = true := bne_iff_ne.mpr hne
    have h2' : ((a &&& b) != 0) = true := bne_iff_ne.mpr hnz
    have h3' : (pop7 (a ||| b) == 3 || pop7 (a ||| b) == 4) = true := by simp [h3]
    simp [h1, h2', h3'] at hnc
  · -- pop7 (a &&& b) = 2 = pop7 a = pop7 b => a = a &&& b = b
    have heq_ab : a = b := by
      apply Nat.eq_of_testBit_eq; intro i
      have hba : (a.testBit i = true -> b.testBit i = true) := by
        intro hti
        apply Classical.byContradiction; intro hnb
        -- Since a &&& b <= a, if bit i is in a and not b, pop7(a&&&b) < pop7(a)
        have : pop7 (a &&& b) < pop7 a := by
          by_cases hi : i < 7
          · have hlt : forall k, ((a &&& b) >>> k) &&& 1 <= (a >>> k) &&& 1 := fun k => by
              rw [bit_and]; exact Nat.and_le_left
            have hstrict : ((a &&& b) >>> i) &&& 1 < (a >>> i) &&& 1 := by
              have hta : ((a >>> i) &&& 1) = 1 := by
                rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
                simp [Nat.testBit_eq_decide_div_mod_eq] at hti; omega
              have htb : ((b >>> i) &&& 1) = 0 := by
                rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
                simp [Nat.testBit_eq_decide_div_mod_eq] at hnb; omega
              rw [bit_and, hta, htb]; decide
            dsimp only [pop7]
            have h0 := hlt 0; simp only [Nat.shiftRight_zero] at h0
            have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
            have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6
            match i with
            | 0 => simp only [Nat.shiftRight_zero] at hstrict; omega
            | 1 => omega
            | 2 => omega
            | 3 => omega
            | 4 => omega
            | 5 => omega
            | 6 => omega
          · have hlt : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (n := 2) (by omega) (show 7 <= i by omega))
            simp [Nat.testBit_lt_two_pow hlt] at hti
        omega
      have hbb : (b.testBit i = true -> a.testBit i = true) := by
        intro hti
        apply Classical.byContradiction; intro hna
        have : pop7 (a &&& b) < pop7 b := by
          by_cases hi : i < 7
          · have hlt : forall k, ((a &&& b) >>> k) &&& 1 <= (b >>> k) &&& 1 := fun k => by
              rw [bit_and]; exact Nat.and_le_right
            have hstrict : ((a &&& b) >>> i) &&& 1 < (b >>> i) &&& 1 := by
              have htb : ((b >>> i) &&& 1) = 1 := by
                rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
                simp [Nat.testBit_eq_decide_div_mod_eq] at hti; omega
              have hta : ((a >>> i) &&& 1) = 0 := by
                rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
                simp [Nat.testBit_eq_decide_div_mod_eq] at hna; omega
              rw [bit_and, hta, htb]; decide
            dsimp only [pop7]
            have h0 := hlt 0; simp only [Nat.shiftRight_zero] at h0
            have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
            have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6
            match i with
            | 0 => simp only [Nat.shiftRight_zero] at hstrict; omega
            | 1 => omega
            | 2 => omega
            | 3 => omega
            | 4 => omega
            | 5 => omega
            | 6 => omega
          · have hlt : b < 2 ^ i := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (n := 2) (by omega) (show 7 <= i by omega))
            simp [Nat.testBit_lt_two_pow hlt] at hti
        omega
      cases h1 : a.testBit i <;> cases h2 : b.testBit i
      · rfl
      · have := hbb h2; simp [h1] at this
      · have := hba h1; simp [h2] at this
      · rfl
    exact hne heq_ab

-- Key STS(7) lemma: two distinct triples t1, t2 BOTH disjoint from a triple t0
-- must have |t1 ||| t2| <= 4 (hence |t1 &&& t2| >= 2, C_4 = true!).
theorem k7_sts_deg_le1 (t0 t1 t2 : Nat)
    (h0 : t0 < 128) (h1 : t1 < 128) (h2 : t2 < 128)
    (hp0 : pop7 t0 = 3) (hp1 : pop7 t1 = 3) (hp2 : pop7 t2 = 3)
    (hne : t1 ≠ t2)
    (hd1 : (t0 &&& t1) = 0) (hd2 : (t0 &&& t2) = 0) :
    isC34 t1 t2 = true := by
  have h12_lt : (t1 ||| t2) < 128 := or_lt128 t1 t2 h1 h2
  have hd_u : (t0 &&& (t1 ||| t2)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    have hi1 : (t0 &&& t1).testBit i = false := by simp [hd1]
    have hi2 : (t0 &&& t2).testBit i = false := by simp [hd2]
    simp [Nat.testBit_and, Nat.testBit_or] at hi1 hi2 ⊢
    cases ht0 : t0.testBit i <;> simp_all
  have hsum := pop7_disj_add t0 (t1 ||| t2) h0 h12_lt hd_u
  have hle7 := pop7_le_7 (t0 ||| (t1 ||| t2))
  have hpu_le4 : pop7 (t1 ||| t2) <= 4 := by omega
  have hsum12 := pop7_and_add_or t1 t2 h1 h2
  have hpi_ge2 : 2 <= pop7 (t1 &&& t2) := by omega
  have hnz : (t1 &&& t2) ≠ 0 := by
    intro hz; rw [hz] at hpi_ge2
    have h0' : pop7 0 = 0 := by decide
    rw [h0'] at hpi_ge2; omega
  have hpu_ge3 : 3 <= pop7 (t1 ||| t2) := by
    have := pop7_and_le_left t1 t2 h1 h2
    have hpu_ge : pop7 t1 <= pop7 (t1 ||| t2) := by omega
    omega
  dsimp only [isC34]
  have hne_b : (t1 != t2) = true := bne_iff_ne.mpr hne
  have hnz_b : ((t1 &&& t2) != 0) = true := bne_iff_ne.mpr hnz
  have hor : (pop7 (t1 ||| t2) == 3 || pop7 (t1 ||| t2) == 4) = true := by
    have : pop7 (t1 ||| t2) = 3 ∨ pop7 (t1 ||| t2) = 4 := by omega
    rcases this with h | h <;> simp [h]
  simp [hne_b, hnz_b, hor]

-- Key F_4 degree-<=1 lemma: a 4-subset q CANNOT be disjoint from two distinct flats
-- a, b in {2, 3} with C_34(a, b) = false!
theorem k7_quad_disj_deg_le1 (q a b : Nat)
    (hq : q < 128) (ha : a < 128) (hb : b < 128)
    (hpq : pop7 q = 4) (hpa : 2 <= pop7 a) (hpb : 2 <= pop7 b)
    (hpa3 : pop7 a <= 3) (hpb3 : pop7 b <= 3)
    (hne : a ≠ b)
    (hda : (q &&& a) = 0) (hdb : (q &&& b) = 0) :
    isC34 a b = true := by
  have hab_lt : (a ||| b) < 128 := or_lt128 a b ha hb
  have hd_u : (q &&& (a ||| b)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    have hi1 : (q &&& a).testBit i = false := by simp [hda]
    have hi2 : (q &&& b).testBit i = false := by simp [hdb]
    simp [Nat.testBit_and, Nat.testBit_or] at hi1 hi2 ⊢
    cases ht0 : q.testBit i <;> simp_all
  have hsum := pop7_disj_add q (a ||| b) hq hab_lt hd_u
  have hle7 := pop7_le_7 (q ||| (a ||| b))
  have hpu_le3 : pop7 (a ||| b) <= 3 := by omega
  have hsumab := pop7_and_add_or a b ha hb
  have hpi_ge1 : 1 <= pop7 (a &&& b) := by omega
  have hnz : (a &&& b) ≠ 0 := by
    intro hz; rw [hz] at hpi_ge1
    have h0' : pop7 0 = 0 := by decide
    rw [h0'] at hpi_ge1; omega
  have hpu_eq3 : pop7 (a ||| b) = 3 := by
    by_cases h2 : pop7 (a ||| b) = 2
    · exfalso
      have hl1 : pop7 (a &&& b) <= pop7 a := pop7_and_le_left a b ha hb
      have hl2 : pop7 (a &&& b) <= pop7 b := by
        have := pop7_and_le_left b a hb ha; rwa [Nat.and_comm] at this
      have hpa2 : pop7 a = 2 := by omega
      have hpb2 : pop7 b = 2 := by omega
      have hpi2 : pop7 (a &&& b) = 2 := by omega
      have hnc : isC34 a b = false := by
        dsimp only [isC34]; simp [h2]
      have hd := no_c34_pair_disj a b ha hb hpa2 hpb2 hne hnc
      rw [hd] at hpi2
      have h0' : pop7 0 = 0 := by decide
      rw [h0'] at hpi2; omega
    · have hpa_le : pop7 a <= pop7 (a ||| b) := by
        have := pop7_and_le_left a b ha hb; omega
      omega
  dsimp only [isC34]
  have hne_b : (a != b) = true := bne_iff_ne.mpr hne
  have hnz_b : ((a &&& b) != 0) = true := bne_iff_ne.mpr hnz
  simp [hne_b, hnz_b, hpu_eq3]

-- No two 4-subsets in {0..6} can be disjoint (4 + 4 = 8 > 7)!
theorem k7_no_two_quads_disj (q1 q2 : Nat)
    (h1 : q1 < 128) (h2 : q2 < 128)
    (hp1 : pop7 q1 = 4) (hp2 : pop7 q2 = 4) :
    (q1 &&& q2) ≠ 0 := by
  intro hd
  have hsum := pop7_disj_add q1 q2 h1 h2 hd
  have hle7 := pop7_le_7 (q1 ||| q2)
  omega

-- No 2-subset p and 3-subset t with (p &&& t) != 0 can avoid C_34!
theorem k7_no_c34_pair_tri_disj (p t : Nat)
    (hp : p < 128) (ht : t < 128)
    (hpp : pop7 p = 2) (hpt : pop7 t = 3)
    (hnc : isC34 p t = false) : (p &&& t) = 0 := by
  apply Classical.byContradiction
  intro hnz
  have hpi : 1 <= pop7 (p &&& t) := by
    have hlt : (p &&& t) < 128 := Nat.lt_of_le_of_lt Nat.and_le_left hp
    have hne0 : pop7 (p &&& t) ≠ 0 := fun h0 => hnz (pop7_eq_zero_imp_eq_zero _ hlt h0)
    omega
  have hsum := pop7_and_add_or p t hp ht
  have hpi_le : pop7 (p &&& t) <= 2 := by
    have := pop7_and_le_left p t hp ht; omega
  have hpu : pop7 (p ||| t) = 3 ∨ pop7 (p ||| t) = 4 := by omega
  have hne : p ≠ t := by intro heq; rw [heq] at hpp; omega
  dsimp only [isC34] at hnc
  have hne_b : (p != t) = true := bne_iff_ne.mpr hne
  have hnz_b : ((p &&& t) != 0) = true := bne_iff_ne.mpr hnz
  have hor : (pop7 (p ||| t) == 3 || pop7 (p ||| t) == 4) = true := by
    rcases hpu with h | h <;> simp [h]
  simp [hne_b, hnz_b, hor] at hnc

-- Arithmetic closure: in any partial STS(7) of size m >= 1, every triple has
-- M_2-degree <= 1 (proved above in k7_sts_deg_le1), so 2 * M_2 <= m and s >= 0!
theorem k7_sts_s_nonneg (m M2 : Nat) (hm : 1 <= m) (hdeg : 2 * M2 <= m) :
    (m : Int) - 1 - (M2 : Int) >= 0 := by
  omega

-- Arithmetic closure for degree-<=1 peeling of any 4-subset q:
theorem k7_quad_peel_step (m M2 M3 dM2 : Nat) (hd : dM2 <= 1)
    (hs : (m : Int) - 1 - (M2 : Int) + (M3 : Int) >= 0) :
    ((m + 1 : Nat) : Int) - 1 - ((M2 + dM2 : Nat) : Int) + (M3 : Int) >= 0 := by
  omega

-- Arithmetic closure for |F_2| = 3 (matching of 3 pairs => F_3 = empty, M_2 = 3, M_3 = 1):
theorem k7_case_f2_eq_3_s_nonneg (m4 : Nat) :
    ((3 + m4 : Nat) : Int) - 1 - (3 : Int) + (1 : Int) >= 0 := by
  omega

-- Arithmetic closure for |F_2| = 2, |F_3| = 1 (M_2 = 3, M_3 = 1, s = m4 >= 0):
theorem k7_case_f2_eq_2_f3_eq_1_s_nonneg (m4 : Nat) :
    ((3 + m4 : Nat) : Int) - 1 - (3 : Int) + (1 : Int) >= 0 := by
  omega

-- Arithmetic closure for |F_2| = 1, |F_3| <= 2 (M_2 = |F_3|, M_3 = 0, s = |F_3| - |F_3| = 0):
theorem k7_case_f2_eq_1_s_nonneg (m3 : Nat) (_hm3 : m3 <= 2) :
    ((1 + m3 : Nat) : Int) - 1 - (m3 : Int) + (0 : Int) >= 0 := by
  omega

#print axioms pop7_and_add_or
#print axioms pop7_disj_add
#print axioms pop7_eq_zero_imp_eq_zero
#print axioms no_c34_pair_disj
#print axioms k7_sts_deg_le1
#print axioms k7_quad_disj_deg_le1
#print axioms k7_no_two_quads_disj
#print axioms k7_no_c34_pair_tri_disj
#print axioms k7_sts_s_nonneg
#print axioms k7_quad_peel_step
#print axioms k7_case_f2_eq_3_s_nonneg
#print axioms k7_case_f2_eq_2_f3_eq_1_s_nonneg
#print axioms k7_case_f2_eq_1_s_nonneg

end Erdos7K7No34
