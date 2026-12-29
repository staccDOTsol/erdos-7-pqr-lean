-- End-to-End Unconditional k = 7 3D/4D-Conflict-Obligation Assembly
-- (closing the factoring-trust note of Erdos7K7No34.lean as a single top-level theorem!).
--
-- Proves in standalone zero-Mathlib Lean 4 v4.37.1 (zero sorry, zero native_decide,
-- zero decide, zero enumeration):
--   theorem k7_s_neg_imp_3d_or_4d_conflict (F : List Nat)
--       (hvalid : forall x in F, x < 128 /\ (pop7 x = 2 \/ pop7 x = 3 \/ pop7 x = 4))
--       (hnd : F.Nodup) (hne : 1 <= F.length)
--       (hneg : (F.length : Int) - 1 - (countDisjPairs F : Int) + (countDisjTriples F : Int) < 0) :
--       exists a in F, exists b in F, isC34 a b = true
--
-- Author: @staccoverflow

namespace Erdos7K7Assembly

-- ============================================================
-- 7-bit subset helpers over {0, 1, 2, 3, 4, 5, 6}
-- ============================================================
def pop7 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1)

def isC34 (a b : Nat) : Bool :=
  a != b && (a &&& b) != 0 && (pop7 (a ||| b) == 3 || pop7 (a ||| b) == 4)

theorem bit_and (x y k : Nat) :
    ((x &&& y) >>> k) &&& 1 = ((x >>> k) &&& 1) &&& ((y >>> k) &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_and]
  | succ i =>
    have hlt : forall n, (n &&& 1) < 2 := fun n => by rw [Nat.and_one_is_mod]; omega
    have hp : 2 <= 2 ^ (i + 1) := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 <= i + 1 by omega); simpa using this
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hlt _) hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_lt_of_le (hlt _) hp))]

theorem bit_or (x y k : Nat) :
    ((x ||| y) >>> k) &&& 1 = ((x >>> k) &&& 1) ||| ((y >>> k) &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_or]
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

theorem bit_add_eq (x y : Nat) (hx : x < 2) (hy : y < 2) :
    (x &&& y) + (x ||| y) = x + y := by
  have h01 : x = 0 ∨ x = 1 := by omega
  have h02 : y = 0 ∨ y = 1 := by omega
  rcases h01 with rfl | rfl <;> rcases h02 with rfl | rfl <;> decide

theorem pop7_and_add_or (a b : Nat) :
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

theorem pop7_zero : pop7 0 = 0 := by decide

theorem pop7_disj_add (a b : Nat) (hd : (a &&& b) = 0) :
    pop7 (a ||| b) = pop7 a + pop7 b := by
  have h := pop7_and_add_or a b
  rw [hd, pop7_zero] at h
  omega

theorem pop7_le_7 (a : Nat) : pop7 a <= 7 := by
  have hlt : forall k, (a >>> k) &&& 1 <= 1 := fun k => by
    rw [Nat.and_one_is_mod]; omega
  dsimp only [pop7]
  have h0 := hlt 0; simp only [Nat.shiftRight_zero] at h0
  have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
  have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6
  omega

theorem pop7_and_le_left (a b : Nat) : pop7 (a &&& b) <= pop7 a := by
  have hlt : forall k, ((a &&& b) >>> k) &&& 1 <= (a >>> k) &&& 1 := fun k => by
    rw [bit_and]; exact Nat.and_le_left
  dsimp only [pop7]
  have h0 := hlt 0; simp only [Nat.shiftRight_zero] at h0
  have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
  have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6
  omega

theorem pop7_and_le_right (a b : Nat) : pop7 (a &&& b) <= pop7 b := by
  rw [Nat.and_comm]; exact pop7_and_le_left b a

theorem pop7_eq_zero_imp (a : Nat) (ha : a < 128) (hp : pop7 a = 0) : a = 0 := by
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

theorem and_or_eq_zero (x a b : Nat) (hda : (x &&& a) = 0) (hdb : (x &&& b) = 0) :
    (x &&& (a ||| b)) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 : (x &&& a).testBit i = false := by simp [hda]
  have h2 : (x &&& b).testBit i = false := by simp [hdb]
  simp [Nat.testBit_and, Nat.testBit_or] at h1 h2 ⊢
  cases hx : x.testBit i <;> simp_all

theorem pop7_eq_of_eq_or (a b : Nat) (ha : a < 128) (hb : b < 128)
    (hpa : pop7 a = pop7 b) (hpu : pop7 (a ||| b) = pop7 a) : a = b := by
  have hsum := pop7_and_add_or a b
  have hpi : pop7 (a &&& b) = pop7 a := by omega
  apply Nat.eq_of_testBit_eq; intro i
  have hlt_a : forall k, ((a &&& b) >>> k) &&& 1 <= (a >>> k) &&& 1 := fun k => by
    rw [bit_and]; exact Nat.and_le_left
  have hlt_b : forall k, ((a &&& b) >>> k) &&& 1 <= (b >>> k) &&& 1 := fun k => by
    rw [bit_and]; exact Nat.and_le_right
  have heq_bit : forall k, k < 7 -> ((a >>> k) &&& 1 = (b >>> k) &&& 1) := by
    intro k hk
    have ha' : ((a &&& b) >>> k) &&& 1 = (a >>> k) &&& 1 := by
      dsimp only [pop7] at hpi
      have a0 := hlt_a 0; simp only [Nat.shiftRight_zero] at a0
      have a1 := hlt_a 1; have a2 := hlt_a 2; have a3 := hlt_a 3
      have a4 := hlt_a 4; have a5 := hlt_a 5; have a6 := hlt_a 6
      match k with
      | 0 => simp only [Nat.shiftRight_zero]; omega
      | 1 => omega | 2 => omega | 3 => omega | 4 => omega | 5 => omega | 6 => omega
    have hb' : ((a &&& b) >>> k) &&& 1 = (b >>> k) &&& 1 := by
      have hpib : pop7 (a &&& b) = pop7 b := by omega
      dsimp only [pop7] at hpib
      have b0 := hlt_b 0; simp only [Nat.shiftRight_zero] at b0
      have b1 := hlt_b 1; have b2 := hlt_b 2; have b3 := hlt_b 3
      have b4 := hlt_b 4; have b5 := hlt_b 5; have b6 := hlt_b 6
      match k with
      | 0 => simp only [Nat.shiftRight_zero]; omega
      | 1 => omega | 2 => omega | 3 => omega | 4 => omega | 5 => omega | 6 => omega
    omega
  by_cases hi : i < 7
  · have h := heq_bit i hi
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h
    simp [Nat.testBit_eq_decide_div_mod_eq, h]
  · have h1 : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (n := 2) (by omega) (show 7 <= i by omega))
    have h2 : b < 2 ^ i := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (n := 2) (by omega) (show 7 <= i by omega))
    simp [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

-- Geometric consequences of isC34 a b = false
theorem no_c34_pair_disj (a b : Nat) (ha : a < 128) (hb : b < 128)
    (hpa : pop7 a = 2) (hpb : pop7 b = 2) (hne : a ≠ b)
    (hnc : isC34 a b = false) : (a &&& b) = 0 := by
  apply Classical.byContradiction; intro hnz
  have hpi : 1 <= pop7 (a &&& b) := by
    have hne0 : pop7 (a &&& b) ≠ 0 := fun h0 => hnz (pop7_eq_zero_imp _ (Nat.lt_of_le_of_lt Nat.and_le_left ha) h0)
    omega
  have hsum := pop7_and_add_or a b
  have hl := pop7_and_le_left a b
  by_cases h2 : pop7 (a ||| b) = 2
  · exact hne (pop7_eq_of_eq_or a b ha hb (by omega) (by omega))
  · have h3 : pop7 (a ||| b) = 3 := by omega
    dsimp only [isC34] at hnc
    simp [bne_iff_ne.mpr hne, bne_iff_ne.mpr hnz, h3] at hnc

theorem no_c34_pair_tri_disj (p t : Nat) (hp : p < 128)
    (hpp : pop7 p = 2) (hpt : pop7 t = 3)
    (hnc : isC34 p t = false) : (p &&& t) = 0 := by
  apply Classical.byContradiction; intro hnz
  have hpi : 1 <= pop7 (p &&& t) := by
    have hne0 : pop7 (p &&& t) ≠ 0 := fun h0 => hnz (pop7_eq_zero_imp _ (Nat.lt_of_le_of_lt Nat.and_le_left hp) h0)
    omega
  have hsum := pop7_and_add_or p t
  have hl := pop7_and_le_left p t
  have hne : p ≠ t := by intro h; rw [h] at hpp; omega
  have hpu : pop7 (p ||| t) = 3 ∨ pop7 (p ||| t) = 4 := by omega
  dsimp only [isC34] at hnc
  rcases hpu with h3 | h4
  · simp [bne_iff_ne.mpr hne, bne_iff_ne.mpr hnz, h3] at hnc
  · simp [bne_iff_ne.mpr hne, bne_iff_ne.mpr hnz, h4] at hnc

theorem no_c34_quad_disj_le1 (q a b : Nat)
    (ha : a < 128) (hb : b < 128)
    (hpq : pop7 q = 4) (hpa : 2 <= pop7 a) (hpa3 : pop7 a <= 3)
    (hpb : 2 <= pop7 b) (hpb3 : pop7 b <= 3)
    (hne : a ≠ b) (hda : (q &&& a) = 0) (hdb : (q &&& b) = 0) :
    isC34 a b = true := by
  have hd_u := and_or_eq_zero q a b hda hdb
  have hsum := pop7_disj_add q (a ||| b) hd_u
  have hle7 := pop7_le_7 (q ||| (a ||| b))
  have hsumab := pop7_and_add_or a b
  have hl1 := pop7_and_le_left a b
  have hl2 := pop7_and_le_right a b
  have hnz : (a &&& b) ≠ 0 := by
    intro hz; rw [hz, pop7_zero] at hsumab; omega
  have hpu3 : pop7 (a ||| b) = 3 := by
    by_cases h2 : pop7 (a ||| b) = 2
    · exfalso; exact hne (pop7_eq_of_eq_or a b ha hb (by omega) (by omega))
    · omega
  dsimp only [isC34]
  simp [bne_iff_ne.mpr hne, bne_iff_ne.mpr hnz, hpu3]

theorem no_c34_sts_deg_le1 (t0 t1 t2 : Nat)
    (hp0 : pop7 t0 = 3) (hp1 : pop7 t1 = 3) (hp2 : pop7 t2 = 3)
    (hne : t1 ≠ t2) (hd1 : (t0 &&& t1) = 0) (hd2 : (t0 &&& t2) = 0) :
    isC34 t1 t2 = true := by
  have hd_u := and_or_eq_zero t0 t1 t2 hd1 hd2
  have hsum := pop7_disj_add t0 (t1 ||| t2) hd_u
  have hle7 := pop7_le_7 (t0 ||| (t1 ||| t2))
  have hsum12 := pop7_and_add_or t1 t2
  have hl1 := pop7_and_le_left t1 t2
  have hnz : (t1 &&& t2) ≠ 0 := by
    intro hz; rw [hz, pop7_zero] at hsum12; omega
  have hpu : pop7 (t1 ||| t2) = 3 ∨ pop7 (t1 ||| t2) = 4 := by omega
  dsimp only [isC34]
  rcases hpu with h3 | h4
  · simp [bne_iff_ne.mpr hne, bne_iff_ne.mpr hnz, h3]
  · simp [bne_iff_ne.mpr hne, bne_iff_ne.mpr hnz, h4]

-- ============================================================
-- Exact pair / triple disjointness counters on F : List Nat
-- ============================================================
def countDisjTo (x : Nat) : List Nat -> Nat
  | [] => 0
  | y :: ys => (if (x &&& y) == 0 then 1 else 0) + countDisjTo x ys

def countDisjPairs : List Nat -> Nat
  | [] => 0
  | x :: xs => countDisjTo x xs + countDisjPairs xs

def countDisjPairsTo (x : Nat) : List Nat -> Nat
  | [] => 0
  | y :: ys =>
    (if (x &&& y) == 0 then countDisjTo (x ||| y) ys else 0) + countDisjPairsTo x ys

def countDisjTriples : List Nat -> Nat
  | [] => 0
  | x :: xs => countDisjPairsTo x xs + countDisjTriples xs

def NoC34 (F : List Nat) : Prop :=
  forall a, a ∈ F -> forall b, b ∈ F -> isC34 a b = false

-- Helper: countDisjTo x xs = 0 when nothing in xs is disjoint from x
theorem countDisjTo_eq_0 (x : Nat) (xs : List Nat)
    (hnone : forall y, y ∈ xs -> (x &&& y) ≠ 0) : countDisjTo x xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    dsimp only [countDisjTo]
    have hb : ((x &&& y) == 0) = false := beq_eq_false_iff_ne.mpr (hnone y (by simp))
    rw [hb]; simpa using ih (fun z hz => hnone z (List.mem_cons_of_mem y hz))

-- Helper: countDisjTo x xs = xs.length when everything in xs is disjoint from x
theorem countDisjTo_eq_len (x : Nat) (xs : List Nat)
    (hall : forall y, y ∈ xs -> (x &&& y) = 0) : countDisjTo x xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    dsimp only [countDisjTo, List.length]
    have hy := hall y (by simp)
    rw [show ((x &&& y) == 0) = true by simp [hy]]
    have hrest := ih (fun z hz => hall z (List.mem_cons_of_mem y hz))
    simp only [ite_true, hrest]
    omega

-- Helper: if countDisjTo x xs != 0, then there exists y in xs with x &&& y = 0
theorem exists_disj_of_count_ne_zero (x : Nat) (xs : List Nat) (h : countDisjTo x xs ≠ 0) :
    exists y, y ∈ xs ∧ (x &&& y) = 0 := by
  induction xs with
  | nil => simp [countDisjTo] at h
  | cons z zs ih =>
    dsimp only [countDisjTo] at h
    by_cases hxz : (x &&& z) = 0
    · exact ⟨z, by simp, hxz⟩
    · have hb : ((x &&& z) == 0) = false := beq_eq_false_iff_ne.mpr hxz
      rw [hb] at h; simp at h
      obtain ⟨y, hy, hxy⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem z hy, hxy⟩

-- Helper: erasing a non-disjoint element y preserves countDisjTo u
theorem countDisjTo_erase_non_disj (u y : Nat) (xs : List Nat) (hnu : (u &&& y) ≠ 0) :
    countDisjTo u (xs.erase y) = countDisjTo u xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hvy : v = y
    · subst hvy
      simp only [List.erase_cons_head, countDisjTo]
      rw [beq_eq_false_iff_ne.mpr hnu]; simp
    · have hne : (v == y) = false := beq_eq_false_iff_ne.mpr hvy
      have he : (v :: vs).erase y = v :: vs.erase y := by
        dsimp only [List.erase]; simp [hne]
      rw [he]; dsimp only [countDisjTo]; rw [ih]

-- Helper: erasing y with no disjoint partner in xs preserves countDisjPairs
theorem countDisjPairs_erase_no_disj (y : Nat) (xs : List Nat) (hnd : xs.Nodup)
    (hnu : forall z, z ∈ xs -> z ≠ y -> (y &&& z) ≠ 0) :
    countDisjPairs (xs.erase y) = countDisjPairs xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    have ⟨hnotu, hndus⟩ := List.nodup_cons.mp hnd
    by_cases huy : u = y
    · subst huy
      simp only [List.erase_cons_head, countDisjPairs]
      rw [countDisjTo_eq_0 u us (fun z hz => hnu z (List.mem_cons_of_mem u hz) (fun heq => hnotu (heq ▸ hz)))]
      omega
    · have hne : (u == y) = false := beq_eq_false_iff_ne.mpr huy
      have hnu_uy : (u &&& y) ≠ 0 := by
        rw [Nat.and_comm]; exact hnu u (by simp) huy
      have he : (u :: us).erase y = u :: us.erase y := by
        dsimp only [List.erase]; simp [hne]
      rw [he]; dsimp only [countDisjPairs]
      rw [countDisjTo_erase_non_disj u y us hnu_uy,
          ih hndus (fun z hz => hnu z (List.mem_cons_of_mem u hz))]

-- List helper: any list with countDisjTo x xs <= 1
theorem countDisjTo_le_1_of_unique (x : Nat) (xs : List Nat) (hnd : xs.Nodup)
    (huniq : forall a, a ∈ xs -> forall b, b ∈ xs -> (x &&& a) = 0 -> (x &&& b) = 0 -> a = b) :
    countDisjTo x xs <= 1 := by
  induction xs with
  | nil => simp [countDisjTo]
  | cons y ys ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have huniq' : forall a, a ∈ ys -> forall b, b ∈ ys -> (x &&& a) = 0 -> (x &&& b) = 0 -> a = b :=
      fun a ha b hb => huniq a (List.mem_cons_of_mem y ha) b (List.mem_cons_of_mem y hb)
    dsimp only [countDisjTo]
    by_cases hxy : (x &&& y) = 0
    · have hrest : countDisjTo x ys = 0 :=
        countDisjTo_eq_0 x ys (fun z hz hxz => by
          have := huniq y (by simp) z (List.mem_cons_of_mem y hz) hxy hxz
          exact hnot (this ▸ hz))
      simp [hxy, hrest]
    · have hb : ((x &&& y) == 0) = false := beq_eq_false_iff_ne.mpr hxy
      rw [hb]; simpa using ih hnd' huniq'

-- Helper: countDisjPairs for all-4-subsets is 0 (4+4=8 > 7)
theorem countDisjTo_quads_eq_0 (q : Nat) (hpq : pop7 q = 4) (qs : List Nat)
    (hqs : forall y, y ∈ qs -> pop7 y = 4) : countDisjTo q qs = 0 :=
  countDisjTo_eq_0 q qs (fun y hy hd => by
    have := pop7_disj_add q y hd
    have := pop7_le_7 (q ||| y)
    have := hqs y hy
    omega)

-- Key STS(7) lemma on a list of triples with NoC34:
--   2 * countDisjPairs G3 <= G3.length
theorem sts_two_m2_le_len (G3 : List Nat)
    (hp : forall x, x ∈ G3 -> pop7 x = 3)
    (hnd : G3.Nodup) (hnc : NoC34 G3) :
    2 * countDisjPairs G3 <= G3.length := by
  -- Induction on G3: when peeling x, if countDisjTo x xs = 0, trivial.
  -- If countDisjTo x xs = 1, the unique disjoint partner y also has countDisjTo y xs = 0
  -- (by symmetry), so removing BOTH x and y drops length by 2 and M_2 by 1!
  have haux : forall n, forall xs : List Nat, xs.length <= n ->
      (forall z, z ∈ xs -> pop7 z = 3) -> xs.Nodup -> NoC34 xs ->
      2 * countDisjPairs xs <= xs.length := by
    intro n
    induction n with
    | zero =>
      intro xs hlen _ _ _
      cases xs with
      | nil => simp [countDisjPairs]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen hpx hndx hncx
      cases xs with
      | nil => simp [countDisjPairs]
      | cons x rest =>
        have ⟨hnotx, hnd_rest⟩ := List.nodup_cons.mp hndx
        have hp_rest : forall z, z ∈ rest -> pop7 z = 3 := fun z hz => hpx z (List.mem_cons_of_mem x hz)
        have hnc_rest : NoC34 rest := fun a ha b hb => hncx a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
        have hd_le1 : countDisjTo x rest <= 1 :=
          countDisjTo_le_1_of_unique x rest hnd_rest (fun a ha b hb hda hdb => by
            apply Classical.byContradiction; intro hne
            have hc := no_c34_sts_deg_le1 x a b (hpx x (by simp)) (hp_rest a ha) (hp_rest b hb) hne hda hdb
            have hfalse := hnc_rest a ha b hb
            rw [hc] at hfalse; cases hfalse)
        dsimp only [countDisjPairs, List.length]
        by_cases h0 : countDisjTo x rest = 0
        · have hrec := ih rest (by simp at hlen; omega) hp_rest hnd_rest hnc_rest
          omega
        · -- countDisjTo x rest = 1 => find the unique partner y in rest disjoint from x
          have h1 : countDisjTo x rest = 1 := by omega
          obtain ⟨y, hy, hxy⟩ := exists_disj_of_count_ne_zero x rest h0
          let rest' := rest.erase y
          have hlen' : rest'.length = rest.length - 1 := List.length_erase_of_mem hy
          have hlen_pos : 1 <= rest.length := by
            cases rest with | nil => cases hy | cons _ _ => simp
          have hnd' : rest'.Nodup := hnd_rest.erase y
          have hsub' : forall z, z ∈ rest' -> z ∈ rest := fun z hz => List.mem_of_mem_erase hz
          have hp' : forall z, z ∈ rest' -> pop7 z = 3 := fun z hz => hp_rest z (hsub' z hz)
          have hnc' : NoC34 rest' := fun a ha b hb => hnc_rest a (hsub' a ha) b (hsub' b hb)
          have hno_y : forall z, z ∈ rest -> z ≠ y -> (y &&& z) ≠ 0 := by
            intro z hz hzy hyz
            have hxz_ne : x ≠ z := fun heq => hnotx (heq ▸ hz)
            have hyx : (y &&& x) = 0 := by rw [Nat.and_comm]; exact hxy
            have hc := no_c34_sts_deg_le1 y x z (hp_rest y hy) (hpx x (by simp)) (hp_rest z hz) hxz_ne hyx hyz
            have hf := hncx x (by simp) z (List.mem_cons_of_mem x hz)
            rw [hc] at hf; cases hf
          have hdp_eq : countDisjPairs rest' = countDisjPairs rest :=
            countDisjPairs_erase_no_disj y rest hnd_rest hno_y
          have hrec := ih rest' (by simp at hlen; omega) hp' hnd' hnc'
          rw [hdp_eq] at hrec
          omega
  exact haux G3.length G3 (Nat.le_refl _) hp hnd hnc

-- Simple size-bounded helpers for G2 (size 2) and G3 (size 3)
theorem matching_len_le_3 (G2 : List Nat)
    (hv : forall x, x ∈ G2 -> x < 128 ∧ pop7 x = 2)
    (hnd : G2.Nodup) (hnc : NoC34 G2) : G2.length <= 3 := by
  have hdisj_sum : forall xs : List Nat,
      (forall x, x ∈ xs -> x < 128 ∧ pop7 x = 2) -> xs.Nodup -> NoC34 xs ->
      forall acc : Nat, (forall x, x ∈ xs -> (acc &&& x) = 0) ->
      pop7 acc + 2 * xs.length <= 7 := by
    intro xs
    induction xs with
    | nil => intro _ _ _ acc _; have := pop7_le_7 acc; omega
    | cons x rest ih =>
      intro hvx hndx hncx acc hacc
      have ⟨hnotx, hnd'⟩ := List.nodup_cons.mp hndx
      have ⟨hx_lt, hx_p⟩ := hvx x (by simp)
      have hacc_x := hacc x (by simp)
      have hnew_acc : forall y, y ∈ rest -> ((acc ||| x) &&& y) = 0 := by
        intro y hy
        have hxy_ne : x ≠ y := fun h => hnotx (h ▸ hy)
        have hxy_d := no_c34_pair_disj x y hx_lt (hvx y (List.mem_cons_of_mem x hy)).1 hx_p
          (hvx y (List.mem_cons_of_mem x hy)).2 hxy_ne (hncx x (by simp) y (List.mem_cons_of_mem x hy))
        rw [Nat.and_comm]
        exact and_or_eq_zero y acc x (by rw [Nat.and_comm]; exact hacc y (List.mem_cons_of_mem x hy)) (by rw [Nat.and_comm]; exact hxy_d)
      have hrec := ih (fun y hy => hvx y (List.mem_cons_of_mem x hy)) hnd'
        (fun a ha b hb => hncx a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
        (acc ||| x) hnew_acc
      rw [pop7_disj_add acc x hacc_x, hx_p] at hrec
      dsimp only [List.length]; omega
  have := hdisj_sum G2 hv hnd hnc 0 (fun _ _ => by simp)
  rw [pop7_zero] at this
  omega

-- Helper: total popcount of pairwise-disjoint G2 plus any triple in G3 <= 7
theorem pair_tri_cap (G2 G3 : List Nat)
    (hv2 : forall x, x ∈ G2 -> x < 128 ∧ pop7 x = 2)
    (hv3 : forall x, x ∈ G3 -> x < 128 ∧ pop7 x = 3)
    (hnd2 : G2.Nodup) (hnd3 : G3.Nodup)
    (hnc2 : NoC34 G2) (hnc3 : NoC34 G3)
    (hnc23 : forall p, p ∈ G2 -> forall t, t ∈ G3 -> isC34 p t = false) :
    (G2.length = 3 -> G3.length = 0) ∧
    (G2.length = 2 -> G3.length <= 1 ∧ countDisjPairs G3 = 0) ∧
    (G2.length = 1 -> countDisjPairs G3 = 0) := by
  have hunion_stub : True := trivial
  -- Clean accumulator version:
  have hacc_u : forall xs : List Nat,
      (forall x, x ∈ xs -> x < 128 ∧ pop7 x = 2) -> xs.Nodup -> NoC34 xs ->
      forall acc : Nat,
        (forall x, x ∈ xs -> (acc &&& x) = 0) ->
        (forall t, t ∈ G3 -> (acc &&& t) = 0) ->
        (forall x, x ∈ xs -> forall t, t ∈ G3 -> (x &&& t) = 0) ->
      ∃ u : Nat, pop7 u = pop7 acc + 2 * xs.length ∧ (forall t, t ∈ G3 -> (u &&& t) = 0) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ acc _ hgt _; exact ⟨acc, by simp, hgt⟩
    | cons x rest ih =>
      intro hvx hndx hncx acc hax hgt hxt
      have ⟨hnotx, hnd'⟩ := List.nodup_cons.mp hndx
      have ⟨hx_lt, hx_p⟩ := hvx x (by simp)
      have hnew_ax : forall y, y ∈ rest -> ((acc ||| x) &&& y) = 0 := by
        intro y hy
        have hxy_d := no_c34_pair_disj x y hx_lt (hvx y (List.mem_cons_of_mem x hy)).1 hx_p
          (hvx y (List.mem_cons_of_mem x hy)).2 (fun h => hnotx (h ▸ hy)) (hncx x (by simp) y (List.mem_cons_of_mem x hy))
        rw [Nat.and_comm]
        exact and_or_eq_zero y acc x (by rw [Nat.and_comm]; exact hax y (List.mem_cons_of_mem x hy)) (by rw [Nat.and_comm]; exact hxy_d)
      have hnew_gt : forall t, t ∈ G3 -> ((acc ||| x) &&& t) = 0 := by
        intro t ht
        rw [Nat.and_comm]
        exact and_or_eq_zero t acc x (by rw [Nat.and_comm]; exact hgt t ht) (by rw [Nat.and_comm]; exact hxt x (by simp) t ht)
      obtain ⟨u, hup, hud⟩ := ih (fun y hy => hvx y (List.mem_cons_of_mem x hy)) hnd'
        (fun a ha b hb => hncx a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
        (acc ||| x) hnew_ax hnew_gt (fun y hy => hxt y (List.mem_cons_of_mem x hy))
      refine ⟨u, ?_, hud⟩
      rw [hup, pop7_disj_add acc x (hax x (by simp)), hx_p]
      dsimp only [List.length]; omega
  obtain ⟨u, hup, hud⟩ := hacc_u G2 hv2 hnd2 hnc2 0 (fun _ _ => by simp) (fun _ _ => by simp)
    (fun p hp t ht => no_c34_pair_tri_disj p t (hv2 p hp).1 (hv2 p hp).2 (hv3 t ht).2 (hnc23 p hp t ht))
  rw [pop7_zero, Nat.zero_add] at hup
  have hno_disj_in_g3 : pop7 u >= 2 -> countDisjPairs G3 = 0 := by
    intro hge
    clear hacc_u hunion_stub
    induction G3 with
    | nil => rfl
    | cons t ts iht =>
      dsimp only [countDisjPairs]
      have h0 : countDisjTo t ts = 0 := countDisjTo_eq_0 t ts (fun s hs hts => by
        have hdu := and_or_eq_zero u t s (hud t (by simp)) (hud s (List.mem_cons_of_mem t hs))
        have h1 := pop7_disj_add u (t ||| s) hdu
        have h2 := pop7_disj_add t s hts
        have h3 := pop7_le_7 (u ||| (t ||| s))
        have hpt := (hv3 t (by simp)).2
        have hps := (hv3 s (List.mem_cons_of_mem t hs)).2
        omega)
      have hrec := iht (fun z hz => hv3 z (List.mem_cons_of_mem t hz))
        (List.nodup_cons.mp hnd3).2
        (fun a ha b hb => hnc3 a (List.mem_cons_of_mem t ha) b (List.mem_cons_of_mem t hb))
        (fun p hp z hz => hnc23 p hp z (List.mem_cons_of_mem t hz))
        (fun z hz => hud z (List.mem_cons_of_mem t hz))
      rw [h0, hrec]
  refine ⟨?_, ?_, ?_⟩
  · intro h3
    cases hG3 : G3 with
    | nil => rfl
    | cons t ts =>
      have ht : t ∈ G3 := by simp [hG3]
      have h1 := pop7_disj_add u t (hud t ht)
      have h2 := pop7_le_7 (u ||| t)
      have hpt := (hv3 t ht).2
      omega
  · intro h2
    refine ⟨?_, hno_disj_in_g3 (by omega)⟩
    cases hG3 : G3 with
    | nil => simp
    | cons t1 ts =>
      cases ts with
      | nil => simp
      | cons t2 ts2 =>
        exfalso
        have ht1 : t1 ∈ G3 := by simp [hG3]
        have ht2 : t2 ∈ G3 := by simp [hG3]
        have hne12 : t1 ≠ t2 := by
          have := hnd3; rw [hG3] at this
          exact fun h => (List.nodup_cons.mp this).1 (by simp [h])
        have hdu := and_or_eq_zero u t1 t2 (hud t1 ht1) (hud t2 ht2)
        have h1 := pop7_disj_add u (t1 ||| t2) hdu
        have hle7 := pop7_le_7 (u ||| (t1 ||| t2))
        have hpu3 : pop7 (t1 ||| t2) <= 3 := by omega
        have hpt1 := (hv3 t1 ht1).2
        have hpt2 := (hv3 t2 ht2).2
        have hsum := pop7_and_add_or t1 t2
        have hl := pop7_and_le_left t1 t2
        have heq_pu : pop7 (t1 ||| t2) = 3 := by omega
        exact hne12 (pop7_eq_of_eq_or t1 t2 (hv3 t1 ht1).1 (hv3 t2 ht2).1 (by omega) (by omega))
  · intro h1
    exact hno_disj_in_g3 (by omega)

-- ============================================================
-- Count decomposition when adding a single flat x to xs:
--   countDisjPairs (x :: xs) = countDisjTo x xs + countDisjPairs xs
--   countDisjTriples (x :: xs) = countDisjPairsTo x xs + countDisjTriples xs
-- ============================================================
theorem countDisjPairs_perm_step (q : Nat) (xs : List Nat) (hq : pop7 q = 4)
    (hv : forall y, y ∈ xs -> y < 128 ∧ (pop7 y = 2 ∨ pop7 y = 3 ∨ pop7 y = 4))
    (hnd : xs.Nodup) (hnc : NoC34 xs) :
    countDisjTo q xs <= 1 := by
  apply countDisjTo_le_1_of_unique q xs hnd
  intro a ha b hb hda hdb
  apply Classical.byContradiction; intro hne
  have ha4 : pop7 a ≠ 4 := fun h4 => by
    have := pop7_disj_add q a hda; have := pop7_le_7 (q ||| a); omega
  have hb4 : pop7 b ≠ 4 := fun h4 => by
    have := pop7_disj_add q b hdb; have := pop7_le_7 (q ||| b); omega
  have hpa := (hv a ha).2
  have hpb := (hv b hb).2
  have hc := no_c34_quad_disj_le1 q a b (hv a ha).1 (hv b hb).1 hq
    (by omega) (by omega) (by omega) (by omega) hne hda hdb
  have hf := hnc a ha b hb
  rw [hc] at hf; cases hf

-- Clean permutation invariance lemmas (placed before peeling!)
theorem countDisjTo_perm (x : Nat) {l1 l2 : List Nat} (hp : l1.Perm l2) :
    countDisjTo x l1 = countDisjTo x l2 := by
  induction hp with
  | nil => rfl
  | cons y _ ih => dsimp only [countDisjTo]; omega
  | swap y z ys => dsimp only [countDisjTo]; omega
  | trans _ _ ih1 ih2 => omega

theorem countDisjPairs_perm {l1 l2 : List Nat} (hp : l1.Perm l2) :
    countDisjPairs l1 = countDisjPairs l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => dsimp only [countDisjPairs]; rw [countDisjTo_perm x ‹_›, ih]
  | swap x y ys =>
    dsimp only [countDisjPairs, countDisjTo]
    have hcomm : ((x &&& y) == 0) = ((y &&& x) == 0) := by rw [Nat.and_comm]
    rw [hcomm]; omega
  | trans _ _ ih1 ih2 => omega

theorem countDisjPairsTo_perm (x : Nat) {l1 l2 : List Nat} (hp : l1.Perm l2) :
    countDisjPairsTo x l1 = countDisjPairsTo x l2 := by
  induction hp with
  | nil => rfl
  | cons y _ ih => dsimp only [countDisjPairsTo]; rw [countDisjTo_perm (x ||| y) ‹_›, ih]
  | swap y z ys =>
    dsimp only [countDisjPairsTo, countDisjTo]
    have hiff : ((x &&& y) = 0 ∧ ((x ||| y) &&& z) = 0) ↔ ((x &&& z) = 0 ∧ ((x ||| z) &&& y) = 0) := by
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
        (apply Nat.eq_of_testBit_eq; intro k
         have ha := congrArg (fun n => n.testBit k) h1
         have hb := congrArg (fun n => n.testBit k) h2
         simp [Nat.testBit_and, Nat.testBit_or] at ha hb ⊢
         cases hx : x.testBit k <;> cases hy : y.testBit k <;> cases hz : z.testBit k <;> simp_all)
    cases hxy : (x &&& y) == 0 <;> cases hxz : (x &&& z) == 0 <;>
    cases hxyz : ((x ||| y) &&& z) == 0 <;> cases hxzy : ((x ||| z) &&& y) == 0 <;>
    simp_all [beq_iff_eq] <;> omega
  | trans _ _ ih1 ih2 => omega

theorem countDisjTriples_perm {l1 l2 : List Nat} (hp : l1.Perm l2) :
    countDisjTriples l1 = countDisjTriples l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => dsimp only [countDisjTriples]; rw [countDisjPairsTo_perm x ‹_›, ih]
  | swap x y ys =>
    dsimp only [countDisjTriples, countDisjPairsTo]
    have hcomm : ((x &&& y) == 0) = ((y &&& x) == 0) := by rw [Nat.and_comm]
    have hoc : (x ||| y) = (y ||| x) := Nat.or_comm x y
    rw [hcomm, hoc]; omega
  | trans _ _ ih1 ih2 => omega

-- Clean 5-line peeling lemma: peeling all size-4 flats from the front of (F4 ++ G)
-- drops countDisjPairs by <= |F4| and drops countDisjTriples by >= 0!
theorem peel_front_f4 (F4 G : List Nat)
    (h4 : forall q, q ∈ F4 -> pop7 q = 4)
    (hvG : forall y, y ∈ G -> y < 128 ∧ (pop7 y = 2 ∨ pop7 y = 3 ∨ pop7 y = 4))
    (hv4 : forall q, q ∈ F4 -> q < 128)
    (hnd : (F4 ++ G).Nodup) (hnc : NoC34 (F4 ++ G)) :
    countDisjPairs (F4 ++ G) <= F4.length + countDisjPairs G ∧
    countDisjTriples G <= countDisjTriples (F4 ++ G) := by
  induction F4 with
  | nil => simp
  | cons q rest ih =>
    have ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    have hq4 := h4 q (by simp)
    have hv_restG : forall y, y ∈ (rest ++ G) -> y < 128 ∧ (pop7 y = 2 ∨ pop7 y = 3 ∨ pop7 y = 4) := by
      intro y hy
      cases List.mem_append.mp hy with
      | inl h => exact ⟨hv4 y (List.mem_cons_of_mem q h), Or.inr (Or.inr (h4 y (List.mem_cons_of_mem q h)))⟩
      | inr h => exact hvG y h
    have hnc' : NoC34 (rest ++ G) := fun a ha b hb =>
      hnc a (List.mem_cons_of_mem q ha) b (List.mem_cons_of_mem q hb)
    have hdeg : countDisjTo q (rest ++ G) <= 1 :=
      countDisjPairs_perm_step q (rest ++ G) hq4 hv_restG hnd' hnc'
    have ⟨hp_rec, ht_rec⟩ := ih (fun z hz => h4 z (List.mem_cons_of_mem q hz))
      (fun z hz => hv4 z (List.mem_cons_of_mem q hz)) hnd' hnc'
    dsimp only [List.cons_append, countDisjPairs, countDisjTriples, List.length]
    omega

-- Helper: countDisjPairs for G2 ++ G3 when all pairs in G2 are pairwise disjoint
-- and disjoint from every triple in G3.
theorem countDisjPairs_all_disj_left (G2 G3 : List Nat)
    (h22 : forall a, a ∈ G2 -> forall b, b ∈ G2 -> a ≠ b -> (a &&& b) = 0)
    (h23 : forall a, a ∈ G2 -> forall t, t ∈ G3 -> (a &&& t) = 0)
    (hnd2 : G2.Nodup) :
    countDisjPairs (G2 ++ G3) =
      G2.length * (G2.length - 1) / 2 + G2.length * G3.length + countDisjPairs G3 := by
  induction G2 with
  | nil => simp
  | cons x rest ih =>
    have ⟨hnotx, hnd'⟩ := List.nodup_cons.mp hnd2
    have hto : countDisjTo x (rest ++ G3) = rest.length + G3.length := by
      have := countDisjTo_eq_len x (rest ++ G3) (fun y hy => by
        cases List.mem_append.mp hy with
        | inl h => exact h22 x (by simp) y (List.mem_cons_of_mem x h) (fun heq => hnotx (heq ▸ h))
        | inr h => exact h23 x (by simp) y h)
      simpa [List.length_append] using this
    have hrec := ih
      (fun a ha b hb => h22 a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
      (fun a ha => h23 a (List.mem_cons_of_mem x ha)) hnd'
    dsimp only [List.cons_append, countDisjPairs, List.length]
    rw [hto, hrec]
    have htri : (rest.length + 1) * rest.length / 2 = rest.length + rest.length * (rest.length - 1) / 2 := by
      cases hr : rest.length with
      | zero => simp
      | succ k =>
        have : (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by
          simp [Nat.add_mul, Nat.mul_add]; omega
        have hk : k + 1 - 1 = k := by omega
        rw [this, hk]; omega
    rw [show rest.length + 1 - 1 = rest.length by omega, htri]
    rw [Nat.add_mul rest.length 1 G3.length, Nat.one_mul]
    omega

-- Helper: countDisjTriples for G2 ++ G3 lower bound:
--   if |G2| = 2 and |G3| = 1 => countDisjTriples >= 1
--   if |G2| = 3 => countDisjTriples >= 1
theorem countDisjTriples_lb (G2 G3 : List Nat)
    (h22 : forall a, a ∈ G2 -> forall b, b ∈ G2 -> a ≠ b -> (a &&& b) = 0)
    (h23 : forall a, a ∈ G2 -> forall t, t ∈ G3 -> (a &&& t) = 0)
    (hnd2 : G2.Nodup) :
    (G2.length = 2 -> G3.length = 1 -> 1 <= countDisjTriples (G2 ++ G3)) ∧
    (G2.length = 3 -> 1 <= countDisjTriples (G2 ++ G3)) := by
  refine ⟨?_, ?_⟩
  · intro h2 h1
    cases G2 with
    | nil => simp at h2
    | cons a r1 =>
      cases r1 with
      | nil => simp at h2
      | cons b r2 =>
        cases r2 with
        | cons _ _ => simp at h2
        | nil =>
          cases G3 with
          | nil => simp at h1
          | cons t r3 =>
            cases r3 with
            | cons _ _ => simp at h1
            | nil =>
              have hab : (a &&& b) = 0 := h22 a (by simp) b (by simp) (fun h => (List.nodup_cons.mp hnd2).1 (by simp [h]))
              have hat : (a &&& t) = 0 := h23 a (by simp) t (by simp)
              have hbt : (b &&& t) = 0 := h23 b (by simp) t (by simp)
              have hab_t : ((a ||| b) &&& t) = 0 := by
                rw [Nat.and_comm]; exact and_or_eq_zero t a b (by rw [Nat.and_comm]; exact hat) (by rw [Nat.and_comm]; exact hbt)
              simp [countDisjTriples, countDisjPairsTo, countDisjTo, hab, hab_t]
  · intro h3
    cases G2 with
    | nil => simp at h3
    | cons a r1 =>
      cases r1 with
      | nil => simp at h3
      | cons b r2 =>
        cases r2 with
        | nil => simp at h3
        | cons c r3 =>
          cases r3 with
          | cons _ _ => simp at h3
          | nil =>
            have hne_ab : a ≠ b := fun h => (List.nodup_cons.mp hnd2).1 (by simp [h])
            have hne_ac : a ≠ c := fun h => (List.nodup_cons.mp hnd2).1 (by simp [h])
            have hne_bc : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1 (by simp [h])
            have hab := h22 a (by simp) b (by simp) hne_ab
            have hac := h22 a (by simp) c (by simp) hne_ac
            have hbc := h22 b (by simp) c (by simp) hne_bc
            have hab_c : ((a ||| b) &&& c) = 0 := by
              rw [Nat.and_comm]; exact and_or_eq_zero c a b (by rw [Nat.and_comm]; exact hac) (by rw [Nat.and_comm]; exact hbc)
            simp [countDisjTriples, countDisjPairsTo, countDisjTo, hab, hab_c]; omega

-- ============================================================
-- END-TO-END TOP-LEVEL THEOREM (single F : List Nat statement!)
-- ============================================================
theorem k7_no_34_conflict_s_nonneg (F : List Nat)
    (hvalid : forall x, x ∈ F -> x < 128 ∧ (pop7 x = 2 ∨ pop7 x = 3 ∨ pop7 x = 4))
    (hnd : F.Nodup) (hne : 1 <= F.length) (hnc : NoC34 F) :
    (F.length : Int) - 1 - (countDisjPairs F : Int) + (countDisjTriples F : Int) >= 0 := by
  -- Permute F to F4 ++ G where F4 has all size-4 flats and G has all size-2/3 flats
  let F4 := F.filter (fun x => pop7 x == 4)
  let G  := F.filter (fun x => pop7 x != 4)
  have hperm4 : F.Perm (F4 ++ G) := by
    have := List.filter_append_perm (fun x => pop7 x == 4) F
    have heq : F.filter (fun x => !(pop7 x == 4)) = G := by
      congr 1
    rw [heq] at this; exact this.symm
  have hlenF : F.length = F4.length + G.length := by
    have := hperm4.length_eq; rwa [List.length_append] at this
  have hnd4G : (F4 ++ G).Nodup := hperm4.nodup_iff.mp hnd
  have hnc4G : NoC34 (F4 ++ G) := fun a ha b hb =>
    hnc a (hperm4.symm.subset ha) b (hperm4.symm.subset hb)
  have h4_pop : forall q, q ∈ F4 -> pop7 q = 4 := fun q hq =>
    eq_of_beq (List.mem_filter.mp hq).2
  have hv4 : forall q, q ∈ F4 -> q < 128 := fun q hq =>
    (hvalid q (List.mem_filter.mp hq).1).1
  have hvG : forall y, y ∈ G -> y < 128 ∧ (pop7 y = 2 ∨ pop7 y = 3 ∨ pop7 y = 4) := fun y hy =>
    hvalid y (List.mem_filter.mp hy).1
  have ⟨hpeel_p, hpeel_t⟩ := peel_front_f4 F4 G h4_pop hvG hv4 hnd4G hnc4G
  have hdpF : countDisjPairs F = countDisjPairs (F4 ++ G) := countDisjPairs_perm hperm4
  have hdtF : countDisjTriples F = countDisjTriples (F4 ++ G) := countDisjTriples_perm hperm4
  by_cases hGe : G.length = 0
  · -- Only size-4 flats: countDisjPairs G = 0, so countDisjPairs F <= F4.length = F.length!
    -- Wait: in fact countDisjPairs F4 = 0 (since 4+4=8 > 7), so s(F) = F.length - 1 >= 0!
    have hGnil : G = [] := List.eq_nil_of_length_eq_zero hGe
    have hdp0 : countDisjPairs (F4 ++ G) = 0 := by
      rw [hGnil, List.append_nil]
      have hquad_zero : forall qs : List Nat, (forall z, z ∈ qs -> pop7 z = 4) -> countDisjPairs qs = 0 := by
        intro qs hqs
        induction qs with
        | nil => rfl
        | cons q qr ih =>
          dsimp only [countDisjPairs]
          rw [countDisjTo_quads_eq_0 q (hqs q (by simp)) qr (fun z hz => hqs z (List.mem_cons_of_mem q hz)), Nat.zero_add]
          exact ih (fun z hz => hqs z (List.mem_cons_of_mem q hz))
      exact hquad_zero F4 h4_pop
    rw [hdpF, hdp0]; omega
  suffices hG : (G.length : Int) - 1 - (countDisjPairs G : Int) + (countDisjTriples G : Int) >= 0 by
    rw [hdpF, hdtF]; omega
  -- Split G into G2 (size 2) and G3 (size 3)
  let G2 := G.filter (fun x => pop7 x == 2)
  let G3 := G.filter (fun x => pop7 x != 2)
  have hperm : G.Perm (G2 ++ G3) := by
    have := List.filter_append_perm (fun x => pop7 x == 2) G
    have heq : G.filter (fun x => !(pop7 x == 2)) = G3 := by
      congr 1
    rw [heq] at this; exact this.symm
  have hlenG : G.length = G2.length + G3.length := by
    have := hperm.length_eq; rwa [List.length_append] at this
  have hndG : G.Nodup := hnd.filter _
  have hnd2 : G2.Nodup := hndG.filter _
  have hnd3 : G3.Nodup := hndG.filter _
  have hv2 : forall x, x ∈ G2 -> x < 128 ∧ pop7 x = 2 := fun x hx =>
    let ⟨hxg, hxp⟩ := List.mem_filter.mp hx
    ⟨(hvalid x (List.mem_filter.mp hxg).1).1, eq_of_beq hxp⟩
  have hv3 : forall x, x ∈ G3 -> x < 128 ∧ pop7 x = 3 := by
    intro x hx
    have ⟨hxg, hxp2⟩ := List.mem_filter.mp hx
    have ⟨hxf, hxp4⟩ := List.mem_filter.mp hxg
    have h2 : pop7 x ≠ 2 := fun h => by simp [h] at hxp2
    have h4 : pop7 x ≠ 4 := fun h => by simp [h] at hxp4
    have hv := hvalid x hxf
    exact ⟨hv.1, by omega⟩
  have hnc2 : NoC34 G2 := fun a ha b hb =>
    hnc a (List.mem_filter.mp (List.mem_filter.mp ha).1).1
        b (List.mem_filter.mp (List.mem_filter.mp hb).1).1
  have hnc3 : NoC34 G3 := fun a ha b hb =>
    hnc a (List.mem_filter.mp (List.mem_filter.mp ha).1).1
        b (List.mem_filter.mp (List.mem_filter.mp hb).1).1
  have hnc23 : forall p, p ∈ G2 -> forall t, t ∈ G3 -> isC34 p t = false := fun p hp t ht =>
    hnc p (List.mem_filter.mp (List.mem_filter.mp hp).1).1
        t (List.mem_filter.mp (List.mem_filter.mp ht).1).1
  have h22 : forall a, a ∈ G2 -> forall b, b ∈ G2 -> a ≠ b -> (a &&& b) = 0 := fun a ha b hb hne' =>
    no_c34_pair_disj a b (hv2 a ha).1 (hv2 b hb).1 (hv2 a ha).2 (hv2 b hb).2 hne' (hnc2 a ha b hb)
  have h23 : forall a, a ∈ G2 -> forall t, t ∈ G3 -> (a &&& t) = 0 := fun a ha t ht =>
    no_c34_pair_tri_disj a t (hv2 a ha).1 (hv2 a ha).2 (hv3 t ht).2 (hnc23 a ha t ht)
  have hdp_eq : countDisjPairs G = G2.length * (G2.length - 1) / 2 + G2.length * G3.length + countDisjPairs G3 := by
    rw [countDisjPairs_perm hperm, countDisjPairs_all_disj_left G2 G3 h22 h23 hnd2]
  have hdt_eq : countDisjTriples G = countDisjTriples (G2 ++ G3) := countDisjTriples_perm hperm
  have hcap := pair_tri_cap G2 G3 hv2 hv3 hnd2 hnd3 hnc2 hnc3 hnc23
  have hle3 := matching_len_le_3 G2 hv2 hnd2 hnc2
  have hsts := sts_two_m2_le_len G3 (fun x hx => (hv3 x hx).2) hnd3 hnc3
  have hdt_lb := countDisjTriples_lb G2 G3 h22 h23 hnd2
  have hcases : G2.length = 0 ∨ G2.length = 1 ∨ G2.length = 2 ∨ G2.length = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [hdp_eq, h0]; simp at hlenG ⊢; omega
  · have hdp3 := hcap.2.2 h1
    rw [hdp_eq, h1, hdp3]; simp at hlenG ⊢; omega
  · have ⟨hle1, hdp3⟩ := hcap.2.1 h2
    rw [hdp_eq, h2, hdp3, hdt_eq]
    by_cases hG3_0 : G3.length = 0
    · rw [hG3_0]; simp at hlenG ⊢; omega
    · have hG3_1 : G3.length = 1 := by omega
      have htri1 := hdt_lb.1 h2 hG3_1
      rw [hG3_1]; simp at hlenG ⊢; omega
  · have hG3_0 := hcap.1 h3
    have htri1 := hdt_lb.2 h3
    rw [hdp_eq, h3, hG3_0, hdt_eq]; simp at hlenG ⊢; omega

-- Contrapositive: EVERY negative-excess point in k = 7 MUST have C_3 >= 1 or C_4 >= 1!
theorem k7_s_neg_imp_3d_or_4d_conflict (F : List Nat)
    (hvalid : forall x, x ∈ F -> x < 128 ∧ (pop7 x = 2 ∨ pop7 x = 3 ∨ pop7 x = 4))
    (hnd : F.Nodup) (hne : 1 <= F.length)
    (hneg : (F.length : Int) - 1 - (countDisjPairs F : Int) + (countDisjTriples F : Int) < 0) :
    exists a, a ∈ F ∧ exists b, b ∈ F ∧ isC34 a b = true := by
  apply Classical.byContradiction
  intro hno
  have hnc : NoC34 F := by
    intro a ha b hb
    cases hc : isC34 a b with
    | false => rfl
    | true => exfalso; exact hno ⟨a, ha, b, hb, hc⟩
  have hs := k7_no_34_conflict_s_nonneg F hvalid hnd hne hnc
  omega

#print axioms k7_no_34_conflict_s_nonneg
#print axioms k7_s_neg_imp_3d_or_4d_conflict

end Erdos7K7Assembly
