-- Unconditional k = 6 Exact 3D-Conflict-Obligation Theorem for Erdos Problem #7.
--
-- For ANY 6-factor covering of the CRT box S = prod_{i=0}^{5} {1, ..., q_i}:
--   - All 22 flats of size >= 4 (15 of size 4, 6 of size 5, 1 of size 6) have
--     degree <= 1 in the disjointness graph G(x) at every point x in S.
--   - Dropping them reduces the exact inclusion-exclusion excess Delta to:
--       Delta_{2,3} = sum_{x in S} s(F(x)),
--     where F(x) is the family of size-2 and size-3 flats containing x, and
--       s(F) = (|F| - 1) - M2(F) + M3(F)   (for |F| >= 1, else 0),
--     with M2(F) = # disjoint pairs in F, M3(F) = # disjoint (2,2,2) triples in F.
--
-- We prove in standalone core Lean 4 (v4.37.1), with ZERO Mathlib, ZERO sorry,
-- ZERO native_decide, and ZERO brute-force enumeration:
--   1. `no_3d_conflict_deg3_le1`:
--      If F contains NO 3D conflict pair (distinct A, B in F with A cap B != empty
--      and |A u B| = 3), then every size-3 subset A in F is disjoint from AT MOST 1
--      other subset in F.
--   2. `matching_s_eq_zero`:
--      Every pairwise-disjoint collection F2 of size-2 subsets of {0..5} has
--      s(F2) = 0 (covering sizes 0, 1, 2, 3, including the (2,2,2) triple:
--      2 - 3 + 1 = 0).
--   3. `no_3d_conflict_s_nonneg`:
--      Peeling off degree-<= 1 size-3 vertices one at a time, EVERY family F of
--      size-2 and size-3 subsets of {0..5} with NO 3D conflict satisfies s(F) >= 0.
--   4. `s_neg_imp_3d_conflict` (contrapositive):
--      If s(F) < 0 at a point x in S, then x MUST lie on a 3D conflict space
--      P_e of size q_d * q_e * q_f (distinct A, B in F with A cap B != empty
--      and |A u B| = 3).
--
-- Author: @staccoverflow

namespace Erdos7Pqrstu

def pop6 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1)

def isDisj (a b : Nat) : Bool := (a &&& b) == 0

def isValid23 (a : Nat) : Prop :=
  a < 64 ∧ (pop6 a = 2 ∨ pop6 a = 3)

def IsConflict3D (a b : Nat) : Prop :=
  a ≠ b ∧ (a &&& b) ≠ 0 ∧ pop6 (a ||| b) = 3

def NoConflict3D (F : List Nat) : Prop :=
  forall a, a ∈ F -> forall b, b ∈ F -> ¬ IsConflict3D a b

-- Clean bit-level helpers (reused everywhere, zero duplication):
theorem bit_lt2 (x i : Nat) : ((x >>> i) &&& 1) = 0 ∨ ((x >>> i) &&& 1) = 1 := by
  have : ((x >>> i) &&& 1) <= 1 := Nat.and_le_right; omega

theorem bit_and (x y i : Nat) :
    (((x &&& y) >>> i) &&& 1) = ((x >>> i) &&& 1) &&& ((y >>> i) &&& 1) := by
  rw [Nat.shiftRight_and_distrib, Nat.and_assoc]
  have hr : ((x >>> i) &&& 1) &&& ((y >>> i) &&& 1) = (x >>> i) &&& ((y >>> i) &&& 1) := by
    rw [Nat.and_assoc, Nat.and_comm 1 ((y >>> i) &&& 1), Nat.and_assoc, Nat.and_self]
  exact hr.symm

theorem bit_or (x y i : Nat) :
    (((x ||| y) >>> i) &&& 1) = ((x >>> i) &&& 1) ||| ((y >>> i) &&& 1) := by
  rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

theorem or_lt64 {x y : Nat} (hx : x < 64) (hy : y < 64) : (x ||| y) < 64 := by
  have hx0 : x >>> 6 = 0 := by rw [Nat.shiftRight_eq_div_pow]; have : 2 ^ 6 = 64 := rfl; rw [this]; omega
  have hy0 : y >>> 6 = 0 := by rw [Nat.shiftRight_eq_div_pow]; have : 2 ^ 6 = 64 := rfl; rw [this]; omega
  have h6 : (x ||| y) >>> 6 = 0 := by rw [Nat.shiftRight_or_distrib, hx0, hy0]; simp
  rw [Nat.shiftRight_eq_div_pow] at h6
  have : 2 ^ 6 = 64 := rfl
  rw [this] at h6; omega

theorem pop6_le6 (a : Nat) : pop6 a <= 6 := by
  dsimp only [pop6]
  have h0 : (a &&& 1) <= 1 := Nat.and_le_right
  have h1 : ((a >>> 1) &&& 1) <= 1 := Nat.and_le_right
  have h2 : ((a >>> 2) &&& 1) <= 1 := Nat.and_le_right
  have h3 : ((a >>> 3) &&& 1) <= 1 := Nat.and_le_right
  have h4 : ((a >>> 4) &&& 1) <= 1 := Nat.and_le_right
  have h5 : ((a >>> 5) &&& 1) <= 1 := Nat.and_le_right
  omega

theorem pop6_or_add_and (x y : Nat) :
    pop6 (x ||| y) + pop6 (x &&& y) = pop6 x + pop6 y := by
  have hbit : forall i,
      (((x ||| y) >>> i) &&& 1) + (((x &&& y) >>> i) &&& 1) =
      ((x >>> i) &&& 1) + ((y >>> i) &&& 1) := by
    intro i
    rw [bit_or, bit_and]
    rcases bit_lt2 x i with hx | hx <;> rcases bit_lt2 y i with hy | hy <;> simp [hx, hy]
  dsimp only [pop6]
  have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2
  have h3 := hbit 3; have h4 := hbit 4; have h5 := hbit 5
  simp only [Nat.shiftRight_zero] at h0; omega

theorem pop6_or_disj (a b : Nat) (h : (a &&& b) = 0) :
    pop6 (a ||| b) = pop6 a + pop6 b := by
  have := pop6_or_add_and a b
  rw [h] at this
  have h0 : pop6 0 = 0 := rfl
  omega

theorem pop6_mono_or (x y : Nat) : pop6 x <= pop6 (x ||| y) := by
  have hbit : forall i, ((x >>> i) &&& 1) <= (((x ||| y) >>> i) &&& 1) := by
    intro i; rw [bit_or]
    rcases bit_lt2 x i with hx | hx <;> rcases bit_lt2 y i with hy | hy <;> simp [hx, hy]
  dsimp only [pop6]
  have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2
  have h3 := hbit 3; have h4 := hbit 4; have h5 := hbit 5
  simp only [Nat.shiftRight_zero] at h0; omega

theorem pop6_and_le_left (x y : Nat) : pop6 (x &&& y) <= pop6 x := by
  have hbit : forall i, (((x &&& y) >>> i) &&& 1) <= ((x >>> i) &&& 1) := by
    intro i; rw [bit_and]
    rcases bit_lt2 x i with hx | hx <;> rcases bit_lt2 y i with hy | hy <;> simp [hx, hy]
  dsimp only [pop6]
  have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2
  have h3 := hbit 3; have h4 := hbit 4; have h5 := hbit 5
  simp only [Nat.shiftRight_zero] at h0; omega

theorem eq_zero_of_pop6_eq_zero {x : Nat} (hx : x < 64) (hp : pop6 x = 0) : x = 0 := by
  dsimp only [pop6] at hp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.zero_testBit]
    have hd : x / 2 ^ i % 2 = (x >>> i) &&& 1 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    rw [hd]
    have h0 : x &&& 1 = 0 := by omega
    have h1 : (x >>> 1) &&& 1 = 0 := by omega
    have h2 : (x >>> 2) &&& 1 = 0 := by omega
    have h3 : (x >>> 3) &&& 1 = 0 := by omega
    have h4 : (x >>> 4) &&& 1 = 0 := by omega
    have h5 : (x >>> 5) &&& 1 = 0 := by omega
    by_cases e0 : i = 0
    · subst e0; simp only [Nat.shiftRight_zero, h0]; decide
    by_cases e1 : i = 1
    · subst e1; rw [h1]; decide
    by_cases e2 : i = 2
    · subst e2; rw [h2]; decide
    by_cases e3 : i = 3
    · subst e3; rw [h3]; decide
    by_cases e4 : i = 4
    · subst e4; rw [h4]; decide
    have e5 : i = 5 := by omega
    subst e5; rw [h5]; decide
  · have h6 : 2 ^ 6 <= 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ 6 = 64 := rfl
    rw [Nat.testBit_lt_two_pow (by omega), Nat.zero_testBit]

theorem eq_of_bit_le_pop6_eq {u v : Nat} (hu : u < 64) (hv : v < 64)
    (hp : pop6 u = pop6 v)
    (hle : forall i, ((u >>> i) &&& 1) <= ((v >>> i) &&& 1)) : u = v := by
  dsimp only [pop6] at hp
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
  simp only [Nat.shiftRight_zero] at h0
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdu : u / 2 ^ i % 2 = (u >>> i) &&& 1 := by rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hdv : v / 2 ^ i % 2 = (v >>> i) &&& 1 := by rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    rw [hdu, hdv]
    have heq : ((u >>> i) &&& 1) = ((v >>> i) &&& 1) := by
      by_cases e0 : i = 0
      · subst e0; simp only [Nat.shiftRight_zero]; omega
      by_cases e1 : i = 1
      · subst e1; omega
      by_cases e2 : i = 2
      · subst e2; omega
      by_cases e3 : i = 3
      · subst e3; omega
      by_cases e4 : i = 4
      · subst e4; omega
      have e5 : i = 5 := by omega
      subst e5; omega
    rw [heq]
  · have h6 : 2 ^ 6 <= 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ 6 = 64 := rfl
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

-- Key 1-line lemma: two distinct subsets B, C of the 3-element complement of A
-- (with |A| = 3 and |B|, |C| in {2, 3}) ALWAYS form a 3D conflict!
theorem disj_two_of_size3_is_conflict3d (a b c : Nat)
    (_ha : a < 64) (hpa : pop6 a = 3)
    (hb : isValid23 b) (hc : isValid23 c)
    (hbc : b ≠ c)
    (hdisj_ab : (a &&& b) = 0)
    (hdisj_ac : (a &&& c) = 0) :
    IsConflict3D b c := by
  have hdisj_or : (a &&& (b ||| c)) = 0 := by
    rw [Nat.and_or_distrib_left, hdisj_ab, hdisj_ac]; simp
  have hsum := pop6_or_disj a (b ||| c) hdisj_or
  have hle := pop6_le6 (a ||| (b ||| c))
  have hpor_le3 : pop6 (b ||| c) <= 3 := by omega
  have hinc := pop6_or_add_and b c
  refine ⟨hbc, ?_, ?_⟩
  · intro hzero
    rw [hzero] at hinc
    have h0 : pop6 0 = 0 := rfl
    rcases hb.2 with h | h <;> rcases hc.2 with h' | h' <;> omega
  · have hmb := pop6_mono_or b c
    have hmc : pop6 c <= pop6 (b ||| c) := by rw [Nat.or_comm]; exact pop6_mono_or c b
    by_cases hpb : pop6 b = 3
    · omega
    · by_cases hpc : pop6 c = 3
      · omega
      · have hb2 : pop6 b = 2 := by rcases hb.2 with h | h <;> omega
        have hc2 : pop6 c = 2 := by rcases hc.2 with h | h <;> omega
        by_cases heq2 : pop6 (b ||| c) = 2
        · have h1 : b = b ||| c := eq_of_bit_le_pop6_eq hb.1 (or_lt64 hb.1 hc.1) (by omega)
            (fun i => by rw [bit_or]; rcases bit_lt2 b i with hx | hx <;> rcases bit_lt2 c i with hy | hy <;> simp [hx, hy])
          have h2 : c = b ||| c := eq_of_bit_le_pop6_eq hc.1 (or_lt64 hb.1 hc.1) (by omega)
            (fun i => by rw [bit_or]; rcases bit_lt2 b i with hx | hx <;> rcases bit_lt2 c i with hy | hy <;> simp [hx, hy])
          exact absurd (h1.trans h2.symm) hbc
        · omega

-- THEOREM 1: No 3D conflict => every size-3 set in F has AT MOST 1 disjoint partner!
theorem no_3d_conflict_deg3_le1 (F : List Nat) (hnd : F.Nodup)
    (hval : forall x, x ∈ F -> isValid23 x)
    (hnc : NoConflict3D F)
    (a : Nat) (ha : a ∈ F) (hpa : pop6 a = 3) :
    (F.filter (fun b => isDisj a b)).length <= 1 := by
  have hsub : forall (xs : List Nat), xs.Nodup ->
      (forall x, x ∈ xs -> isValid23 x) ->
      (forall b, b ∈ xs -> forall c, c ∈ xs -> ¬ IsConflict3D b c) ->
      (xs.filter (fun b => isDisj a b)).length <= 1 := by
    intro xs hnd' hv' hnc'
    induction xs with
    | nil => simp
    | cons x rest ih =>
      rw [List.nodup_cons] at hnd'
      simp only [List.filter_cons]
      by_cases hx : isDisj a x = true
      · rw [ite_eq_left hx]
        simp only [List.length_cons]
        have hnil : rest.filter (fun b => isDisj a b) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy hya
          have hxy : x ≠ y := fun e => hnd'.1 (e ▸ hy)
          have hdx : (a &&& x) = 0 := by simpa [isDisj] using hx
          have hdy : (a &&& y) = 0 := by simpa [isDisj] using hya
          exact hnc' x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy)
            (disj_two_of_size3_is_conflict3d a x y (hval a ha).1 hpa
              (hv' x (List.mem_cons_self ..)) (hv' y (List.mem_cons_of_mem x hy)) hxy hdx hdy)
        rw [hnil]; simp
      · rw [ite_eq_right hx]
        exact ih hnd'.2 (fun z hz => hv' z (List.mem_cons_of_mem x hz))
          (fun b hb c hc => hnc' b (List.mem_cons_of_mem x hb) c (List.mem_cons_of_mem x hc))
  exact hsub F hnd hval hnc

-- Exact M2 and M3 counts on a list of 6-bit masks:
def countDisjPartners (a : Nat) (xs : List Nat) : Nat :=
  (xs.filter (fun b => isDisj a b)).length

def countM2 : List Nat -> Nat
  | [] => 0
  | a :: rest => countDisjPartners a rest + countM2 rest

def countDisjTriplesWith (a b : Nat) (xs : List Nat) : Nat :=
  (xs.filter (fun c => isDisj (a ||| b) c)).length

def countDisjTriplesHead (a : Nat) : List Nat -> Nat
  | [] => 0
  | b :: rest =>
      (if isDisj a b then countDisjTriplesWith a b rest else 0) + countDisjTriplesHead a rest

def countM3 : List Nat -> Nat
  | [] => 0
  | a :: rest => countDisjTriplesHead a rest + countM3 rest

def excessS (F : List Nat) : Int :=
  if F.length = 0 then 0
  else (F.length : Int) - 1 - (countM2 F : Int) + (countM3 F : Int)

-- THEOREM 2: Every pairwise-disjoint collection of size-2 subsets of {0..5} has s = 0!
theorem matching_s_eq_zero (F : List Nat)
    (hsize : forall x, x ∈ F -> pop6 x = 2)
    (hpw : F.Pairwise (fun a b => isDisj a b = true)) :
    excessS F = 0 := by
  cases F with
  | nil => simp [excessS]
  | cons a r1 =>
    cases r1 with
    | nil => simp [excessS, countM2, countM3, countDisjPartners, countDisjTriplesHead]
    | cons b r2 =>
      rw [List.pairwise_cons] at hpw
      have hab : (a &&& b) = 0 := by simpa [isDisj] using hpw.1 b (List.mem_cons_self ..)
      cases r2 with
      | nil =>
        have hdisj : isDisj a b = true := hpw.1 b (List.mem_cons_self ..)
        simp [excessS, countM2, countM3, countDisjPartners, countDisjTriplesHead,
              countDisjTriplesWith, hdisj]
      | cons c r3 =>
        have hpw1 := hpw.2
        rw [List.pairwise_cons] at hpw1
        have hac : (a &&& c) = 0 := by
          simpa [isDisj] using hpw.1 c (List.mem_cons_of_mem b (List.mem_cons_self ..))
        have hbc : (b &&& c) = 0 := by simpa [isDisj] using hpw1.1 c (List.mem_cons_self ..)
        have h_ab_c : ((a ||| b) &&& c) = 0 := by
          rw [Nat.and_comm, Nat.and_or_distrib_left]
          rw [Nat.and_comm c a, hac, Nat.and_comm c b, hbc]; simp
        have h_pop_abc : pop6 (a ||| b ||| c) = 6 := by
          rw [pop6_or_disj (a ||| b) c h_ab_c, pop6_or_disj a b hab,
              hsize a (List.mem_cons_self ..),
              hsize b (List.mem_cons_of_mem a (List.mem_cons_self ..)),
              hsize c (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..)))]
        cases r3 with
        | nil =>
          have hdab : isDisj a b = true := hpw.1 b (List.mem_cons_self ..)
          have hdac : isDisj a c = true := hpw.1 c (List.mem_cons_of_mem b (List.mem_cons_self ..))
          have hdbc : isDisj b c = true := hpw1.1 c (List.mem_cons_self ..)
          have hdabc : isDisj (a ||| b) c = true := by simpa [isDisj] using h_ab_c
          simp [excessS, countM2, countM3, countDisjPartners, countDisjTriplesHead,
                countDisjTriplesWith, hdab, hdac, hdbc, hdabc]
        | cons d r4 =>
          have hpw2 := hpw1.2
          rw [List.pairwise_cons] at hpw2
          have had : (a &&& d) = 0 := by
            simpa [isDisj] using hpw.1 d (List.mem_cons_of_mem b (List.mem_cons_of_mem c (List.mem_cons_self ..)))
          have hbd : (b &&& d) = 0 := by
            simpa [isDisj] using hpw1.1 d (List.mem_cons_of_mem c (List.mem_cons_self ..))
          have hcd : (c &&& d) = 0 := by simpa [isDisj] using hpw2.1 d (List.mem_cons_self ..)
          have h_abc_d : (((a ||| b) ||| c) &&& d) = 0 := by
            rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left]
            rw [Nat.and_comm d a, had, Nat.and_comm d b, hbd, Nat.and_comm d c, hcd]; simp
          have h8 : pop6 (((a ||| b) ||| c) ||| d) = 8 := by
            rw [pop6_or_disj _ d h_abc_d, h_pop_abc,
                hsize d (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c (List.mem_cons_self ..))))]
          have hle := pop6_le6 (((a ||| b) ||| c) ||| d)
          omega

theorem size3_in_zero_triples (a : Nat) (hpa : pop6 a = 3)
    (b c : Nat) (hpb : 2 <= pop6 b) (hpc : 2 <= pop6 c)
    (hab : (a &&& b) = 0) (h_ab_c : ((a ||| b) &&& c) = 0) : False := by
  have h1 := pop6_or_disj a b hab
  have h2 := pop6_or_disj (a ||| b) c h_ab_c
  have hle := pop6_le6 ((a ||| b) ||| c)
  omega

theorem peel_size3_excess_ge (a : Nat) (rest : List Nat)
    (hpa : pop6 a = 3)
    (hrest_val : forall x, x ∈ rest -> isValid23 x)
    (hdeg : countDisjPartners a rest <= 1) :
    excessS rest <= excessS (a :: rest) := by
  have hm3_zero : countDisjTriplesHead a rest = 0 := by
    have hgo : forall (xs : List Nat), (forall x, x ∈ xs -> isValid23 x) ->
        countDisjTriplesHead a xs = 0 := by
      intro xs hv
      induction xs with
      | nil => simp [countDisjTriplesHead]
      | cons b bs ih =>
        have hih := ih (fun x hx => hv x (List.mem_cons_of_mem b hx))
        simp only [countDisjTriplesHead, hih, Nat.add_zero]
        by_cases hab : isDisj a b = true
        · rw [ite_eq_left hab]
          have hnil : bs.filter (fun c => isDisj (a ||| b) c) = [] := by
            rw [List.filter_eq_nil_iff]
            intro c hc hcd
            have hb2 : 2 <= pop6 b := by rcases (hv b (List.mem_cons_self ..)).2 with h | h <;> omega
            have hc2 : 2 <= pop6 c := by rcases (hv c (List.mem_cons_of_mem b hc)).2 with h | h <;> omega
            exact size3_in_zero_triples a hpa b c hb2 hc2
              (by simpa [isDisj] using hab) (by simpa [isDisj] using hcd)
          simp [countDisjTriplesWith, hnil]
        · rw [ite_eq_right hab]
    exact hgo rest hrest_val
  cases rest with
  | nil => simp [excessS, countM2, countM3, countDisjPartners, countDisjTriplesHead]
  | cons b bs =>
    simp only [excessS, List.length_cons, countM2, countM3, hm3_zero, Nat.zero_add]
    have hlen_ne1 : ¬ (bs.length + 1 = 0) := by omega
    have hlen_ne2 : ¬ (bs.length + 1 + 1 = 0) := by omega
    rw [ite_eq_right hlen_ne1, ite_eq_right hlen_ne2]
    omega

-- Permutation invariance of countM2, countM3, excessS:
theorem countDisjPartners_perm (u : Nat) {xs ys : List Nat} (hp : xs.Perm ys) :
    countDisjPartners u xs = countDisjPartners u ys :=
  (hp.filter _).length_eq

theorem countDisjTriplesHead_perm (u : Nat) {xs ys : List Nat} (hp : xs.Perm ys) :
    countDisjTriplesHead u xs = countDisjTriplesHead u ys := by
  induction hp with
  | nil => rfl
  | cons z h ih =>
    simp only [countDisjTriplesHead, ih, countDisjTriplesWith, (h.filter _).length_eq]
  | swap z1 z2 ws =>
    simp only [countDisjTriplesHead]
    have hadd_f : forall a b,
        countDisjTriplesWith u a (b :: ws) =
        (if isDisj (u ||| a) b then 1 else 0) + countDisjTriplesWith u a ws := by
      intro a b; simp only [countDisjTriplesWith, List.filter_cons]
      by_cases h : isDisj (u ||| a) b = true
      · rw [ite_eq_left h, ite_eq_left h]; simp [List.length_cons]; omega
      · rw [ite_eq_right h, ite_eq_right h]; omega
    rw [hadd_f z1 z2, hadd_f z2 z1]
    have htri : (isDisj u z1 && isDisj (u ||| z1) z2) = (isDisj u z2 && isDisj (u ||| z2) z1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [isDisj, Bool.and_eq_true, beq_iff_eq]
      constructor <;> intro ⟨h1, h2⟩
      · rw [Nat.and_comm, Nat.and_or_distrib_left] at h2
        have hz2u : (u &&& z2) = 0 := by rw [Nat.and_comm]; exact (Nat.or_eq_zero_iff.mp h2).1
        have hz2z1 : (z2 &&& z1) = 0 := (Nat.or_eq_zero_iff.mp h2).2
        refine ⟨hz2u, ?_⟩
        rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_comm z1 u, h1, Nat.and_comm z1 z2, hz2z1]; simp
      · rw [Nat.and_comm, Nat.and_or_distrib_left] at h2
        have hz1u : (u &&& z1) = 0 := by rw [Nat.and_comm]; exact (Nat.or_eq_zero_iff.mp h2).1
        have hz1z2 : (z1 &&& z2) = 0 := (Nat.or_eq_zero_iff.mp h2).2
        refine ⟨hz1u, ?_⟩
        rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_comm z2 u, h1, Nat.and_comm z2 z1, hz1z2]; simp
    by_cases h1 : isDisj u z1 = true <;> by_cases h2 : isDisj u z2 = true
    · simp only [h1, h2, ↓reduceIte]
      have he : isDisj (u ||| z1) z2 = isDisj (u ||| z2) z1 := by simpa [h1, h2] using htri
      rw [he]; omega
    · simp only [h1, h2, ↓reduceIte]
      have hf : isDisj (u ||| z1) z2 = false := by
        cases h : isDisj (u ||| z1) z2
        · rfl
        · have := htri; simp [h1, h2, h] at this
      rw [hf]; simp
    · simp only [h1, h2, ↓reduceIte]
      have hf : isDisj (u ||| z2) z1 = false := by
        cases h : isDisj (u ||| z2) z1
        · rfl
        · have := htri; simp [h1, h2, h] at this
      rw [hf]; simp
    · simp [h1, h2]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem countM2_perm {xs ys : List Nat} (hp : xs.Perm ys) : countM2 xs = countM2 ys := by
  induction hp with
  | nil => rfl
  | cons z h ih => simp only [countM2, ih, countDisjPartners_perm z h]
  | swap z1 z2 ws =>
    simp only [countM2, countDisjPartners, List.filter_cons]
    have hsym : isDisj z2 z1 = isDisj z1 z2 := by simp [isDisj, Nat.and_comm]
    by_cases h : isDisj z2 z1 = true
    · have hy : isDisj z1 z2 = true := by rw [← hsym]; exact h
      rw [ite_eq_left h, ite_eq_left hy]; simp [List.length_cons]; omega
    · have hy : isDisj z1 z2 ≠ true := by rw [← hsym]; exact h
      rw [ite_eq_right h, ite_eq_right hy]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem countM3_perm {xs ys : List Nat} (hp : xs.Perm ys) : countM3 xs = countM3 ys := by
  induction hp with
  | nil => rfl
  | cons z h ih => simp only [countM3, ih, countDisjTriplesHead_perm z h]
  | swap z1 z2 ws =>
    have hhead : forall u v,
        countDisjTriplesHead u (v :: ws) =
        (if isDisj u v then countDisjTriplesWith u v ws else 0) + countDisjTriplesHead u ws :=
      fun _ _ => rfl
    have hcomm : countDisjTriplesWith z2 z1 ws = countDisjTriplesWith z1 z2 ws := by
      simp [countDisjTriplesWith, Nat.or_comm]
    have hsym : isDisj z2 z1 = isDisj z1 z2 := by simp [isDisj, Nat.and_comm]
    simp only [countM3, hhead, hcomm, hsym]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem excessS_perm {xs ys : List Nat} (hp : xs.Perm ys) : excessS xs = excessS ys := by
  simp only [excessS, hp.length_eq, countM2_perm hp, countM3_perm hp]

-- THEOREM 3: Every valid Nodup family of size-2/3 subsets of {0..5} without a 3D conflict has s >= 0!
theorem no_3d_conflict_s_nonneg (F : List Nat) (hnd : F.Nodup)
    (hval : forall x, x ∈ F -> isValid23 x)
    (hnc : NoConflict3D F) :
    0 <= excessS F := by
  have hgo : forall n (G : List Nat), G.length = n -> G.Nodup ->
      (forall x, x ∈ G -> isValid23 x) -> NoConflict3D G -> 0 <= excessS G := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro G hlen hnd' hv' hnc'
      by_cases hex3 : exists a, a ∈ G ∧ pop6 a = 3
      · obtain ⟨a, haG, hpa⟩ := hex3
        obtain ⟨l, r, hsplit⟩ := List.append_of_mem haG
        have hpm_G : G.Perm (a :: (l ++ r)) := by rw [hsplit]; exact List.perm_middle
        rw [excessS_perm hpm_G]
        have hnd_ar : (a :: (l ++ r)).Nodup := hpm_G.nodup_iff.mp hnd'
        rw [List.nodup_cons] at hnd_ar
        have hv_lr : forall x, x ∈ l ++ r -> isValid23 x :=
          fun x hx => hv' x (hpm_G.mem_iff.mpr (List.mem_cons_of_mem a hx))
        have hnc_lr : NoConflict3D (l ++ r) :=
          fun x hx y hy => hnc' x (hpm_G.mem_iff.mpr (List.mem_cons_of_mem a hx))
                                y (hpm_G.mem_iff.mpr (List.mem_cons_of_mem a hy))
        have hdeg_G := no_3d_conflict_deg3_le1 G hnd' hv' hnc' a haG hpa
        have hdeg_lr : countDisjPartners a (l ++ r) <= 1 := by
          have hna : isDisj a a = false := by
            have hpop_aa : pop6 (a &&& a) = 3 := by rw [Nat.and_self]; exact hpa
            simp only [isDisj, beq_eq_false_iff_ne]
            intro h0; rw [h0] at hpop_aa; exact absurd hpop_aa (by decide)
          have hpe : (G.filter (fun b => isDisj a b)).length =
                     ((a :: (l ++ r)).filter (fun b => isDisj a b)).length :=
            (hpm_G.filter _).length_eq
          have heq : ((a :: (l ++ r)).filter (fun b => isDisj a b)).length =
                     countDisjPartners a (l ++ r) := by
            simp [countDisjPartners, hna]
          omega
        have hpeel := peel_size3_excess_ge a (l ++ r) hpa hv_lr hdeg_lr
        have hlt : (l ++ r).length < n := by
          have := hpm_G.length_eq; rw [List.length_cons] at this; omega
        have hlr_nn := ih (l ++ r).length hlt (l ++ r) rfl hnd_ar.2 hv_lr hnc_lr
        omega
      · have hsize2 : forall x, x ∈ G -> pop6 x = 2 := by
          intro x hx
          rcases (hv' x hx).2 with h | h
          · exact h
          · exact absurd ⟨x, hx, h⟩ hex3
        have hpw : G.Pairwise (fun x y => isDisj x y = true) := by
          refine List.Pairwise.imp_of_mem ?_ hnd'
          intro x y hx hy hne
          have hpx : pop6 x = 2 := hsize2 x hx
          have hpy : pop6 y = 2 := hsize2 y hy
          cases hd : isDisj x y with
          | true => rfl
          | false =>
            have hand_ne : (x &&& y) ≠ 0 := by simpa [isDisj] using hd
            have hlt_and : (x &&& y) < 64 := by
              have : (x &&& y) <= x := Nat.and_le_left
              have := (hv' x hx).1; omega
            have hpos_and : 1 <= pop6 (x &&& y) :=
              Classical.byContradiction fun h0 =>
                hand_ne (eq_zero_of_pop6_eq_zero hlt_and (by omega))
            have hle_and : pop6 (x &&& y) <= 1 :=
              Classical.byContradiction fun h2 => by
                have hle_x := pop6_and_le_left x y
                have hle_y : pop6 (x &&& y) <= pop6 y := by
                  rw [Nat.and_comm]; exact pop6_and_le_left y x
                have hax : (x &&& y) = x := eq_of_bit_le_pop6_eq hlt_and (hv' x hx).1 (by omega)
                  (fun i => by rw [bit_and]; rcases bit_lt2 x i with hx0 | hx0 <;> rcases bit_lt2 y i with hy0 | hy0 <;> simp [hx0, hy0])
                have hay : (x &&& y) = y := eq_of_bit_le_pop6_eq hlt_and (hv' y hy).1 (by omega)
                  (fun i => by rw [bit_and]; rcases bit_lt2 x i with hx0 | hx0 <;> rcases bit_lt2 y i with hy0 | hy0 <;> simp [hx0, hy0])
                exact hne (hax.symm.trans hay)
            have hinc := pop6_or_add_and x y
            have hpor3 : pop6 (x ||| y) = 3 := by omega
            exact False.elim (hnc' x hx y hy ⟨hne, hand_ne, hpor3⟩)
        have hzero := matching_s_eq_zero G hsize2 hpw
        omega
  exact hgo F.length F rfl hnd hval hnc

-- THEOREM 4 (Contrapositive: EVERY negative-excess point in k = 6 lies on a 3D conflict space!):
theorem s_neg_imp_3d_conflict (F : List Nat) (hnd : F.Nodup)
    (hval : forall x, x ∈ F -> isValid23 x)
    (hneg : excessS F < 0) :
    exists a, a ∈ F ∧ exists b, b ∈ F ∧ IsConflict3D a b :=
  Classical.byContradiction fun hall => by
    have hnc : NoConflict3D F := fun a ha b hb hc => hall ⟨a, ha, b, hb, hc⟩
    have hnn := no_3d_conflict_s_nonneg F hnd hval hnc
    omega

#print axioms no_3d_conflict_deg3_le1
#print axioms matching_s_eq_zero
#print axioms no_3d_conflict_s_nonneg
#print axioms s_neg_imp_3d_conflict

end Erdos7Pqrstu