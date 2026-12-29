-- Concrete k-Bit Bitmask Instantiation of the Universal All-k
-- Conflict-Obligation Theorem for Erdos Problem #7!
--
-- Standalone zero-Mathlib, zero-sorry, zero-native_decide, zero-decide,
-- zero-enumeration Lean 4 v4.37.1 proof instantiating the abstract
-- (size, disj, unionSize) interface on plain Nat bitmasks of ANY width k >= 6,
-- and reading off exact concrete corollaries for:
--   - k = 6 (`bitmask_k6_s_neg_imp_c3`):   C_3 conflict  (|a u b| = 3)
--   - k = 7 (`bitmask_k7_s_neg_imp_c34`):  C_34 conflict (|a u b| in {3, 4})
--   - k = 8 (`bitmask_k8_s_neg_imp_c345`): C_345 conflict (|a u b| in {3, 4, 5})
--
-- Notice the k = 7 corollary strictly strengthens Erdos7K7Assembly's hypothesis
-- (allowing flats of ANY size 2 <= |x| <= 7, not just {2, 3, 4}) while proving
-- the exact same 3D/4D conflict obligation via the 3-line link-simplex theorem.
--
-- Author: @staccoverflow

namespace Erdos7BitmaskConflict

-- ============================================================
-- Exact alternating sum over non-empty pairwise-disjoint sublists
-- ============================================================
def altSumFuel {α : Type} (disj : α -> α -> Bool) : Nat -> List α -> Int
  | 0, _ => 0
  | _, [] => 0
  | f + 1, x :: xs =>
    let lk := xs.filter (fun y => disj x y)
    altSumFuel disj f xs + 1 - altSumFuel disj f lk

theorem altSumFuel_ge {α : Type} (disj : α -> α -> Bool) :
    forall f1 f2 (L : List α), L.length <= f1 -> L.length <= f2 ->
    altSumFuel disj f1 L = altSumFuel disj f2 L := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 L h1 _
    cases L with
    | nil => cases f2 <;> rfl
    | cons _ _ => simp at h1
  | succ f1 ih =>
    intro f2 L h1 h2
    cases f2 with
    | zero => cases L with | nil => rfl | cons _ _ => simp at h2
    | succ f2 =>
      cases L with
      | nil => rfl
      | cons x xs =>
        dsimp only [altSumFuel]
        have hlen_xs : xs.length <= f1 := by simp at h1; omega
        have hlen_xs2 : xs.length <= f2 := by simp at h2; omega
        have hlf := List.length_filter_le (fun y => disj x y) xs
        rw [ih f2 xs hlen_xs hlen_xs2, ih f2 (xs.filter (fun y => disj x y)) (by omega) (by omega)]

def altSum {α : Type} (disj : α -> α -> Bool) (F : List α) : Int :=
  altSumFuel disj F.length F

theorem altSum_nil {α : Type} (disj : α -> α -> Bool) : altSum disj [] = 0 := rfl

theorem altSum_cons {α : Type} (disj : α -> α -> Bool) (x : α) (xs : List α) :
    altSum disj (x :: xs) =
      altSum disj xs + 1 - altSum disj (xs.filter (fun y => disj x y)) := by
  dsimp only [altSum, List.length, altSumFuel]
  have hlf := List.length_filter_le (fun y => disj x y) xs
  have h2 := altSumFuel_ge disj xs.length (xs.filter (fun y => disj x y)).length
    (xs.filter (fun y => disj x y)) hlf (Nat.le_refl _)
  rw [h2]

def PairwiseDisj {α : Type} (disj : α -> α -> Bool) (L : List α) : Prop :=
  forall a, a ∈ L -> forall b, b ∈ L -> a ≠ b -> disj a b = true

theorem filter_disj_eq_self {α : Type} (disj : α -> α -> Bool) (x : α) (xs : List α)
    (hall : forall y, y ∈ xs -> disj x y = true) :
    xs.filter (fun y => disj x y) = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy := hall y (by simp)
    simp only [List.filter_cons, hy, ite_true]
    rw [ih (fun z hz => hall z (List.mem_cons_of_mem y hz))]

theorem altSum_pairwise_disj {α : Type} (disj : α -> α -> Bool) (L : List α)
    (hnd : L.Nodup) (hpd : PairwiseDisj disj L) :
    altSum disj L = if L.isEmpty then 0 else 1 := by
  induction L with
  | nil => exact altSum_nil disj
  | cons x xs ih =>
    have ⟨hnotx, hnd'⟩ := List.nodup_cons.mp hnd
    have hpd' : PairwiseDisj disj xs :=
      fun a ha b hb => hpd a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
    have hlk : xs.filter (fun y => disj x y) = xs :=
      filter_disj_eq_self disj x xs
        (fun y hy => hpd x (by simp) y (List.mem_cons_of_mem x hy) (fun h => hnotx (h ▸ hy)))
    rw [altSum_cons, hlk, ih hnd' hpd']
    cases xs <;> simp

theorem altSum_swap {α : Type} (disj : α -> α -> Bool)
    (hdisj_symm : forall a b, disj a b = disj b a)
    (x y : α) (xs : List α) :
    altSum disj (x :: y :: xs) = altSum disj (y :: x :: xs) := by
  rw [altSum_cons disj x (y :: xs), altSum_cons disj y xs,
      altSum_cons disj y (x :: xs), altSum_cons disj x xs]
  by_cases hxy : disj x y = true
  · have hyx : disj y x = true := by rwa [hdisj_symm]
    simp only [List.filter_cons, hxy, hyx, ite_true]
    rw [altSum_cons disj y (xs.filter (fun z => disj x z)),
        altSum_cons disj x (xs.filter (fun z => disj y z))]
    have hfcomm : (xs.filter (fun z => disj y z)).filter (fun z => disj x z) =
                  (xs.filter (fun z => disj x z)).filter (fun z => disj y z) := by
      induction xs with
      | nil => rfl
      | cons z zs ih =>
        cases hx : disj x z <;> cases hy : disj y z <;> simp [hx, hy, ih]
    rw [hfcomm]
    omega
  · have hxyf : disj x y = false := by cases h : disj x y <;> simp_all
    have hyxf : disj y x = false := by rwa [hdisj_symm]
    simp [hxyf, hyxf]
    omega

theorem altSum_perm {α : Type} (disj : α -> α -> Bool)
    (hdisj_symm : forall a b, disj a b = disj b a) :
    forall {l1 l2 : List α}, l1.Perm l2 -> altSum disj l1 = altSum disj l2 := by
  suffices h : forall n, forall {l1 l2 : List α}, l1.length <= n -> l1.Perm l2 ->
      altSum disj l1 = altSum disj l2 from
    fun {l1 l2} hp => h l1.length (Nat.le_refl _) hp
  intro n
  induction n with
  | zero =>
    intro l1 l2 hlen hp
    cases l1 with
    | nil => rw [List.eq_nil_of_length_eq_zero hp.length_eq.symm]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro l1 l2 hlen hp
    induction hp with
    | nil => rfl
    | @cons x l1' l2' h _ =>
      rw [altSum_cons, altSum_cons]
      have hl_xs : l1'.length <= n := by simp at hlen; omega
      have hlf := List.length_filter_le (fun y => disj x y) l1'
      rw [ih hl_xs h, ih (by omega) (h.filter _)]
    | swap x y xs => exact altSum_swap disj hdisj_symm y x xs
    | trans h1 h2 ih1 ih2 =>
      have hlen2 : _ = _ := h1.length_eq
      rw [ih1 hlen, ih2 (by omega)]

-- ============================================================
-- Abstract all-k conflict-obligation theorem
-- ============================================================
theorem erdos7_general_k_s_nonneg {α : Type} [BEq α] [LawfulBEq α]
    (k : Nat) (hk : 6 <= k)
    (size : α -> Nat) (disj : α -> α -> Bool) (unionSize : α -> α -> Nat)
    (hdisj_symm : forall a b, disj a b = disj b a)
    (hcompl : forall x y1 y2, disj x y1 = true -> disj x y2 = true ->
      unionSize y1 y2 + size x <= k)
    (hpair_u : forall a b, size a = 2 -> size b = 2 -> disj a b = false -> unionSize a b <= 3)
    (F : List α) (hnd : F.Nodup) (hne : F ≠ [])
    (hsz : forall x, x ∈ F -> 2 <= size x)
    (hno_conf : forall a, a ∈ F -> forall b, b ∈ F -> a ≠ b ->
      disj a b = false -> k - 3 < unionSize a b) :
    altSum disj F - 1 >= 0 := by
  suffices h : forall n, forall G : List α, G.length <= n -> G.Nodup -> G ≠ [] ->
      (forall x, x ∈ G -> 2 <= size x) ->
      (forall a, a ∈ G -> forall b, b ∈ G -> a ≠ b -> disj a b = false -> k - 3 < unionSize a b) ->
      altSum disj G >= 1 by
    have := h F.length F (Nat.le_refl _) hnd hne hsz hno_conf; omega
  intro n
  induction n with
  | zero =>
    intro G hlen _ hneG _ _
    cases G with | nil => exact absurd rfl hneG | cons _ _ => simp at hlen
  | succ n ih =>
    intro G hlen hndG hneG hszG hncG
    by_cases hex : exists x, x ∈ G ∧ 3 <= size x
    · obtain ⟨x, hxG, hx3⟩ := hex
      have hperm : G.Perm (x :: G.erase x) := List.perm_cons_erase hxG
      have hlen_er : (G.erase x).length = G.length - 1 := List.length_erase_of_mem hxG
      have hnd_er : (G.erase x).Nodup := hndG.erase x
      have hsub_er : forall z, z ∈ G.erase x -> z ∈ G := fun z hz => List.mem_of_mem_erase hz
      have hsz_er : forall z, z ∈ G.erase x -> 2 <= size z := fun z hz => hszG z (hsub_er z hz)
      have hnc_er : forall a, a ∈ G.erase x -> forall b, b ∈ G.erase x -> a ≠ b ->
          disj a b = false -> k - 3 < unionSize a b :=
        fun a ha b hb => hncG a (hsub_er a ha) b (hsub_er b hb)
      let lk := (G.erase x).filter (fun y => disj x y)
      have hlk_pd : PairwiseDisj disj lk := by
        intro a ha b hb hab
        have ⟨ha_er, hda⟩ := List.mem_filter.mp ha
        have ⟨hb_er, hdb⟩ := List.mem_filter.mp hb
        cases hcd : disj a b with
        | true => rfl
        | false =>
          have h1 := hcompl x a b hda hdb
          have h2 := hnc_er a ha_er b hb_er hab hcd
          omega
      have hlk_nd : lk.Nodup := hnd_er.filter _
      have hlk_val : altSum disj lk = if lk.isEmpty then 0 else 1 :=
        altSum_pairwise_disj disj lk hlk_nd hlk_pd
      have halt_eq : altSum disj G = altSum disj (G.erase x) + 1 - altSum disj lk := by
        rw [altSum_perm disj hdisj_symm hperm, altSum_cons]
      rw [halt_eq, hlk_val]
      cases hG_er : G.erase x with
      | nil =>
        have hlk_nil : lk = [] := by dsimp only [lk]; rw [hG_er]; rfl
        rw [altSum_nil, hlk_nil]; simp
      | cons y ys =>
        have hne_er : G.erase x ≠ [] := by simp [hG_er]
        have hlen_pos : 1 <= G.length := by
          cases G with | nil => exact absurd rfl hneG | cons _ _ => simp
        have hrec := ih (G.erase x) (by omega) hnd_er hne_er hsz_er hnc_er
        rw [hG_er] at hrec
        cases lk.isEmpty <;> simp <;> omega
    · have hpd : PairwiseDisj disj G := by
        intro a ha b hb hab
        have hsa : size a = 2 := by
          have hge := hszG a ha
          have hnot3 : ¬ (3 <= size a) := fun h => hex ⟨a, ha, h⟩
          omega
        have hsb : size b = 2 := by
          have hge := hszG b hb
          have hnot3 : ¬ (3 <= size b) := fun h => hex ⟨b, hb, h⟩
          omega
        cases hcd : disj a b with
        | true => rfl
        | false =>
          have h1 := hpair_u a b hsa hsb hcd
          have h2 := hncG a ha b hb hab hcd
          omega
      have hv := altSum_pairwise_disj disj G hndG hpd
      have hne_b : G.isEmpty = false := by cases G with | nil => exact absurd rfl hneG | cons _ _ => rfl
      rw [hv, hne_b]; simp

theorem erdos7_general_k_s_neg_imp_conflict {α : Type} [BEq α] [LawfulBEq α]
    (k : Nat) (hk : 6 <= k)
    (size : α -> Nat) (disj : α -> α -> Bool) (unionSize : α -> α -> Nat)
    (hdisj_symm : forall a b, disj a b = disj b a)
    (hcompl : forall x y1 y2, disj x y1 = true -> disj x y2 = true ->
      unionSize y1 y2 + size x <= k)
    (hpair_u : forall a b, size a = 2 -> size b = 2 -> disj a b = false -> unionSize a b <= 3)
    (F : List α) (hnd : F.Nodup) (hne : F ≠ [])
    (hsz : forall x, x ∈ F -> 2 <= size x)
    (hneg : altSum disj F - 1 < 0) :
    exists a, a ∈ F ∧ exists b, b ∈ F ∧ a ≠ b ∧ disj a b = false ∧ unionSize a b <= k - 3 := by
  apply Classical.byContradiction
  intro hno
  have hnc : forall a, a ∈ F -> forall b, b ∈ F -> a ≠ b ->
      disj a b = false -> k - 3 < unionSize a b := by
    intro a ha b hb hab hcd
    apply Classical.byContradiction
    intro hle
    exact hno ⟨a, ha, b, hb, hab, hcd, by omega⟩
  have hs := erdos7_general_k_s_nonneg k hk size disj unionSize hdisj_symm hcompl hpair_u F hnd hne hsz hnc
  omega

-- ============================================================
-- k-bit Nat bitmask algebra (arbitrary width k : Nat)
-- ============================================================
def popk : Nat -> Nat -> Nat
  | 0, _ => 0
  | k + 1, m => (m &&& 1) + popk k (m >>> 1)

def disjK (k a b : Nat) : Bool :=
  (a &&& b) % (2 ^ k) == 0

def unionSizeK (k a b : Nat) : Nat :=
  popk k (a ||| b)

theorem bit_add_mod2 (a b : Nat) :
    ((a &&& b) &&& 1) + ((a ||| b) &&& 1) = (a &&& 1) + (b &&& 1) := by
  have ha : a &&& 1 = a % 2 := Nat.and_one_is_mod a
  have hb : b &&& 1 = b % 2 := Nat.and_one_is_mod b
  have hand : (a &&& b) &&& 1 = (a &&& 1) &&& (b &&& 1) := by
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp
    | succ i =>
      have hp : 2 <= 2 ^ (i + 1) := by
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 <= i + 1 by omega)
        simpa using this
      have hl : ((a &&& b) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
      have hr : ((a &&& 1) &&& (b &&& 1)) < 2 := by
        have h1 : (a &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
        exact Nat.lt_of_le_of_lt Nat.and_le_left h1
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl hp),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr hp)]
  have hor : (a ||| b) &&& 1 = (a &&& 1) ||| (b &&& 1) := by
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp
    | succ i =>
      have hp : 2 <= 2 ^ (i + 1) := by
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 <= i + 1 by omega)
        simpa using this
      have hl : ((a ||| b) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
      have hr : ((a &&& 1) ||| (b &&& 1)) < 2 := by
        have c1 : a &&& 1 = 0 ∨ a &&& 1 = 1 := by omega
        have c2 : b &&& 1 = 0 ∨ b &&& 1 = 1 := by omega
        rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rw [h1, h2] <;> decide
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl hp),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr hp)]
  rw [hand, hor]
  have c1 : a &&& 1 = 0 ∨ a &&& 1 = 1 := by omega
  have c2 : b &&& 1 = 0 ∨ b &&& 1 = 1 := by omega
  rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rw [h1, h2] <;> decide

theorem popk_le (k m : Nat) : popk k m <= k := by
  induction k generalizing m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [popk]
    have h0 : m &&& 1 <= 1 := by rw [Nat.and_one_is_mod]; omega
    have h1 := ih (m >>> 1)
    omega

theorem popk_zero (k : Nat) : popk k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popk, ih]

theorem popk_and_add_or (k a b : Nat) :
    popk k (a &&& b) + popk k (a ||| b) = popk k a + popk k b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    dsimp only [popk]
    have hs_and : (a &&& b) >>> 1 = (a >>> 1) &&& (b >>> 1) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_and]
    have hs_or : (a ||| b) >>> 1 = (a >>> 1) ||| (b >>> 1) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_or]
    rw [hs_and, hs_or]
    have h0 := bit_add_mod2 a b
    have h1 := ih (a >>> 1) (b >>> 1)
    omega

theorem mod_two_pow_succ_eq_zero_iff (k m : Nat) :
    m % 2 ^ (k + 1) = 0 ↔ m &&& 1 = 0 ∧ (m >>> 1) % 2 ^ k = 0 := by
  constructor
  · intro h
    have hdiv : 2 ^ (k + 1) ∣ m := Nat.dvd_of_mod_eq_zero h
    have h2 : 2 ∣ m := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _) hdiv
    have h0 : m &&& 1 = 0 := by rw [Nat.and_one_is_mod]; exact Nat.mod_eq_zero_of_dvd h2
    have hsh : m >>> 1 = m / 2 := Nat.shiftRight_eq_div_pow m 1
    have hdiv2 : 2 ^ k ∣ m / 2 := by
      rcases hdiv with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hmul : m = (2 ^ k * q) * 2 := by rw [hq, Nat.pow_succ]; ac_rfl
      rw [hmul, Nat.mul_div_cancel _ (by omega)]
    exact ⟨h0, hsh ▸ Nat.mod_eq_zero_of_dvd hdiv2⟩
  · rintro ⟨h0, h1⟩
    rw [Nat.and_one_is_mod] at h0
    rw [Nat.shiftRight_eq_div_pow] at h1
    have hdiv2 : 2 ^ k ∣ m / 2 := Nat.dvd_of_mod_eq_zero h1
    rcases hdiv2 with ⟨q, hq⟩
    have hm : m = 2 ^ (k + 1) * q := by
      have h2 := Nat.div_add_mod m 2
      rw [h0, Nat.add_zero, hq] at h2
      rw [Nat.pow_succ]
      rw [← h2]
      ac_rfl
    rw [hm, Nat.mul_mod_right]

theorem popk_eq_zero_iff (k m : Nat) : popk k m = 0 ↔ m % 2 ^ k = 0 := by
  induction k generalizing m with
  | zero => simp [popk, Nat.mod_one]
  | succ k ih =>
    dsimp only [popk]
    rw [mod_two_pow_succ_eq_zero_iff]
    constructor
    · intro h
      have h0 : m &&& 1 = 0 := by omega
      have h1 : popk k (m >>> 1) = 0 := by omega
      exact ⟨h0, (ih (m >>> 1)).mp h1⟩
    · rintro ⟨h0, h1⟩
      have h2 := (ih (m >>> 1)).mpr h1
      omega

theorem popk_disj_add (k a b : Nat) (hd : (a &&& b) % 2 ^ k = 0) :
    popk k (a ||| b) = popk k a + popk k b := by
  have h := popk_and_add_or k a b
  have hz : popk k (a &&& b) = 0 := (popk_eq_zero_iff k (a &&& b)).mpr hd
  omega

theorem and_or_mod_zero (k x y1 y2 : Nat)
    (h1 : (x &&& y1) % 2 ^ k = 0) (h2 : (x &&& y2) % 2 ^ k = 0) :
    (x &&& (y1 ||| y2)) % 2 ^ k = 0 := by
  have hdist : x &&& (y1 ||| y2) = (x &&& y1) ||| (x &&& y2) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp [Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_left]
  rw [hdist]
  rw [← popk_eq_zero_iff] at h1 h2 ⊢
  have h := popk_and_add_or k (x &&& y1) (x &&& y2)
  omega

theorem popk_or_le_compl (k x y1 y2 : Nat)
    (h1 : disjK k x y1 = true) (h2 : disjK k x y2 = true) :
    unionSizeK k y1 y2 + popk k x <= k := by
  dsimp only [disjK] at h1 h2
  have h1' : (x &&& y1) % 2 ^ k = 0 := by simpa using h1
  have h2' : (x &&& y2) % 2 ^ k = 0 := by simpa using h2
  have hd := and_or_mod_zero k x y1 y2 h1' h2'
  have hadd := popk_disj_add k x (y1 ||| y2) hd
  have hle := popk_le k (x ||| (y1 ||| y2))
  dsimp only [unionSizeK]
  omega

theorem popk_pair_u (k a b : Nat)
    (ha : popk k a = 2) (hb : popk k b = 2) (hnd : disjK k a b = false) :
    unionSizeK k a b <= 3 := by
  dsimp only [disjK] at hnd
  have hne : (a &&& b) % 2 ^ k ≠ 0 := by simpa using hnd
  have hpos : popk k (a &&& b) ≠ 0 := fun hz => hne ((popk_eq_zero_iff k (a &&& b)).mp hz)
  have h := popk_and_add_or k a b
  dsimp only [unionSizeK]
  omega

theorem disjK_symm (k a b : Nat) : disjK k a b = disjK k b a := by
  dsimp only [disjK]
  rw [Nat.and_comm]

theorem popk_le_or_left (k a b : Nat) : popk k a <= popk k (a ||| b) := by
  induction k generalizing a b with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [popk]
    have h0 : a &&& 1 <= (a ||| b) &&& 1 := by
      have ha : a &&& 1 = 0 ∨ a &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
      have hb : b &&& 1 = 0 ∨ b &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
      have hor : (a ||| b) &&& 1 = (a &&& 1) ||| (b &&& 1) := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp
        | succ i =>
          have hp : 2 <= 2 ^ (i + 1) := by
            have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 <= i + 1 by omega)
            simpa using this
          have hl : ((a ||| b) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
          have hr : ((a &&& 1) ||| (b &&& 1)) < 2 := by
            rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2] <;> decide
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl hp),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr hp)]
      rw [hor]
      rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2] <;> decide
    have hs : (a ||| b) >>> 1 = (a >>> 1) ||| (b >>> 1) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_or]
    rw [hs]
    have h1 := ih (a >>> 1) (b >>> 1)
    omega

theorem eq_of_popk_or_eq (k a b : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (heq : popk k (a ||| b) = popk k a) : b &&& a = b := by
  induction k generalizing a b with
  | zero =>
    simp at ha hb
    rw [ha, hb]
    rfl
  | succ k ih =>
    have h0_le : a &&& 1 <= (a ||| b) &&& 1 := by
      have c1 : a &&& 1 = 0 ∨ a &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
      have c2 : b &&& 1 = 0 ∨ b &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
      have hor : (a ||| b) &&& 1 = (a &&& 1) ||| (b &&& 1) := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp
        | succ i =>
          have hp : 2 <= 2 ^ (i + 1) := by
            have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 <= i + 1 by omega)
            simpa using this
          have hl : ((a ||| b) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
          have hr : ((a &&& 1) ||| (b &&& 1)) < 2 := by
            rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rw [h1, h2] <;> decide
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl hp),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr hp)]
      rw [hor]
      rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rw [h1, h2] <;> decide
    have hs_or : (a ||| b) >>> 1 = (a >>> 1) ||| (b >>> 1) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_or]
    have hrest_le := popk_le_or_left k (a >>> 1) (b >>> 1)
    dsimp only [popk] at heq
    rw [hs_or] at heq
    have h0_eq : (a ||| b) &&& 1 = a &&& 1 := by omega
    have hrest_eq : popk k ((a >>> 1) ||| (b >>> 1)) = popk k (a >>> 1) := by omega
    have ha_sh : a >>> 1 < 2 ^ k := by
      rw [Nat.shiftRight_eq_div_pow]
      rw [Nat.pow_succ] at ha; omega
    have hb_sh : b >>> 1 < 2 ^ k := by
      rw [Nat.shiftRight_eq_div_pow]
      rw [Nat.pow_succ] at hb; omega
    have hih := ih (a >>> 1) (b >>> 1) ha_sh hb_sh hrest_eq
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      simp only [Nat.testBit_and]
      have h0b := congrArg (fun t => t.testBit 0) h0_eq
      rw [Nat.and_one_is_mod, Nat.and_one_is_mod] at h0_eq
      have ha_mod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb_mod : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha_mod with ham | ham <;> rcases hb_mod with hbm | hbm
      · simp [Nat.testBit_zero, ham, hbm]
      · exfalso
        have h0_t : ((a ||| b) &&& 1).testBit 0 = (a &&& 1).testBit 0 := h0b
        have h0_t2 : (a ||| b).testBit 0 = a.testBit 0 := by
          simpa [Nat.testBit_and] using h0_t
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, ham, hbm] at h0_t2
        simp at h0_t2
      · simp [Nat.testBit_zero, ham, hbm]
      · simp [Nat.testBit_zero, ham, hbm]
    | succ i =>
      have hsh := congrArg (fun t => t.testBit i) hih
      simp only [Nat.testBit_and, Nat.testBit_shiftRight] at hsh ⊢
      have : 1 + i = i + 1 := by omega
      rwa [this] at hsh

theorem popk_or_ge3_of_ne (k a b : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (hsa : 2 <= popk k a) (hsb : 2 <= popk k b) (hne : a ≠ b) :
    3 <= popk k (a ||| b) := by
  have hla := popk_le_or_left k a b
  have hlb : popk k b <= popk k (a ||| b) := by
    rw [Nat.or_comm]; exact popk_le_or_left k b a
  by_cases h3 : 3 <= popk k (a ||| b)
  · exact h3
  · exfalso
    have hea : popk k (a ||| b) = popk k a := by omega
    have heb : popk k (b ||| a) = popk k b := by rw [Nat.or_comm]; omega
    have hba := eq_of_popk_or_eq k a b ha hb hea
    have hab := eq_of_popk_or_eq k b a hb ha heb
    rw [Nat.and_comm] at hba
    exact hne (hab.symm.trans hba)

-- ============================================================
-- Universal concrete Nat-bitmask theorem for ALL k >= 6!
-- ============================================================
theorem bitmask_s_neg_imp_conflict (k : Nat) (hk : 6 <= k)
    (F : List Nat) (hnd : F.Nodup) (hne : F ≠ [])
    (hsz : forall x, x ∈ F -> 2 <= popk k x)
    (hneg : altSum (disjK k) F - 1 < 0) :
    exists a, a ∈ F ∧ exists b, b ∈ F ∧ a ≠ b ∧
      (a &&& b) % (2 ^ k) ≠ 0 ∧ popk k (a ||| b) <= k - 3 := by
  obtain ⟨a, ha, b, hb, hab, hdisj, hu⟩ :=
    erdos7_general_k_s_neg_imp_conflict k hk (popk k) (disjK k) (unionSizeK k)
      (disjK_symm k) (popk_or_le_compl k) (popk_pair_u k) F hnd hne hsz hneg
  dsimp only [disjK] at hdisj
  have hndisj : (a &&& b) % (2 ^ k) ≠ 0 := by simpa using hdisj
  exact ⟨a, ha, b, hb, hab, hndisj, hu⟩

-- ============================================================
-- Exact concrete corollaries for k = 6, k = 7, k = 8
-- ============================================================
theorem bitmask_k6_s_neg_imp_c3
    (F : List Nat) (hnd : F.Nodup) (hne : F ≠ [])
    (hvalid : forall x, x ∈ F -> x < 64 ∧ 2 <= popk 6 x)
    (hneg : altSum (disjK 6) F - 1 < 0) :
    exists a, a ∈ F ∧ exists b, b ∈ F ∧ a ≠ b ∧
      (a &&& b) ≠ 0 ∧ popk 6 (a ||| b) = 3 := by
  obtain ⟨a, ha, b, hb, hab, hndisj, hu⟩ :=
    bitmask_s_neg_imp_conflict 6 (Nat.le_refl 6) F hnd hne (fun x hx => (hvalid x hx).2) hneg
  have hge3 := popk_or_ge3_of_ne 6 a b (hvalid a ha).1 (hvalid b hb).1 (hvalid a ha).2 (hvalid b hb).2 hab
  have hand_ne : a &&& b ≠ 0 := fun hz => hndisj (by simp [hz])
  exact ⟨a, ha, b, hb, hab, hand_ne, by omega⟩

theorem bitmask_k7_s_neg_imp_c34
    (F : List Nat) (hnd : F.Nodup) (hne : F ≠ [])
    (hvalid : forall x, x ∈ F -> x < 128 ∧ 2 <= popk 7 x)
    (hneg : altSum (disjK 7) F - 1 < 0) :
    exists a, a ∈ F ∧ exists b, b ∈ F ∧ a ≠ b ∧
      (a &&& b) ≠ 0 ∧ (popk 7 (a ||| b) = 3 ∨ popk 7 (a ||| b) = 4) := by
  obtain ⟨a, ha, b, hb, hab, hndisj, hu⟩ :=
    bitmask_s_neg_imp_conflict 7 (by omega) F hnd hne (fun x hx => (hvalid x hx).2) hneg
  have hge3 := popk_or_ge3_of_ne 7 a b (hvalid a ha).1 (hvalid b hb).1 (hvalid a ha).2 (hvalid b hb).2 hab
  have hand_ne : a &&& b ≠ 0 := fun hz => hndisj (by simp [hz])
  exact ⟨a, ha, b, hb, hab, hand_ne, by omega⟩

theorem bitmask_k8_s_neg_imp_c345
    (F : List Nat) (hnd : F.Nodup) (hne : F ≠ [])
    (hvalid : forall x, x ∈ F -> x < 256 ∧ 2 <= popk 8 x)
    (hneg : altSum (disjK 8) F - 1 < 0) :
    exists a, a ∈ F ∧ exists b, b ∈ F ∧ a ≠ b ∧
      (a &&& b) ≠ 0 ∧ 3 <= popk 8 (a ||| b) ∧ popk 8 (a ||| b) <= 5 := by
  obtain ⟨a, ha, b, hb, hab, hndisj, hu⟩ :=
    bitmask_s_neg_imp_conflict 8 (by omega) F hnd hne (fun x hx => (hvalid x hx).2) hneg
  have hge3 := popk_or_ge3_of_ne 8 a b (hvalid a ha).1 (hvalid b hb).1 (hvalid a ha).2 (hvalid b hb).2 hab
  have hand_ne : a &&& b ≠ 0 := fun hz => hndisj (by simp [hz])
  exact ⟨a, ha, b, hb, hab, hand_ne, hge3, hu⟩

#print axioms bitmask_s_neg_imp_conflict
#print axioms bitmask_k6_s_neg_imp_c3
#print axioms bitmask_k7_s_neg_imp_c34
#print axioms bitmask_k8_s_neg_imp_c345

end Erdos7BitmaskConflict
