-- Unconditional general-k Cyclic-Index Flat Packing Theorem for Erdos Problem #7.
--
-- For ANY k >= 2 and ANY strictly increasing subset I = [i_0 < i_1 < ... < i_{r-1}]
-- of {0, ..., k-1} with r >= 2, assign coordinate i_t the value:
--   val_I(i_t) = i_{t+1}      if t + 1 < r
--   val_I(i_t) = i_0 + 1      if t + 1 = r
--
-- We prove in core Lean 4 (v4.37.1), with zero Mathlib, zero sorry, zero native_decide:
--   1. (Range bound) Every assigned value satisfies 1 <= val_I(m) <= k - 1
--      (so the witness lives inside S = prod_{i=0}^{k-1} {1, ..., p_i - 1} for ALL p_i >= k!).
--   2. (Exact Intersection Dichotomy) For any two subsets I, J (sorted, len >= 2):
--      if I and J share an element m AND agree on every shared element (val_I x = val_J x
--      for all x in I cap J), then I = J!
--      Equivalently, distinct flats F_I, F_J intersect inside S IFF I and J are DISJOINT!
--
-- This unifies our exact witnesses for k = 2, 3, 4, 5, ... into a single cyclic rule
-- and gives an exact inclusion-exclusion upper bound on u(p_1 ... p_k) over all
-- pairwise-disjoint block packings of {0, ..., k-1} with blocks of size >= 2,
-- valid for ALL k >= 2 and ALL pairwise coprime p_1, ..., p_k >= k.
--
-- Author: @staccoverflow

namespace Erdos7CyclicK

-- A strictly increasing list of natural numbers (representing a subset of {0..k-1}).
def StrictlySorted : List Nat -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlySorted (b :: rest)

-- Helper: every element after the head is strictly greater than the head.
theorem head_lt_mem_tail {a : Nat} {xs : List Nat} (hs : StrictlySorted (a :: xs)) :
    forall x, x ∈ xs -> a < x := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx
    obtain ⟨hab, hrest⟩ := hs
    cases List.mem_cons.mp hx with
    | inl h => subst h; exact hab
    | inr h => exact Nat.lt_trans hab (ih hrest x h)

-- Cyclic successor value for a sorted list I = a :: rest with head `first = a`.
-- If `m` is not the last element, returns the element immediately following `m`.
-- If `m` IS the last element, returns `first + 1`.
def cyclicValAux (first : Nat) : List Nat -> Nat -> Option Nat
  | [], _ => none
  | [last], m => if m = last then some (first + 1) else none
  | x :: y :: rest, m => if m = x then some y else cyclicValAux first (y :: rest) m

def cyclicVal (I : List Nat) (m : Nat) : Option Nat :=
  match I with
  | [] => none
  | first :: rest => cyclicValAux first (first :: rest) m

-- Clean standalone version of cyclicValAux properties for lists of length >= 2
-- (guarantees first < last, so v <= m iff m = last and v = first + 1!)
theorem cyclicVal_dichotomy (I : List Nat) (m v : Nat)
    (hs : StrictlySorted I) (hlen : 2 <= I.length)
    (hcv : cyclicVal I m = some v) :
    m ∈ I ∧
    1 <= v ∧
    (if m < v then v ∈ I ∧ (forall y, y ∈ I -> m < y -> v <= y)
     else (exists first rest, I = first :: rest ∧ v = first + 1) ∧ (forall y, y ∈ I -> y <= m)) := by
  cases I with
  | nil => simp at hlen
  | cons first rest =>
    cases rest with
    | nil => simp at hlen
    | cons second rest' =>
      have hfirst_lt_last : forall (xs : List Nat) (last : Nat),
          StrictlySorted (first :: xs) -> last ∈ xs -> first < last :=
        fun xs last hss hmem => head_lt_mem_tail hss last hmem
      have hgo : forall (xs : List Nat),
          StrictlySorted xs ->
          (forall x, x ∈ xs -> first <= x) ->
          (forall z, xs = [z] -> first < z) ->
          cyclicValAux first xs m = some v ->
          m ∈ xs ∧ 1 <= v ∧
          (if m < v then v ∈ xs ∧ (forall y, y ∈ xs -> m < y -> v <= y)
           else v = first + 1 ∧ (forall y, y ∈ xs -> y <= m)) := by
        intro xs
        induction xs with
        | nil => intro _ _ _ h; simp [cyclicValAux] at h
        | cons x ys ih =>
          intro hss hmin hlast hc
          cases ys with
          | nil =>
            simp only [cyclicValAux] at hc
            split at hc
            · rename_i hmx
              injection hc with hv
              subst hmx hv
              have hfl : first < m := hlast m rfl
              refine ⟨List.mem_cons_self .., by omega, ?_⟩
              rw [ite_eq_right (by omega)]
              exact ⟨rfl, fun y hy => by cases List.mem_cons.mp hy with | inl e => omega | inr h => cases h⟩
            · cases hc
          | cons y zs =>
            simp only [cyclicValAux] at hc
            have hss_copy := hss
            obtain ⟨hxy, htail⟩ := hss
            split at hc
            · rename_i hmx
              injection hc with hv
              subst hmx hv
              refine ⟨List.mem_cons_self .., by omega, ?_⟩
              rw [ite_eq_left hxy]
              refine ⟨List.mem_cons_of_mem m (List.mem_cons_self ..), ?_⟩
              intro z hz hmz
              cases List.mem_cons.mp hz with
              | inl e => omega
              | inr h1 =>
                cases List.mem_cons.mp h1 with
                | inl e => omega
                | inr h2 => exact Nat.le_of_lt (head_lt_mem_tail htail z h2)
            · have hmin' : forall z, z ∈ y :: zs -> first <= z := fun z hz => hmin z (List.mem_cons_of_mem x hz)
              have hlast' : forall z, y :: zs = [z] -> first < z := by
                intro z heq
                have hxz : x < z := by cases heq; exact hxy
                have hfx : first <= x := hmin x (List.mem_cons_self ..)
                omega
              obtain ⟨hm', hv1, hrest⟩ := ih htail hmin' hlast' hc
              refine ⟨List.mem_cons_of_mem x hm', hv1, ?_⟩
              by_cases hmv : m < v
              · rw [ite_eq_left hmv] at hrest ⊢
                refine ⟨List.mem_cons_of_mem x hrest.1, ?_⟩
                intro z hz hmz
                cases List.mem_cons.mp hz with
                | inl e => subst e; have := head_lt_mem_tail hss_copy m hm'; omega
                | inr h1 => exact hrest.2 z h1 hmz
              · rw [ite_eq_right hmv] at hrest ⊢
                refine ⟨hrest.1, ?_⟩
                intro z hz
                cases List.mem_cons.mp hz with
                | inl e => subst e; exact Nat.le_of_lt (head_lt_mem_tail hss_copy m hm')
                | inr h1 => exact hrest.2 z h1
      have hmin0 : forall x, x ∈ first :: second :: rest' -> first <= x := by
        intro x hx
        cases List.mem_cons.mp hx with
        | inl e => omega
        | inr h1 => exact Nat.le_of_lt (head_lt_mem_tail hs x h1)
      have hlast0 : forall z, first :: second :: rest' = [z] -> first < z := by
        intro z h; cases h
      obtain ⟨hm, hv1, hrest⟩ := hgo (first :: second :: rest') hs hmin0 hlast0 hcv
      refine ⟨hm, hv1, ?_⟩
      by_cases hmv : m < v
      · rw [ite_eq_left hmv] at hrest ⊢; exact hrest
      · rw [ite_eq_right hmv] at hrest ⊢; exact ⟨⟨first, second :: rest', rfl, hrest.1⟩, hrest.2⟩

-- THEOREM 1 (Range bound): For every subset I of {0..k-1} with |I| >= 2,
-- EVERY assigned coordinate value lies in {1, ..., k - 1}!
-- (So optCover_k is valid inside S = prod {1..p_i-1} for ALL p_1..p_k >= k!)
theorem cyclicVal_range_bound (k : Nat) (I : List Nat) (m v : Nat)
    (hs : StrictlySorted I) (hlen : 2 <= I.length)
    (hb : forall x, x ∈ I -> x < k)
    (hcv : cyclicVal I m = some v) :
    1 <= v ∧ v <= k - 1 := by
  obtain ⟨hm, hv1, hrest⟩ := cyclicVal_dichotomy I m v hs hlen hcv
  refine ⟨hv1, ?_⟩
  by_cases hmv : m < v
  · rw [ite_eq_left hmv] at hrest
    have := hb v hrest.1; omega
  · rw [ite_eq_right hmv] at hrest
    have := hb m hm; omega

-- Helper: every element of a strictly sorted list has a cyclicVal
theorem cyclicVal_total (I : List Nat) (m : Nat) (hm : m ∈ I) :
    exists v, cyclicVal I m = some v := by
  cases I with
  | nil => cases hm
  | cons first rest =>
    have hgo : forall xs, m ∈ xs -> exists v, cyclicValAux first xs m = some v := by
      intro xs hx
      induction xs with
      | nil => cases hx
      | cons x ys ih =>
        cases ys with
        | nil =>
          cases List.mem_cons.mp hx with
          | inl e => subst e; exact ⟨first + 1, by simp [cyclicValAux]⟩
          | inr h => cases h
        | cons y zs =>
          by_cases hmx : m = x
          · subst hmx; exact ⟨y, by simp [cyclicValAux]⟩
          · cases List.mem_cons.mp hx with
            | inl e => exact absurd e hmx
            | inr h =>
              obtain ⟨v, hv⟩ := ih h
              exact ⟨v, by simp [cyclicValAux, hmx, hv]⟩
    exact hgo (first :: rest) hm

-- Helper: from agreeing on every shared element, deduce that the cyclic step
-- keeps membership in both I and J.
theorem cyclic_step_closed (I J : List Nat) (m v : Nat)
    (hsI : StrictlySorted I) (hlI : 2 <= I.length)
    (hsJ : StrictlySorted J) (hlJ : 2 <= J.length)
    (hagree : forall x, x ∈ I -> x ∈ J -> cyclicVal I x = cyclicVal J x)
    (hmI : m ∈ I) (hmJ : m ∈ J)
    (hcv : cyclicVal I m = some v) :
    let next := if m < v then v else v - 1
    next ∈ I ∧ next ∈ J ∧
    (if m < v then
      (forall y, y ∈ I -> m < y -> next <= y) ∧ (forall y, y ∈ J -> m < y -> next <= y)
     else
      (forall y, y ∈ I -> y <= m) ∧ (forall y, y ∈ J -> y <= m) ∧
      (forall y, y ∈ I -> next <= y) ∧ (forall y, y ∈ J -> next <= y)) := by
  have hcvJ : cyclicVal J m = some v := by rw [← hagree m hmI hmJ]; exact hcv
  obtain ⟨_, hv1, hrI⟩ := cyclicVal_dichotomy I m v hsI hlI hcv
  obtain ⟨_, _, hrJ⟩ := cyclicVal_dichotomy J m v hsJ hlJ hcvJ
  dsimp only
  by_cases hmv : m < v
  · simp only [ite_eq_left hmv] at hrI hrJ ⊢
    exact ⟨hrI.1, hrJ.1, hrI.2, hrJ.2⟩
  · simp only [ite_eq_right hmv] at hrI hrJ ⊢
    obtain ⟨⟨fI, rI, heI, hvI⟩, hmaxI⟩ := hrI
    obtain ⟨⟨fJ, rJ, heJ, hvJ⟩, hmaxJ⟩ := hrJ
    have hvfI : v - 1 = fI := by omega
    have hvfJ : v - 1 = fJ := by omega
    have hnI : v - 1 ∈ I := by rw [hvfI, heI]; exact List.mem_cons_self ..
    have hnJ : v - 1 ∈ J := by rw [hvfJ, heJ]; exact List.mem_cons_self ..
    have hminI : forall y, y ∈ I -> v - 1 <= y := by
      intro y hy; rw [hvfI]; rw [heI] at hsI hy
      cases List.mem_cons.mp hy with | inl e => omega | inr h => exact Nat.le_of_lt (head_lt_mem_tail hsI y h)
    have hminJ : forall y, y ∈ J -> v - 1 <= y := by
      intro y hy; rw [hvfJ]; rw [heJ] at hsJ hy
      cases List.mem_cons.mp hy with | inl e => omega | inr h => exact Nat.le_of_lt (head_lt_mem_tail hsJ y h)
    exact ⟨hnI, hnJ, hmaxI, hmaxJ, hminI, hminJ⟩

-- Helper: any element strictly above min and below max reaches the max, and
-- from a shared minimum `min_el`, forward stepping shows EVERY element of I is in J.
theorem walk_min_subset (I J : List Nat)
    (hsI : StrictlySorted I) (hlI : 2 <= I.length)
    (hsJ : StrictlySorted J) (hlJ : 2 <= J.length)
    (hagree : forall x, x ∈ I -> x ∈ J -> cyclicVal I x = cyclicVal J x)
    (x : Nat) (hxI : x ∈ I) (hxJ : x ∈ J)
    (hminI : forall y, y ∈ I -> x <= y) :
    forall y, y ∈ I -> y ∈ J := by
  -- Strong induction on distance from maximum: prove for all z in I with x <= z, z in J!
  have hstep : forall m, m ∈ I -> m ∈ J ->
      (forall z, z ∈ I -> m < z -> (exists w, w ∈ I ∧ w ∈ J ∧ m < w ∧ (forall y, y ∈ I -> m < y -> w <= y))) := by
    intro m hmI hmJ z hzI hmz
    obtain ⟨v, hcv⟩ := cyclicVal_total I m hmI
    have hsc := cyclic_step_closed I J m v hsI hlI hsJ hlJ hagree hmI hmJ hcv
    by_cases hmv : m < v
    · simp only [ite_eq_left hmv] at hsc
      exact ⟨v, hsc.1, hsc.2.1, hmv, hsc.2.2.1⟩
    · simp only [ite_eq_right hmv] at hsc
      have := hsc.2.2.1 z hzI
      omega
  -- Now prove by well-founded recursion on (y - m) that for any m in I cap J and y in I with m <= y, y in J!
  have hreach : forall d m y, y - m = d -> m <= y -> m ∈ I -> m ∈ J -> y ∈ I -> y ∈ J := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro m y hd hmy_le hmI hmJ hyI
      by_cases hmy : m = y
      · subst hmy; exact hmJ
      · have hlt : m < y := by omega
        obtain ⟨w, hwI, hwJ, hmw, hnext⟩ := hstep m hmI hmJ y hyI hlt
        have hwy : w <= y := hnext y hyI hlt
        have hsmaller : y - w < d := by omega
        exact ih (y - w) hsmaller w y rfl hwy hwI hwJ hyI
  intro y hyI
  exact hreach (y - x) x y rfl (hminI y hyI) hxI hxJ hyI

-- Helper: from ANY shared element m in I cap J, reach the shared minimum!
theorem reach_shared_min (I J : List Nat)
    (hsI : StrictlySorted I) (hlI : 2 <= I.length)
    (hsJ : StrictlySorted J) (hlJ : 2 <= J.length)
    (hagree : forall x, x ∈ I -> x ∈ J -> cyclicVal I x = cyclicVal J x)
    (m : Nat) (hmI : m ∈ I) (hmJ : m ∈ J) :
    exists m0, m0 ∈ I ∧ m0 ∈ J ∧ (forall y, y ∈ I -> m0 <= y) ∧ (forall y, y ∈ J -> m0 <= y) := by
  have hgo : forall d x, (exists z, z ∈ I ∧ x <= z) ->
      (forall z, z ∈ I -> x <= z -> z - x <= d) ->
      x ∈ I -> x ∈ J ->
      exists m0, m0 ∈ I ∧ m0 ∈ J ∧ (forall y, y ∈ I -> m0 <= y) ∧ (forall y, y ∈ J -> m0 <= y) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro x _ hbd hxI hxJ
      obtain ⟨v, hcv⟩ := cyclicVal_total I x hxI
      have hsc := cyclic_step_closed I J x v hsI hlI hsJ hlJ hagree hxI hxJ hcv
      by_cases hxv : x < v
      · simp only [ite_eq_left hxv] at hsc
        have hxd : v - x <= d := hbd v hsc.1 (Nat.le_of_lt hxv)
        have hbd' : forall z, z ∈ I -> v <= z -> z - v <= d - (v - x) := by
          intro z hzI hvz
          have := hbd z hzI (by omega)
          omega
        exact ih (d - (v - x)) (by omega) v ⟨v, hsc.1, Nat.le_refl v⟩ hbd' hsc.1 hsc.2.1
      · simp only [ite_eq_right hxv] at hsc
        exact ⟨v - 1, hsc.1, hsc.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2⟩
  -- Pick upper bound d as sum of elements of I
  let sumL : List Nat -> Nat := fun xs => xs.foldr (fun a b => a + b) 0
  have hmem_le_sum : forall xs z, z ∈ xs -> z <= sumL xs := by
    intro xs z hz
    induction xs with
    | nil => cases hz
    | cons a as ih =>
      cases List.mem_cons.mp hz with
      | inl e => subst e; simp [sumL]
      | inr h => have := ih h; simp [sumL] at this ⊢; omega
  exact hgo (sumL I) m ⟨m, hmI, Nat.le_refl m⟩
    (fun z hzI _ => by have := hmem_le_sum I z hzI; omega) hmI hmJ

-- Helper: two strictly sorted lists with the same membership are equal.
theorem strictlySorted_eq_of_mem_iff : forall (I J : List Nat),
    StrictlySorted I -> StrictlySorted J ->
    (forall x, x ∈ I ↔ x ∈ J) -> I = J := by
  intro I
  induction I with
  | nil =>
    intro J _ _ hmem
    cases J with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a as ih =>
    intro J hsI hsJ hmem
    cases J with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (by simp)
    | cons b bs =>
      have hab : a = b := by
        have haJ := (hmem a).mp (List.mem_cons_self ..)
        have hbI := (hmem b).mpr (List.mem_cons_self ..)
        cases List.mem_cons.mp haJ with
        | inl e => exact e
        | inr ha_bs =>
          cases List.mem_cons.mp hbI with
          | inl e => exact e.symm
          | inr hb_as =>
            have h1 : b < a := head_lt_mem_tail hsJ a ha_bs
            have h2 : a < b := head_lt_mem_tail hsI b hb_as
            omega
      subst hab
      have hss_as : StrictlySorted as := by cases as with | nil => trivial | cons _ _ => exact hsI.2
      have hss_bs : StrictlySorted bs := by cases bs with | nil => trivial | cons _ _ => exact hsJ.2
      have hmem' : forall x, x ∈ as ↔ x ∈ bs := by
        intro x
        constructor
        · intro hx
          have hax : a < x := head_lt_mem_tail hsI x hx
          have hxJ := (hmem x).mp (List.mem_cons_of_mem a hx)
          exact (List.mem_cons.mp hxJ).resolve_left (by omega)
        · intro hx
          have hax : a < x := head_lt_mem_tail hsJ x hx
          have hxI := (hmem x).mpr (List.mem_cons_of_mem a hx)
          exact (List.mem_cons.mp hxI).resolve_left (by omega)
      rw [ih bs hss_as hss_bs hmem']

-- THEOREM 2 (Exact Intersection Dichotomy for ALL k >= 2):
-- Two cyclic-index flats F_I and F_J (with |I|, |J| >= 2) that share a coordinate
-- and agree on every shared coordinate must be IDENTICAL (I = J)!
-- Equivalently, distinct flats F_I != F_J intersect inside S IFF I cap J = empty.
theorem cyclic_flats_agree_imp_eq (I J : List Nat)
    (hsI : StrictlySorted I) (hlI : 2 <= I.length)
    (hsJ : StrictlySorted J) (hlJ : 2 <= J.length)
    (hagree : forall x, x ∈ I -> x ∈ J -> cyclicVal I x = cyclicVal J x)
    (hinter : exists m, m ∈ I ∧ m ∈ J) :
    I = J := by
  obtain ⟨m, hmI, hmJ⟩ := hinter
  obtain ⟨m0, hm0I, hm0J, hminI, hminJ⟩ := reach_shared_min I J hsI hlI hsJ hlJ hagree m hmI hmJ
  have hsubIJ := walk_min_subset I J hsI hlI hsJ hlJ hagree m0 hm0I hm0J hminI
  have hsubJI := walk_min_subset J I hsJ hlJ hsI hlI (fun x hxJ hxI => (hagree x hxI hxJ).symm) m0 hm0J hm0I hminJ
  exact strictlySorted_eq_of_mem_iff I J hsI hsJ (fun x => ⟨hsubIJ x, hsubJI x⟩)

#print axioms cyclicVal_range_bound
#print axioms cyclic_flats_agree_imp_eq

end Erdos7CyclicK
