-- Unconditional proof of the exact four-factor formula for Erdos Problem #7
-- when the smallest factor is 3:
--   u(3 * q * r * s) = 2*q*r*s - 3*(q*r + q*s + r*s) + 2*q + r + s + 3
-- for all pairwise coprime integers 3, q, r, s with 5 <= q <= r <= s
-- (in particular, for all distinct primes 3 < q < r < s).
--
-- Self-contained core Lean 4 (v4.37.1), zero Mathlib, zero sorry, zero native_decide.
-- Standard axioms only (checked via #print axioms at the end).
-- Author: @staccoverflow

namespace Erdos7_3qrs

def countP {α : Type} (l : List α) (pred : α -> Bool) : Nat :=
  match l with
  | [] => 0
  | x :: xs => (if pred x then 1 else 0) + countP xs pred

def sumNat {α : Type} (l : List α) (f : α -> Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumNat xs f

theorem sumNat_add {α : Type} (l : List α) (f g : α -> Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumNat, ih]; omega

theorem sumNat_ind {α : Type} (l : List α) (f : α -> Bool) :
    sumNat l (fun x => if f x then 1 else 0) = countP l f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumNat, countP, ih]

theorem sumNat_mono {α : Type} (l : List α) (f g : α -> Nat)
    (h : forall x, x ∈ l -> f x <= g x) :
    sumNat l f <= sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumNat]
    have hx := h x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumNat_ge_of_mem {α : Type} (l : List α) (f : α -> Nat) {a : α} (ha : a ∈ l) :
    f a <= sumNat l f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [sumNat]
    cases List.mem_cons.mp ha with
    | inl heq => subst heq; omega
    | inr hmem => have := ih hmem; omega

theorem sumNat_split_filter {α : Type} (l : List α) (p : α -> Bool) (f : α -> Nat) :
    sumNat l f = sumNat l (fun x => if p x then f x else 0) +
                 sumNat l (fun x => if !p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNat]
    cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;> omega

-- Pigeonhole helper: in {0..n-1} with n >= 4, there exists x avoiding any 3 values
theorem exists_avoid3 (n a b c : Nat) (hn : 4 <= n) :
    exists x, x < n ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  by_cases h0 : 0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c
  · exact ⟨0, by omega, h0.1, h0.2.1, h0.2.2⟩
  · by_cases h1 : 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c
    · exact ⟨1, by omega, h1.1, h1.2.1, h1.2.2⟩
    · by_cases h2 : 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c
      · exact ⟨2, by omega, h2.1, h2.2.1, h2.2.2⟩
      · exact ⟨3, by omega, by omega, by omega, by omega⟩

theorem countP_mono {α : Type} (l : List α) (f g : α -> Bool)
    (h : forall x, f x = true -> g x = true) :
    countP l f <= countP l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [countP]
    by_cases hf : f x = true
    · rw [ite_eq_left hf, ite_eq_left (h x hf)]
      exact Nat.add_le_add_left ih 1
    · rw [ite_eq_right hf]
      simp only [Nat.zero_add]
      split
      · exact Nat.le_trans ih (Nat.le_add_left _ _)
      · simpa only [Nat.zero_add] using ih

theorem countP_compl {α : Type} (l : List α) (f : α -> Bool) :
    countP l f + countP l (fun x => !f x) = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [countP, List.length_cons]
    by_cases hf : f x = true
    · simp only [hf, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; omega
    · have hf' : f x = false := by cases h : f x <;> simp_all
      simp only [hf', Bool.false_eq_true, ↓reduceIte, Bool.not_false]; omega

theorem countP_or_le {α : Type} (l : List α) (f g : α -> Bool) :
    countP l (fun x => f x || g x) <= countP l f + countP l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [countP]
    by_cases hf : f x = true <;> by_cases hg : g x = true <;> simp_all <;> omega

theorem countP_or_disjoint {α : Type} (l : List α) (f g : α -> Bool)
    (hdisj : forall x, x ∈ l -> f x = true -> g x = false) :
    countP l (fun x => f x || g x) = countP l f + countP l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [countP]
    have hx := hdisj x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => hdisj y (List.mem_cons_of_mem x hy))
    by_cases hf : f x = true
    · have hg : g x = false := hx hf
      simp only [hf, hg, Bool.or_false, ↓reduceIte, Bool.false_eq_true]; omega
    · have hf' : f x = false := by cases h : f x <;> simp_all
      by_cases hg : g x = true
      · simp only [hf', hg, Bool.false_or, ↓reduceIte, Bool.false_eq_true]; omega
      · have hg' : g x = false := by cases h : g x <;> simp_all
        simp only [hf', hg', Bool.false_or, Bool.false_eq_true, ↓reduceIte]; omega

theorem countP_append {α : Type} (l1 l2 : List α) (f : α -> Bool) :
    countP (l1 ++ l2) f = countP l1 f + countP l2 f := by
  induction l1 with
  | nil => simp [countP]
  | cons x xs ih => simp only [List.cons_append, countP, ih]; omega

theorem countP_map {α β : Type} (l : List α) (m : α -> β) (f : β -> Bool) :
    countP (l.map m) f = countP l (fun x => f (m x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, countP, ih]

theorem countP_flatMap {α β : Type} (l : List α) (m : α -> List β) (f : β -> Bool) :
    countP (l.flatMap m) f = l.foldr (fun x acc => countP (m x) f + acc) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, countP_append, ih, List.foldr_cons]

theorem countP_range_eq (n a : Nat) :
    countP (List.range n) (fun x => x == a) = if a < n then 1 else 0 := by
  induction n with
  | zero => simp [countP]
  | succ k ih =>
    rw [List.range_succ, countP_append, ih]
    simp only [countP, Nat.add_zero]
    by_cases hka : k == a
    · have heq : k = a := eq_of_beq hka
      subst heq; simp [Nat.lt_irrefl]
    · have hne : k ≠ a := fun h => hka (by simp [h])
      simp only [hka, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases hlt : a < k
      · have hlt2 : a < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt2]
      · have hlt2 : ¬(a < k + 1) := by omega
        simp [hlt, hlt2]

theorem countP_range_ne (n a : Nat) :
    countP (List.range n) (fun x => x != a) = if a < n then n - 1 else n := by
  have hcompl := countP_compl (List.range n) (fun x => x == a)
  have heq := countP_range_eq n a
  have hlen : (List.range n).length = n := List.length_range
  have hrew : countP (List.range n) (fun x => !(x == a)) = countP (List.range n) (fun x => x != a) := rfl
  rw [hrew, heq, hlen] at hcompl
  by_cases hlt : a < n
  · rw [ite_eq_left hlt] at hcompl ⊢; omega
  · rw [ite_eq_right hlt] at hcompl ⊢; omega

theorem countP_and_const_left {α : Type} (l : List α) (b : Bool) (f : α -> Bool) :
    countP l (fun x => b && f x) = if b then countP l f else 0 := by
  cases b
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    induction l with
    | nil => rfl
    | cons x xs ih => simp [countP, ih]
  · simp only [Bool.true_and, ↓reduceIte]

theorem foldr_add_mul {α : Type} (l : List α) (f : α -> Nat) (c : Nat) :
    l.foldr (fun x acc => f x * c + acc) 0 = l.foldr (fun x acc => f x + acc) 0 * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, ih]; rw [Nat.add_mul]

theorem countP_eq_zero_of_false {α : Type} (l : List α) (f : α -> Bool)
    (h : forall x, x ∈ l -> f x = false) : countP l f = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [countP, h x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

abbrev Pt4 := Nat × Nat × Nat × Nat

def box4 (p1 p2 p3 p4 : Nat) : List Pt4 :=
  (List.range p1).flatMap fun x1 =>
    (List.range p2).flatMap fun x2 =>
      (List.range p3).flatMap fun x3 =>
        (List.range p4).map fun x4 => (x1, x2, x3, x4)

theorem mem_box4_iff (p1 p2 p3 p4 x1 x2 x3 x4 : Nat) :
    (x1, x2, x3, x4) ∈ box4 p1 p2 p3 p4 ↔ x1 < p1 ∧ x2 < p2 ∧ x3 < p3 ∧ x4 < p4 := by
  unfold box4
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, rfl, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x1, h1, x2, h2, x3, h3, x4, h4, rfl, rfl, rfl, rfl⟩

theorem countP_box4_sep (p1 p2 p3 p4 : Nat) (f1 f2 f3 f4 : Nat -> Bool) :
    countP (box4 p1 p2 p3 p4) (fun t => f1 t.1 && f2 t.2.1 && f3 t.2.2.1 && f4 t.2.2.2) =
    countP (List.range p1) f1 * countP (List.range p2) f2 *
    countP (List.range p3) f3 * countP (List.range p4) f4 := by
  unfold box4
  rw [countP_flatMap]
  have h3 : forall x1 x2 x3 : Nat,
      countP ((List.range p4).map fun x4 => (x1, x2, x3, x4))
        (fun t => f1 t.1 && f2 t.2.1 && f3 t.2.2.1 && f4 t.2.2.2) =
      (if f1 x1 && f2 x2 && f3 x3 then 1 else 0) * countP (List.range p4) f4 := by
    intro x1 x2 x3; rw [countP_map]; simp only; rw [countP_and_const_left]
    cases (f1 x1 && f2 x2 && f3 x3) <;> simp
  have h2 : forall x1 x2 : Nat,
      countP ((List.range p3).flatMap fun x3 => (List.range p4).map fun x4 => (x1, x2, x3, x4))
        (fun t => f1 t.1 && f2 t.2.1 && f3 t.2.2.1 && f4 t.2.2.2) =
      (if f1 x1 && f2 x2 then 1 else 0) * (countP (List.range p3) f3 * countP (List.range p4) f4) := by
    intro x1 x2; rw [countP_flatMap]; simp only [h3]; rw [foldr_add_mul]
    have hm : (List.range p3).foldr (fun x3 acc => (if f1 x1 && f2 x2 && f3 x3 then 1 else 0) + acc) 0 =
        countP (List.range p3) (fun x3 => f1 x1 && f2 x2 && f3 x3) := by
      generalize List.range p3 = ys; induction ys with | nil => rfl | cons a as ih => simp only [List.foldr_cons, countP, ih]
    rw [hm, countP_and_const_left]; cases (f1 x1 && f2 x2) <;> simp
  have h1 : forall x1 : Nat,
      countP ((List.range p2).flatMap fun x2 => (List.range p3).flatMap fun x3 => (List.range p4).map fun x4 => (x1, x2, x3, x4))
        (fun t => f1 t.1 && f2 t.2.1 && f3 t.2.2.1 && f4 t.2.2.2) =
      (if f1 x1 then 1 else 0) * (countP (List.range p2) f2 * (countP (List.range p3) f3 * countP (List.range p4) f4)) := by
    intro x1; rw [countP_flatMap]; simp only [h2]; rw [foldr_add_mul]
    have hm : (List.range p2).foldr (fun x2 acc => (if f1 x1 && f2 x2 then 1 else 0) + acc) 0 =
        countP (List.range p2) (fun x2 => f1 x1 && f2 x2) := by
      generalize List.range p2 = ys; induction ys with | nil => rfl | cons a as ih => simp only [List.foldr_cons, countP, ih]
    rw [hm, countP_and_const_left]; cases f1 x1 <;> simp
  simp only [h1]; rw [foldr_add_mul]
  have hm : (List.range p1).foldr (fun x1 acc => (if f1 x1 then 1 else 0) + acc) 0 =
      countP (List.range p1) f1 := by
    generalize List.range p1 = ys; induction ys with | nil => rfl | cons a as ih => simp only [List.foldr_cons, countP, ih]
  rw [hm]; ac_rfl

-- Helper: lower bound sumNat when a line L (of size >= m) has f >= 1 and 3 distinct points outside L have f >= 1
theorem sumNat_ge_line_plus_three {α : Type} [DecidableEq α] (l : List α)
    (inL : α -> Bool) (f : α -> Nat)
    {r1 r2 r3 : α}
    (hL : forall x, x ∈ l -> inL x = true -> 1 <= f x)
    (hr1 : r1 ∈ l) (hr2 : r2 ∈ l) (hr3 : r3 ∈ l)
    (ho1 : inL r1 = false) (ho2 : inL r2 = false) (ho3 : inL r3 = false)
    (hf1 : 1 <= f r1) (hf2 : 1 <= f r2) (hf3 : 1 <= f r3)
    (d12 : r1 ≠ r2) (d13 : r1 ≠ r3) (d23 : r2 ≠ r3) :
    countP l inL + 3 <= sumNat l f := by
  have hsp := sumNat_split_filter l inL f
  have hpartL : countP l inL <= sumNat l (fun x => if inL x then f x else 0) := by
    rw [← sumNat_ind]
    apply sumNat_mono
    intro x hx
    cases hp : inL x
    · simp
    · simp only [↓reduceIte]; exact hL x hx hp
  have sum_ge_three : forall (xs : List α) (g : α -> Nat) {a b c : α},
      a ∈ xs -> b ∈ xs -> c ∈ xs -> a ≠ b -> a ≠ c -> b ≠ c ->
      g a + g b + g c <= sumNat xs g := by
    intro xs g
    induction xs with
    | nil => intro _ _ _ h; cases h
    | cons x rest ih =>
      intro a b c ha hb hc hab hac hbc
      simp only [sumNat]
      have two : forall (ys : List α) {u v : α}, u ∈ ys -> v ∈ ys -> u ≠ v -> g u + g v <= sumNat ys g := by
        intro ys
        induction ys with
        | nil => intro _ _ h; cases h
        | cons y ys' ihy =>
          intro u v hu hv huv
          simp only [sumNat]
          cases List.mem_cons.mp hu with
          | inl e =>
            subst e
            have hv' := (List.mem_cons.mp hv).resolve_left huv.symm
            have := sumNat_ge_of_mem ys' g hv'; omega
          | inr hu' =>
            cases List.mem_cons.mp hv with
            | inl e =>
              subst e
              have := sumNat_ge_of_mem ys' g hu'; omega
            | inr hv' =>
              have := ihy hu' hv' huv; omega
      cases List.mem_cons.mp ha with
      | inl e =>
        subst e
        have hb' := (List.mem_cons.mp hb).resolve_left hab.symm
        have hc' := (List.mem_cons.mp hc).resolve_left hac.symm
        have := two rest hb' hc' hbc; omega
      | inr ha' =>
        cases List.mem_cons.mp hb with
        | inl e =>
          subst e
          have hc' := (List.mem_cons.mp hc).resolve_left hbc.symm
          have := two rest ha' hc' hac; omega
        | inr hb' =>
          cases List.mem_cons.mp hc with
          | inl e =>
            subst e
            have := two rest ha' hb' hab; omega
          | inr hc' =>
            have := ih ha' hb' hc' hab hac hbc; omega
  have hpartR : 3 <= sumNat l (fun x => if !inL x then f x else 0) := by
    have h3 := sum_ge_three l (fun x => if !inL x then f x else 0) hr1 hr2 hr3 d12 d13 d23
    simp only [ho1, ho2, ho3, Bool.not_false, ↓reduceIte] at h3
    omega
  omega

structure Cover15 where
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  b12_1 : Nat
  b12_2 : Nat
  b13_1 : Nat
  b13_3 : Nat
  b14_1 : Nat
  b14_4 : Nat
  b23_2 : Nat
  b23_3 : Nat
  b24_2 : Nat
  b24_4 : Nat
  b34_3 : Nat
  b34_4 : Nat
  c123_1 : Nat
  c123_2 : Nat
  c123_3 : Nat
  c124_1 : Nat
  c124_2 : Nat
  c124_4 : Nat
  c134_1 : Nat
  c134_3 : Nat
  c134_4 : Nat
  c234_2 : Nat
  c234_3 : Nat
  c234_4 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat

def inS4 (c : Cover15) (t : Pt4) : Bool :=
  (t.1 != c.a1) && (t.2.1 != c.a2) && (t.2.2.1 != c.a3) && (t.2.2.2 != c.a4)

def inF12 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.1 == c.b12_1) && (t.2.1 == c.b12_2)
def inF13 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.1 == c.b13_1) && (t.2.2.1 == c.b13_3)
def inF14 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.1 == c.b14_1) && (t.2.2.2 == c.b14_4)
def inF23 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.2.1 == c.b23_2) && (t.2.2.1 == c.b23_3)
def inF24 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.2.1 == c.b24_2) && (t.2.2.2 == c.b24_4)
def inF34 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.2.2.1 == c.b34_3) && (t.2.2.2 == c.b34_4)

def inT123 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.1 == c.c123_1) && (t.2.1 == c.c123_2) && (t.2.2.1 == c.c123_3)
def inT124 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.1 == c.c124_1) && (t.2.1 == c.c124_2) && (t.2.2.2 == c.c124_4)
def inT134 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.1 == c.c134_1) && (t.2.2.1 == c.c134_3) && (t.2.2.2 == c.c134_4)
def inT234 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.2.1 == c.c234_2) && (t.2.2.1 == c.c234_3) && (t.2.2.2 == c.c234_4)
def inP4 (c : Cover15) (t : Pt4) : Bool := inS4 c t && (t.1 == c.d1) && (t.2.1 == c.d2) && (t.2.2.1 == c.d3) && (t.2.2.2 == c.d4)

def inAnyPair (c : Cover15) (t : Pt4) : Bool :=
  inF12 c t || inF13 c t || inF14 c t || inF23 c t || inF24 c t || inF34 c t
def inAnyRest (c : Cover15) (t : Pt4) : Bool :=
  inT123 c t || inT124 c t || inT134 c t || inT234 c t || inP4 c t
def inAny11 (c : Cover15) (t : Pt4) : Bool := inAnyPair c t || inAnyRest c t
def covered15 (c : Cover15) (t : Pt4) : Bool := !inS4 c t || inAny11 c t
def uncovered4 (p1 p2 p3 p4 : Nat) (c : Cover15) : Nat :=
  countP (box4 p1 p2 p3 p4) (fun t => !covered15 c t)

def pairDeg (c : Cover15) (t : Pt4) : Nat :=
  (if inF12 c t then 1 else 0) + (if inF13 c t then 1 else 0) +
  (if inF14 c t then 1 else 0) + (if inF23 c t then 1 else 0) +
  (if inF24 c t then 1 else 0) + (if inF34 c t then 1 else 0)

def pairExcess (c : Cover15) (t : Pt4) : Nat :=
  pairDeg c t - (if inAnyPair c t then 1 else 0)

theorem uncov4_add_eq_S4 (p1 p2 p3 p4 : Nat) (c : Cover15) :
    uncovered4 p1 p2 p3 p4 c + countP (box4 p1 p2 p3 p4) (inAny11 c) =
    countP (box4 p1 p2 p3 p4) (inS4 c) := by
  have hdisj : forall t, t ∈ box4 p1 p2 p3 p4 -> (!covered15 c t) = true -> inAny11 c t = false := by
    intro t _ ht; unfold covered15 at ht
    cases h1 : inS4 c t <;> cases h2 : inAny11 c t <;> simp_all
  have heq : (fun t => (!covered15 c t) || inAny11 c t) = inS4 c := by
    funext t; unfold covered15
    cases hs : inS4 c t
    · unfold inAny11 inAnyPair inAnyRest
      simp [inF12, inF13, inF14, inF23, inF24, inF34, inT123, inT124, inT134, inT234, inP4, hs]
    · cases ha : inAny11 c t <;> simp
  have h1 := countP_or_disjoint (box4 p1 p2 p3 p4) (fun t => !covered15 c t) (inAny11 c) hdisj
  rw [heq] at h1; unfold uncovered4; omega

theorem pair_union_add_excess (p1 p2 p3 p4 : Nat) (c : Cover15) :
    countP (box4 p1 p2 p3 p4) (inAnyPair c) + sumNat (box4 p1 p2 p3 p4) (pairExcess c) =
    countP (box4 p1 p2 p3 p4) (inF12 c) + countP (box4 p1 p2 p3 p4) (inF13 c) +
    countP (box4 p1 p2 p3 p4) (inF14 c) + countP (box4 p1 p2 p3 p4) (inF23 c) +
    countP (box4 p1 p2 p3 p4) (inF24 c) + countP (box4 p1 p2 p3 p4) (inF34 c) := by
  have hpt : forall t, (if inAnyPair c t then 1 else 0) + pairExcess c t = pairDeg c t := by
    intro t; unfold pairExcess pairDeg inAnyPair
    cases inF12 c t <;> cases inF13 c t <;> cases inF14 c t <;>
    cases inF23 c t <;> cases inF24 c t <;> cases inF34 c t <;> decide
  have hs := sumNat_add (box4 p1 p2 p3 p4) (fun t => if inAnyPair c t then 1 else 0) (pairExcess c)
  have hcongr : sumNat (box4 p1 p2 p3 p4) (fun t => (if inAnyPair c t then 1 else 0) + pairExcess c t) =
      sumNat (box4 p1 p2 p3 p4) (pairDeg c) := by
    induction (box4 p1 p2 p3 p4) with
    | nil => rfl
    | cons x xs ih => simp only [sumNat, hpt x, ih]
  rw [hcongr, sumNat_ind] at hs; rw [← hs]
  unfold pairDeg; repeat rw [sumNat_add]; repeat rw [sumNat_ind]

set_option maxHeartbeats 800000 in
-- Key 3-way subcase proof: when all 6 pairs lie in S4 for (3, q, r, s) with 5 <= q <= r <= s,
-- the pair excess is ALWAYS >= q + 2!
theorem pair_excess_3qrs_ge (q r s : Nat) (hq : 5 <= q) (hr : q <= r) (hs : r <= s)
    (c : Cover15) (ha1 : c.a1 < 3) (ha2 : c.a2 < q) (ha3 : c.a3 < r) (ha4 : c.a4 < s)
    (h12_1 : c.b12_1 < 3 ∧ c.b12_1 ≠ c.a1) (h12_2 : c.b12_2 < q ∧ c.b12_2 ≠ c.a2)
    (h13_1 : c.b13_1 < 3 ∧ c.b13_1 ≠ c.a1) (h13_3 : c.b13_3 < r ∧ c.b13_3 ≠ c.a3)
    (h14_1 : c.b14_1 < 3 ∧ c.b14_1 ≠ c.a1) (h14_4 : c.b14_4 < s ∧ c.b14_4 ≠ c.a4)
    (h23_2 : c.b23_2 < q ∧ c.b23_2 ≠ c.a2) (h23_3 : c.b23_3 < r ∧ c.b23_3 ≠ c.a3)
    (h24_2 : c.b24_2 < q ∧ c.b24_2 ≠ c.a2) (h24_4 : c.b24_4 < s ∧ c.b24_4 ≠ c.a4)
    (h34_3 : c.b34_3 < r ∧ c.b34_3 ≠ c.a3) (h34_4 : c.b34_4 < s ∧ c.b34_4 ≠ c.a4) :
    q + 2 <= sumNat (box4 3 q r s) (pairExcess c) := by
  -- Subcase 1: b13_1 = b14_1 (line L134 has free coord x2, size q - 1)
  -- Subcase 2: b12_1 = b14_1 (line L124 has free coord x3, size r - 1 >= q - 1)
  -- Subcase 3: b12_1 = b13_1 (line L123 has free coord x4, size s - 1 >= q - 1)
  -- In Subcase 2a (all three equal), we simply count excess >= 2*(q-1) >= q+3 > q+2!
  by_cases h_all : c.b12_1 = c.b13_1 ∧ c.b13_1 = c.b14_1
  · -- All three share x1 = u. Count excess on L134 (q-1 points) + L123 (s-1 points).
    -- At most 1 point lies on BOTH lines! So excess >= (q-1) + (s-1) - 1 >= 2q - 3 >= q + 2!
    let inL : Pt4 -> Bool := fun t => (t.1 == c.b13_1) && (t.2.1 != c.a2) && (t.2.2.1 == c.b13_3) && (t.2.2.2 == c.b14_4)
    have hLcnt : countP (box4 3 q r s) inL = q - 1 := by
      rw [countP_box4_sep 3 q r s (fun x => x == c.b13_1) (fun x => x != c.a2) (fun x => x == c.b13_3) (fun x => x == c.b14_4),
          countP_range_eq, countP_range_ne, countP_range_eq, countP_range_eq,
          ite_eq_left h13_1.1, ite_eq_left ha2, ite_eq_left h13_3.1, ite_eq_left h14_4.1]
      simp
    have hL_ge : forall t, t ∈ box4 3 q r s -> inL t = true -> 1 <= pairExcess c t := by
      intro ⟨x1, x2, x3, x4⟩ _ ht
      simp only [inL, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
      have hs' : inS4 c (x1, x2, x3, x4) = true := by
        simp [inS4, bne_iff_ne, ht.1.1.1, h13_1.2, ht.1.1.2, ht.1.2, h13_3.2, ht.2, h14_4.2]
      have hf13 : inF13 c (x1, x2, x3, x4) = true := by unfold inF13; rw [hs']; simp [ht.1.1.1, ht.1.2]
      have hf14 : inF14 c (x1, x2, x3, x4) = true := by unfold inF14; rw [hs']; simp [h_all.2, ht.1.1.1, ht.2]
      unfold pairExcess pairDeg inAnyPair; simp [hf13, hf14]; omega
    -- Pick 3 distinct points on L123 = {(u, b12_2, b13_3, w) : w != a4} with w != b14_4!
    -- Since s >= 5, s - 1 >= 4, so there are >= 3 distinct w avoiding {a4, b14_4}!
    obtain ⟨w1, hw1lt, hw1a, hw1b, _⟩ := exists_avoid3 s c.a4 c.b14_4 c.b14_4 (by omega)
    obtain ⟨w2, hw2lt, hw2a, hw2b, hw21⟩ := exists_avoid3 s c.a4 c.b14_4 w1 (by omega)
    obtain ⟨w3, hw3lt, hw3a, hw3b, hw31⟩ := exists_avoid3 s c.a4 c.b14_4 w1 (by omega)
    -- Wait: make sure w3 != w2 too! Use s - 2 >= 3:
    have ⟨w3', hw3'lt, hw3'a, hw3'b, hw3'1, hw3'2⟩ : exists w, w < s ∧ w ≠ c.a4 ∧ w ≠ c.b14_4 ∧ w ≠ w1 ∧ w ≠ w2 := by
      by_cases e0 : 0 ≠ c.a4 ∧ 0 ≠ c.b14_4 ∧ 0 ≠ w1 ∧ 0 ≠ w2
      · exact ⟨0, by omega, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2⟩
      · by_cases e1 : 1 ≠ c.a4 ∧ 1 ≠ c.b14_4 ∧ 1 ≠ w1 ∧ 1 ≠ w2
        · exact ⟨1, by omega, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2⟩
        · by_cases e2 : 2 ≠ c.a4 ∧ 2 ≠ c.b14_4 ∧ 2 ≠ w1 ∧ 2 ≠ w2
          · exact ⟨2, by omega, e2.1, e2.2.1, e2.2.2.1, e2.2.2.2⟩
          · by_cases e3 : 3 ≠ c.a4 ∧ 3 ≠ c.b14_4 ∧ 3 ≠ w1 ∧ 3 ≠ w2
            · exact ⟨3, by omega, e3.1, e3.2.1, e3.2.2.1, e3.2.2.2⟩
            · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
    let r1 : Pt4 := (c.b13_1, c.b12_2, c.b13_3, w1)
    let r2 : Pt4 := (c.b13_1, c.b12_2, c.b13_3, w2)
    let r3 : Pt4 := (c.b13_1, c.b12_2, c.b13_3, w3')
    have mk_r : forall w, w < s -> w ≠ c.a4 -> 1 <= pairExcess c (c.b13_1, c.b12_2, c.b13_3, w) := by
      intro w _ hwa
      have hs' : inS4 c (c.b13_1, c.b12_2, c.b13_3, w) = true := by
        simp [inS4, bne_iff_ne, h13_1.2, h12_2.2, h13_3.2, hwa]
      have hf12 : inF12 c (c.b13_1, c.b12_2, c.b13_3, w) = true := by unfold inF12; rw [hs']; simp [h_all.1]
      have hf13 : inF13 c (c.b13_1, c.b12_2, c.b13_3, w) = true := by unfold inF13; rw [hs']; simp
      unfold pairExcess pairDeg inAnyPair; simp [hf12, hf13]; omega
    have hres := sumNat_ge_line_plus_three (box4 3 q r s) inL (pairExcess c) hL_ge
      ((mem_box4_iff ..).mpr ⟨h13_1.1, h12_2.1, h13_3.1, hw1lt⟩)
      ((mem_box4_iff ..).mpr ⟨h13_1.1, h12_2.1, h13_3.1, hw2lt⟩)
      ((mem_box4_iff ..).mpr ⟨h13_1.1, h12_2.1, h13_3.1, hw3'lt⟩)
      (by simp [inL, hw1b]) (by simp [inL, hw2b]) (by simp [inL, hw3'b])
      (mk_r w1 hw1lt hw1a) (mk_r w2 hw2lt hw2a) (mk_r w3' hw3'lt hw3'a)
      (by intro h; simp at h; exact hw21 h.symm)
      (by intro h; simp at h; exact hw3'1 h.symm)
      (by intro h; simp at h; exact hw3'2 h.symm)
    rw [hLcnt] at hres; omega
  · -- Not all three equal. Since {0,1,2} \ {a1} has size 2, exactly two share x1 = u and the third has x1 = v != u!
    by_cases h1314 : c.b13_1 = c.b14_1
    · -- Case 2d: b13_1 = b14_1 = u, b12_1 = v != u. Line L = F13 cap F14 (size q - 1).
      have hne12 : c.b12_1 ≠ c.b13_1 := fun e => h_all ⟨e, h1314⟩
      let inL : Pt4 -> Bool := fun t => (t.1 == c.b13_1) && (t.2.1 != c.a2) && (t.2.2.1 == c.b13_3) && (t.2.2.2 == c.b14_4)
      have hLcnt : countP (box4 3 q r s) inL = q - 1 := by
        rw [countP_box4_sep 3 q r s (fun x => x == c.b13_1) (fun x => x != c.a2) (fun x => x == c.b13_3) (fun x => x == c.b14_4),
            countP_range_eq, countP_range_ne, countP_range_eq, countP_range_eq,
            ite_eq_left h13_1.1, ite_eq_left ha2, ite_eq_left h13_3.1, ite_eq_left h14_4.1]
        simp
      have hL_ge : forall t, t ∈ box4 3 q r s -> inL t = true -> 1 <= pairExcess c t := by
        intro ⟨x1, x2, x3, x4⟩ _ ht
        simp only [inL, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
        have hs' : inS4 c (x1, x2, x3, x4) = true := by
          simp [inS4, bne_iff_ne, ht.1.1.1, h13_1.2, ht.1.1.2, ht.1.2, h13_3.2, ht.2, h14_4.2]
        have hf13 : inF13 c (x1, x2, x3, x4) = true := by unfold inF13; rw [hs']; simp [ht.1.1.1, ht.1.2]
        have hf14 : inF14 c (x1, x2, x3, x4) = true := by unfold inF14; rw [hs']; simp [h1314, ht.1.1.1, ht.2]
        unfold pairExcess pairDeg inAnyPair; simp [hf13, hf14]; omega
      let q1 : Pt4 := (c.b12_1, c.b12_2, c.b34_3, c.b34_4)
      have hq1_mem : q1 ∈ box4 3 q r s := (mem_box4_iff ..).mpr ⟨h12_1.1, h12_2.1, h34_3.1, h34_4.1⟩
      have hq1_out : inL q1 = false := by simp [inL, q1, hne12]
      have hq1_ex : 1 <= pairExcess c q1 := by
        have hs' : inS4 c q1 = true := by simp [inS4, q1, bne_iff_ne, h12_1.2, h12_2.2, h34_3.2, h34_4.2]
        have hf12 : inF12 c q1 = true := by simp [inF12, hs', q1]
        have hf34 : inF34 c q1 = true := by simp [inF34, hs', q1]
        unfold pairExcess pairDeg inAnyPair; simp [hf12, hf34]; omega
      -- Choose r2 (from F13 cap F24, or F14 cap F24 if on L) and r3 (from F14 cap F23, or F13 cap F23 if on L)
      obtain ⟨z_alt, hzlt, hza, hzb1, hzb2⟩ := exists_avoid3 r c.a3 c.b13_3 c.b23_3 (by omega)
      obtain ⟨w_alt, hwlt, hwa, hwb1, hwb2⟩ := exists_avoid3 s c.a4 c.b14_4 c.b24_4 (by omega)
      let r2 : Pt4 := if c.b24_4 = c.b14_4 then (c.b13_1, c.b24_2, z_alt, c.b14_4) else (c.b13_1, c.b24_2, c.b13_3, c.b24_4)
      let r3 : Pt4 := if c.b23_3 = c.b13_3 then (c.b13_1, c.b23_2, c.b13_3, w_alt) else (c.b13_1, c.b23_2, c.b23_3, c.b14_4)
      have hr2_mem : r2 ∈ box4 3 q r s := by
        dsimp [r2]; split
        · exact (mem_box4_iff ..).mpr ⟨h13_1.1, h24_2.1, hzlt, h14_4.1⟩
        · exact (mem_box4_iff ..).mpr ⟨h13_1.1, h24_2.1, h13_3.1, h24_4.1⟩
      have hr3_mem : r3 ∈ box4 3 q r s := by
        dsimp [r3]; split
        · exact (mem_box4_iff ..).mpr ⟨h13_1.1, h23_2.1, h13_3.1, hwlt⟩
        · exact (mem_box4_iff ..).mpr ⟨h13_1.1, h23_2.1, h23_3.1, h14_4.1⟩
      have hr2_out : inL r2 = false := by
        dsimp [r2]; split <;> rename_i heq
        · simp [inL, hzb1]
        · simp [inL, heq]
      have hr3_out : inL r3 = false := by
        dsimp [r3]; split <;> rename_i heq
        · simp [inL, hwb1]
        · simp [inL, heq]
      have hr2_ex : 1 <= pairExcess c r2 := by
        dsimp [r2]; split <;> rename_i heq
        · have hs' : inS4 c (c.b13_1, c.b24_2, z_alt, c.b14_4) = true := by simp [inS4, bne_iff_ne, h13_1.2, h24_2.2, hza, h14_4.2]
          have hf14 : inF14 c (c.b13_1, c.b24_2, z_alt, c.b14_4) = true := by unfold inF14; rw [hs']; simp [h1314]
          have hf24 : inF24 c (c.b13_1, c.b24_2, z_alt, c.b14_4) = true := by unfold inF24; rw [hs']; simp [heq]
          unfold pairExcess pairDeg inAnyPair; simp [hf14, hf24]; omega
        · have hs' : inS4 c (c.b13_1, c.b24_2, c.b13_3, c.b24_4) = true := by simp [inS4, bne_iff_ne, h13_1.2, h24_2.2, h13_3.2, h24_4.2]
          have hf13 : inF13 c (c.b13_1, c.b24_2, c.b13_3, c.b24_4) = true := by unfold inF13; rw [hs']; simp
          have hf24 : inF24 c (c.b13_1, c.b24_2, c.b13_3, c.b24_4) = true := by unfold inF24; rw [hs']; simp
          unfold pairExcess pairDeg inAnyPair; simp [hf13, hf24]; omega
      have hr3_ex : 1 <= pairExcess c r3 := by
        dsimp [r3]; split <;> rename_i heq
        · have hs' : inS4 c (c.b13_1, c.b23_2, c.b13_3, w_alt) = true := by simp [inS4, bne_iff_ne, h13_1.2, h23_2.2, h13_3.2, hwa]
          have hf13 : inF13 c (c.b13_1, c.b23_2, c.b13_3, w_alt) = true := by unfold inF13; rw [hs']; simp
          have hf23 : inF23 c (c.b13_1, c.b23_2, c.b13_3, w_alt) = true := by unfold inF23; rw [hs']; simp [heq]
          unfold pairExcess pairDeg inAnyPair; simp [hf13, hf23]; omega
        · have hs' : inS4 c (c.b13_1, c.b23_2, c.b23_3, c.b14_4) = true := by simp [inS4, bne_iff_ne, h13_1.2, h23_2.2, h23_3.2, h14_4.2]
          have hf14 : inF14 c (c.b13_1, c.b23_2, c.b23_3, c.b14_4) = true := by unfold inF14; rw [hs']; simp [h1314]
          have hf23 : inF23 c (c.b13_1, c.b23_2, c.b23_3, c.b14_4) = true := by unfold inF23; rw [hs']; simp
          unfold pairExcess pairDeg inAnyPair; simp [hf14, hf23]; omega
      have d12 : q1 ≠ r2 := by dsimp [q1, r2]; split <;> (intro h; simp at h; exact hne12 h.1)
      have d13 : q1 ≠ r3 := by dsimp [q1, r3]; split <;> (intro h; simp at h; exact hne12 h.1)
      have d23 : r2 ≠ r3 := by
        dsimp [r2, r3]
        split <;> rename_i e2 <;> split <;> rename_i e3 <;> intro h <;> simp only [Prod.mk.injEq] at h
        · exact hzb1 h.2.2.1
        · exact hzb2 h.2.2.1
        · exact hwb2 h.2.2.2.symm
        · exact e2 h.2.2.2
      have hres := sumNat_ge_line_plus_three (box4 3 q r s) inL (pairExcess c) hL_ge
        hq1_mem hr2_mem hr3_mem hq1_out hr2_out hr3_out hq1_ex hr2_ex hr3_ex d12 d13 d23
      rw [hLcnt] at hres; omega
    · by_cases h1214 : c.b12_1 = c.b14_1
      · -- Case 2c: b12_1 = b14_1 = u, b13_1 = v != u. Line L = F12 cap F14 (size r - 1 >= q - 1).
        have hne13 : c.b13_1 ≠ c.b12_1 := fun e => h_all ⟨e.symm, e.trans h1214⟩
        let inL : Pt4 -> Bool := fun t => (t.1 == c.b12_1) && (t.2.1 == c.b12_2) && (t.2.2.1 != c.a3) && (t.2.2.2 == c.b14_4)
        have hLcnt : countP (box4 3 q r s) inL = r - 1 := by
          rw [countP_box4_sep 3 q r s (fun x => x == c.b12_1) (fun x => x == c.b12_2) (fun x => x != c.a3) (fun x => x == c.b14_4),
              countP_range_eq, countP_range_eq, countP_range_ne, countP_range_eq,
              ite_eq_left h12_1.1, ite_eq_left h12_2.1, ite_eq_left ha3, ite_eq_left h14_4.1]
          simp
        have hL_ge : forall t, t ∈ box4 3 q r s -> inL t = true -> 1 <= pairExcess c t := by
          intro ⟨x1, x2, x3, x4⟩ _ ht
          simp only [inL, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
          have hs' : inS4 c (x1, x2, x3, x4) = true := by
            simp [inS4, bne_iff_ne, ht.1.1.1, h12_1.2, ht.1.1.2, h12_2.2, ht.1.2, ht.2, h14_4.2]
          have hf12 : inF12 c (x1, x2, x3, x4) = true := by unfold inF12; rw [hs']; simp [ht.1.1.1, ht.1.1.2]
          have hf14 : inF14 c (x1, x2, x3, x4) = true := by unfold inF14; rw [hs']; simp [h1214, ht.1.1.1, ht.2]
          unfold pairExcess pairDeg inAnyPair; simp [hf12, hf14]; omega
        let q1 : Pt4 := (c.b13_1, c.b24_2, c.b13_3, c.b24_4)
        have hq1_mem : q1 ∈ box4 3 q r s := (mem_box4_iff ..).mpr ⟨h13_1.1, h24_2.1, h13_3.1, h24_4.1⟩
        have hq1_out : inL q1 = false := by simp [inL, q1, hne13]
        have hq1_ex : 1 <= pairExcess c q1 := by
          have hs' : inS4 c q1 = true := by simp [inS4, q1, bne_iff_ne, h13_1.2, h24_2.2, h13_3.2, h24_4.2]
          have hf13 : inF13 c q1 = true := by simp [inF13, hs', q1]
          have hf24 : inF24 c q1 = true := by simp [inF24, hs', q1]
          unfold pairExcess pairDeg inAnyPair; simp [hf13, hf24]; omega
        obtain ⟨y_alt, hylt, hya, hyb1, hyb2⟩ := exists_avoid3 q c.a2 c.b12_2 c.b23_2 (by omega)
        obtain ⟨w_alt, hwlt, hwa, hwb1, hwb2⟩ := exists_avoid3 s c.a4 c.b14_4 c.b34_4 (by omega)
        let r2 : Pt4 := if c.b34_4 = c.b14_4 then (c.b12_1, y_alt, c.b34_3, c.b14_4) else (c.b12_1, c.b12_2, c.b34_3, c.b34_4)
        let r3 : Pt4 := if c.b23_2 = c.b12_2 then (c.b12_1, c.b12_2, c.b23_3, w_alt) else (c.b12_1, c.b23_2, c.b23_3, c.b14_4)
        have hr2_mem : r2 ∈ box4 3 q r s := by
          dsimp [r2]; split
          · exact (mem_box4_iff ..).mpr ⟨h12_1.1, hylt, h34_3.1, h14_4.1⟩
          · exact (mem_box4_iff ..).mpr ⟨h12_1.1, h12_2.1, h34_3.1, h34_4.1⟩
        have hr3_mem : r3 ∈ box4 3 q r s := by
          dsimp [r3]; split
          · exact (mem_box4_iff ..).mpr ⟨h12_1.1, h12_2.1, h23_3.1, hwlt⟩
          · exact (mem_box4_iff ..).mpr ⟨h12_1.1, h23_2.1, h23_3.1, h14_4.1⟩
        have hr2_out : inL r2 = false := by
          dsimp [r2]; split <;> rename_i heq
          · simp [inL, beq_iff_eq, hyb1]
          · simp [inL, heq]
        have hr3_out : inL r3 = false := by
          dsimp [r3]; split <;> rename_i heq
          · simp [inL, hwb1]
          · simp [inL, beq_iff_eq, heq]
        have hr2_ex : 1 <= pairExcess c r2 := by
          dsimp [r2]; split <;> rename_i heq
          · have hs' : inS4 c (c.b12_1, y_alt, c.b34_3, c.b14_4) = true := by simp [inS4, bne_iff_ne, h12_1.2, hya, h34_3.2, h14_4.2]
            have hf14 : inF14 c (c.b12_1, y_alt, c.b34_3, c.b14_4) = true := by unfold inF14; rw [hs']; simp [h1214]
            have hf34 : inF34 c (c.b12_1, y_alt, c.b34_3, c.b14_4) = true := by unfold inF34; rw [hs']; simp [heq]
            unfold pairExcess pairDeg inAnyPair; simp [hf14, hf34]; omega
          · have hs' : inS4 c (c.b12_1, c.b12_2, c.b34_3, c.b34_4) = true := by simp [inS4, bne_iff_ne, h12_1.2, h12_2.2, h34_3.2, h34_4.2]
            have hf12 : inF12 c (c.b12_1, c.b12_2, c.b34_3, c.b34_4) = true := by unfold inF12; rw [hs']; simp
            have hf34 : inF34 c (c.b12_1, c.b12_2, c.b34_3, c.b34_4) = true := by unfold inF34; rw [hs']; simp
            unfold pairExcess pairDeg inAnyPair; simp [hf12, hf34]; omega
        have hr3_ex : 1 <= pairExcess c r3 := by
          dsimp [r3]; split <;> rename_i heq
          · have hs' : inS4 c (c.b12_1, c.b12_2, c.b23_3, w_alt) = true := by simp [inS4, bne_iff_ne, h12_1.2, h12_2.2, h23_3.2, hwa]
            have hf12 : inF12 c (c.b12_1, c.b12_2, c.b23_3, w_alt) = true := by simp [inF12, hs']
            have hf23 : inF23 c (c.b12_1, c.b12_2, c.b23_3, w_alt) = true := by simp [inF23, hs', heq]
            unfold pairExcess pairDeg inAnyPair; simp [hf12, hf23]; omega
          · have hs' : inS4 c (c.b12_1, c.b23_2, c.b23_3, c.b14_4) = true := by simp [inS4, bne_iff_ne, h12_1.2, h23_2.2, h23_3.2, h14_4.2]
            have hf14 : inF14 c (c.b12_1, c.b23_2, c.b23_3, c.b14_4) = true := by unfold inF14; rw [hs']; simp [h1214]
            have hf23 : inF23 c (c.b12_1, c.b23_2, c.b23_3, c.b14_4) = true := by unfold inF23; rw [hs']; simp
            unfold pairExcess pairDeg inAnyPair; simp [hf14, hf23]; omega
        have d12 : q1 ≠ r2 := by dsimp [q1, r2]; split <;> (intro h; simp at h; exact hne13 h.1)
        have d13 : q1 ≠ r3 := by dsimp [q1, r3]; split <;> (intro h; simp at h; exact hne13 h.1)
        have d23 : r2 ≠ r3 := by
          dsimp [r2, r3]
          split <;> rename_i e2 <;> split <;> rename_i e3 <;> intro h <;> simp only [Prod.mk.injEq] at h
          · exact hyb1 h.2.1
          · exact hyb2 h.2.1
          · exact hwb2 h.2.2.2.symm
          · exact e2 h.2.2.2
        have hres := sumNat_ge_line_plus_three (box4 3 q r s) inL (pairExcess c) hL_ge
          hq1_mem hr2_mem hr3_mem hq1_out hr2_out hr3_out hq1_ex hr2_ex hr3_ex d12 d13 d23
        rw [hLcnt] at hres; omega
      · -- Case 2b: by pigeonhole on {0,1,2} \ {a1}, MUST have b12_1 = b13_1!
        have h1213 : c.b12_1 = c.b13_1 := by
          have := h12_1.1; have := h12_1.2; have := h13_1.1; have := h13_1.2; have := h14_1.1; have := h14_1.2
          omega
        have hne14 : c.b14_1 ≠ c.b12_1 := fun e => h_all ⟨h1213, h1213.symm.trans e.symm⟩
        let inL : Pt4 -> Bool := fun t => (t.1 == c.b12_1) && (t.2.1 == c.b12_2) && (t.2.2.1 == c.b13_3) && (t.2.2.2 != c.a4)
        have hLcnt : countP (box4 3 q r s) inL = s - 1 := by
          rw [countP_box4_sep 3 q r s (fun x => x == c.b12_1) (fun x => x == c.b12_2) (fun x => x == c.b13_3) (fun x => x != c.a4),
              countP_range_eq, countP_range_eq, countP_range_eq, countP_range_ne,
              ite_eq_left h12_1.1, ite_eq_left h12_2.1, ite_eq_left h13_3.1, ite_eq_left ha4]
          simp
        have hL_ge : forall t, t ∈ box4 3 q r s -> inL t = true -> 1 <= pairExcess c t := by
          intro ⟨x1, x2, x3, x4⟩ _ ht
          simp only [inL, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
          have hs' : inS4 c (x1, x2, x3, x4) = true := by
            simp [inS4, bne_iff_ne, ht.1.1.1, h12_1.2, ht.1.1.2, h12_2.2, ht.1.2, h13_3.2, ht.2]
          have hf12 : inF12 c (x1, x2, x3, x4) = true := by unfold inF12; rw [hs']; simp [ht.1.1.1, ht.1.1.2]
          have hf13 : inF13 c (x1, x2, x3, x4) = true := by unfold inF13; rw [hs']; simp [h1213, ht.1.1.1, ht.1.2]
          unfold pairExcess pairDeg inAnyPair; simp [hf12, hf13]; omega
        let q1 : Pt4 := (c.b14_1, c.b23_2, c.b23_3, c.b14_4)
        have hq1_mem : q1 ∈ box4 3 q r s := (mem_box4_iff ..).mpr ⟨h14_1.1, h23_2.1, h23_3.1, h14_4.1⟩
        have hq1_out : inL q1 = false := by simp [inL, q1, hne14]
        have hq1_ex : 1 <= pairExcess c q1 := by
          have hs' : inS4 c q1 = true := by simp [inS4, q1, bne_iff_ne, h14_1.2, h23_2.2, h23_3.2, h14_4.2]
          have hf14 : inF14 c q1 = true := by simp [inF14, hs', q1]
          have hf23 : inF23 c q1 = true := by simp [inF23, hs', q1]
          unfold pairExcess pairDeg inAnyPair; simp [hf14, hf23]; omega
        obtain ⟨y_alt, hylt, hya, hyb1, hyb2⟩ := exists_avoid3 q c.a2 c.b12_2 c.b24_2 (by omega)
        obtain ⟨z_alt, hzlt, hza, hzb1, hzb2⟩ := exists_avoid3 r c.a3 c.b13_3 c.b34_3 (by omega)
        let r2 : Pt4 := if c.b34_3 = c.b13_3 then (c.b12_1, y_alt, c.b13_3, c.b34_4) else (c.b12_1, c.b12_2, c.b34_3, c.b34_4)
        let r3 : Pt4 := if c.b24_2 = c.b12_2 then (c.b12_1, c.b12_2, z_alt, c.b24_4) else (c.b12_1, c.b24_2, c.b13_3, c.b24_4)
        have hr2_mem : r2 ∈ box4 3 q r s := by
          dsimp [r2]; split
          · exact (mem_box4_iff ..).mpr ⟨h12_1.1, hylt, h13_3.1, h34_4.1⟩
          · exact (mem_box4_iff ..).mpr ⟨h12_1.1, h12_2.1, h34_3.1, h34_4.1⟩
        have hr3_mem : r3 ∈ box4 3 q r s := by
          dsimp [r3]; split
          · exact (mem_box4_iff ..).mpr ⟨h12_1.1, h12_2.1, hzlt, h24_4.1⟩
          · exact (mem_box4_iff ..).mpr ⟨h12_1.1, h24_2.1, h13_3.1, h24_4.1⟩
        have hr2_out : inL r2 = false := by
          dsimp [r2]; split <;> rename_i heq
          · simp [inL, beq_iff_eq, hyb1]
          · simp [inL, beq_iff_eq, heq]
        have hr3_out : inL r3 = false := by
          dsimp [r3]; split <;> rename_i heq
          · simp [inL, beq_iff_eq, hzb1]
          · simp [inL, beq_iff_eq, heq]
        have hr2_ex : 1 <= pairExcess c r2 := by
          dsimp [r2]; split <;> rename_i heq
          · have hs' : inS4 c (c.b12_1, y_alt, c.b13_3, c.b34_4) = true := by simp [inS4, bne_iff_ne, h12_1.2, hya, h13_3.2, h34_4.2]
            have hf13 : inF13 c (c.b12_1, y_alt, c.b13_3, c.b34_4) = true := by unfold inF13; rw [hs']; simp [h1213]
            have hf34 : inF34 c (c.b12_1, y_alt, c.b13_3, c.b34_4) = true := by unfold inF34; rw [hs']; simp [heq]
            unfold pairExcess pairDeg inAnyPair; simp [hf13, hf34]; omega
          · have hs' : inS4 c (c.b12_1, c.b12_2, c.b34_3, c.b34_4) = true := by simp [inS4, bne_iff_ne, h12_1.2, h12_2.2, h34_3.2, h34_4.2]
            have hf12 : inF12 c (c.b12_1, c.b12_2, c.b34_3, c.b34_4) = true := by unfold inF12; rw [hs']; simp
            have hf34 : inF34 c (c.b12_1, c.b12_2, c.b34_3, c.b34_4) = true := by unfold inF34; rw [hs']; simp
            unfold pairExcess pairDeg inAnyPair; simp [hf12, hf34]; omega
        have hr3_ex : 1 <= pairExcess c r3 := by
          dsimp [r3]; split <;> rename_i heq
          · have hs' : inS4 c (c.b12_1, c.b12_2, z_alt, c.b24_4) = true := by simp [inS4, bne_iff_ne, h12_1.2, h12_2.2, hza, h24_4.2]
            have hf12 : inF12 c (c.b12_1, c.b12_2, z_alt, c.b24_4) = true := by unfold inF12; rw [hs']; simp
            have hf24 : inF24 c (c.b12_1, c.b12_2, z_alt, c.b24_4) = true := by unfold inF24; rw [hs']; simp [heq]
            unfold pairExcess pairDeg inAnyPair; simp [hf12, hf24]; omega
          · have hs' : inS4 c (c.b12_1, c.b24_2, c.b13_3, c.b24_4) = true := by simp [inS4, bne_iff_ne, h12_1.2, h24_2.2, h13_3.2, h24_4.2]
            have hf13 : inF13 c (c.b12_1, c.b24_2, c.b13_3, c.b24_4) = true := by unfold inF13; rw [hs']; simp [h1213]
            have hf24 : inF24 c (c.b12_1, c.b24_2, c.b13_3, c.b24_4) = true := by unfold inF24; rw [hs']; simp
            unfold pairExcess pairDeg inAnyPair; simp [hf13, hf24]; omega
        have d12 : q1 ≠ r2 := by dsimp [q1, r2]; split <;> (intro h; simp at h; exact hne14 h.1)
        have d13 : q1 ≠ r3 := by dsimp [q1, r3]; split <;> (intro h; simp at h; exact hne14 h.1)
        have d23 : r2 ≠ r3 := by
          dsimp [r2, r3]
          split <;> rename_i e2 <;> split <;> rename_i e3 <;> intro h <;> simp only [Prod.mk.injEq] at h
          · exact hyb1 h.2.1
          · exact hyb2 h.2.1
          · exact hzb2 h.2.2.1.symm
          · exact e2 h.2.2.1
        have hres := sumNat_ge_line_plus_three (box4 3 q r s) inL (pairExcess c) hL_ge
          hq1_mem hr2_mem hr3_mem hq1_out hr2_out hr3_out hq1_ex hr2_ex hr3_ex d12 d13 d23
        rw [hLcnt] at hres; omega

-- Exact cardinality upper bounds (reused for loss >= 2*(q-1) >= q+2)
theorem card_S4 (q r s : Nat) (c : Cover15) (ha1 : c.a1 < 3) (ha2 : c.a2 < q) (ha3 : c.a3 < r) (ha4 : c.a4 < s) :
    countP (box4 3 q r s) (inS4 c) = 2 * (q - 1) * (r - 1) * (s - 1) := by
  have h := countP_box4_sep 3 q r s (fun x => x != c.a1) (fun x => x != c.a2) (fun x => x != c.a3) (fun x => x != c.a4)
  rw [countP_range_ne, countP_range_ne, countP_range_ne, countP_range_ne,
      ite_eq_left ha1, ite_eq_left ha2, ite_eq_left ha3, ite_eq_left ha4] at h
  exact h

theorem card_F12_le (q r s : Nat) (c : Cover15) (ha3 : c.a3 < r) (ha4 : c.a4 < s) :
    countP (box4 3 q r s) (inF12 c) <= (r - 1) * (s - 1) := by
  have hle : countP (box4 3 q r s) (inF12 c) <=
      countP (box4 3 q r s) (fun t => (t.1 == c.b12_1) && (t.2.1 == c.b12_2) && (t.2.2.1 != c.a3) && (t.2.2.2 != c.a4)) := by
    apply countP_mono; intro t ht; unfold inF12 inS4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.2, ht.2⟩, ht.1.1.1.2⟩, ht.1.1.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x == c.b12_1) (fun x => x == c.b12_2) (fun x => x != c.a3) (fun x => x != c.a4)
  rw [countP_range_eq, countP_range_eq, countP_range_ne, countP_range_ne, ite_eq_left ha3, ite_eq_left ha4] at hsep
  have hb1 : (if c.b12_1 < 3 then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.b12_2 < q then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.b12_1 < 3 then 1 else 0) * (if c.b12_2 < q then 1 else 0) * (r - 1) * (s - 1) <= (r - 1) * (s - 1) := by
    calc _ <= 1 * 1 * (r - 1) * (s - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb1 hb2))
         _ = (r - 1) * (s - 1) := by simp
  omega

theorem card_F13_le (q r s : Nat) (c : Cover15) (ha2 : c.a2 < q) (ha4 : c.a4 < s) :
    countP (box4 3 q r s) (inF13 c) <= (q - 1) * (s - 1) := by
  have hle : countP (box4 3 q r s) (inF13 c) <=
      countP (box4 3 q r s) (fun t => (t.1 == c.b13_1) && (t.2.1 != c.a2) && (t.2.2.1 == c.b13_3) && (t.2.2.2 != c.a4)) := by
    apply countP_mono; intro t ht; unfold inF13 inS4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.2, ht.1.1.1.1.2⟩, ht.2⟩, ht.1.1.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x == c.b13_1) (fun x => x != c.a2) (fun x => x == c.b13_3) (fun x => x != c.a4)
  rw [countP_range_eq, countP_range_ne, countP_range_eq, countP_range_ne, ite_eq_left ha2, ite_eq_left ha4] at hsep
  have hb1 : (if c.b13_1 < 3 then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.b13_3 < r then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.b13_1 < 3 then 1 else 0) * (q - 1) * (if c.b13_3 < r then 1 else 0) * (s - 1) <= (q - 1) * (s - 1) := by
    calc _ <= 1 * (q - 1) * 1 * (s - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hb1) hb3)
         _ = (q - 1) * (s - 1) := by simp
  omega

theorem card_F14_le (q r s : Nat) (c : Cover15) (ha2 : c.a2 < q) (ha3 : c.a3 < r) :
    countP (box4 3 q r s) (inF14 c) <= (q - 1) * (r - 1) := by
  have hle : countP (box4 3 q r s) (inF14 c) <=
      countP (box4 3 q r s) (fun t => (t.1 == c.b14_1) && (t.2.1 != c.a2) && (t.2.2.1 != c.a3) && (t.2.2.2 == c.b14_4)) := by
    apply countP_mono; intro t ht; unfold inF14 inS4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.2, ht.1.1.1.1.2⟩, ht.1.1.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x == c.b14_1) (fun x => x != c.a2) (fun x => x != c.a3) (fun x => x == c.b14_4)
  rw [countP_range_eq, countP_range_ne, countP_range_ne, countP_range_eq, ite_eq_left ha2, ite_eq_left ha3] at hsep
  have hb1 : (if c.b14_1 < 3 then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.b14_4 < s then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.b14_1 < 3 then 1 else 0) * (q - 1) * (r - 1) * (if c.b14_4 < s then 1 else 0) <= (q - 1) * (r - 1) := by
    calc _ <= 1 * (q - 1) * (r - 1) * 1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb1)) hb4
         _ = (q - 1) * (r - 1) := by simp
  omega

theorem card_F23_le (q r s : Nat) (c : Cover15) (ha1 : c.a1 < 3) (ha4 : c.a4 < s) :
    countP (box4 3 q r s) (inF23 c) <= 2 * (s - 1) := by
  have hle : countP (box4 3 q r s) (inF23 c) <=
      countP (box4 3 q r s) (fun t => (t.1 != c.a1) && (t.2.1 == c.b23_2) && (t.2.2.1 == c.b23_3) && (t.2.2.2 != c.a4)) := by
    apply countP_mono; intro t ht; unfold inF23 inS4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.1.1.1, ht.1.2⟩, ht.2⟩, ht.1.1.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x != c.a1) (fun x => x == c.b23_2) (fun x => x == c.b23_3) (fun x => x != c.a4)
  rw [countP_range_ne, countP_range_eq, countP_range_eq, countP_range_ne, ite_eq_left ha1, ite_eq_left ha4] at hsep
  change countP (box4 3 q r s) _ = 2 * (if c.b23_2 < q then 1 else 0) * (if c.b23_3 < r then 1 else 0) * (s - 1) at hsep
  have hb2 : (if c.b23_2 < q then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.b23_3 < r then 1 else 0) <= 1 := by split <;> omega
  have hp : 2 * (if c.b23_2 < q then 1 else 0) * (if c.b23_3 < r then 1 else 0) * (s - 1) <= 2 * (s - 1) := by
    calc _ <= 2 * 1 * 1 * (s - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb2) hb3)
         _ = 2 * (s - 1) := by simp
  omega

theorem card_F24_le (q r s : Nat) (c : Cover15) (ha1 : c.a1 < 3) (ha3 : c.a3 < r) :
    countP (box4 3 q r s) (inF24 c) <= 2 * (r - 1) := by
  have hle : countP (box4 3 q r s) (inF24 c) <=
      countP (box4 3 q r s) (fun t => (t.1 != c.a1) && (t.2.1 == c.b24_2) && (t.2.2.1 != c.a3) && (t.2.2.2 == c.b24_4)) := by
    apply countP_mono; intro t ht; unfold inF24 inS4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.1.1.1, ht.1.2⟩, ht.1.1.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x != c.a1) (fun x => x == c.b24_2) (fun x => x != c.a3) (fun x => x == c.b24_4)
  rw [countP_range_ne, countP_range_eq, countP_range_ne, countP_range_eq, ite_eq_left ha1, ite_eq_left ha3] at hsep
  change countP (box4 3 q r s) _ = 2 * (if c.b24_2 < q then 1 else 0) * (r - 1) * (if c.b24_4 < s then 1 else 0) at hsep
  have hb2 : (if c.b24_2 < q then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.b24_4 < s then 1 else 0) <= 1 := by split <;> omega
  have hp : 2 * (if c.b24_2 < q then 1 else 0) * (r - 1) * (if c.b24_4 < s then 1 else 0) <= 2 * (r - 1) := by
    calc _ <= 2 * 1 * (r - 1) * 1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb2)) hb4
         _ = 2 * (r - 1) := by simp
  omega

theorem card_F34_le (q r s : Nat) (c : Cover15) (ha1 : c.a1 < 3) (ha2 : c.a2 < q) :
    countP (box4 3 q r s) (inF34 c) <= 2 * (q - 1) := by
  have hle : countP (box4 3 q r s) (inF34 c) <=
      countP (box4 3 q r s) (fun t => (t.1 != c.a1) && (t.2.1 != c.a2) && (t.2.2.1 == c.b34_3) && (t.2.2.2 == c.b34_4)) := by
    apply countP_mono; intro t ht; unfold inF34 inS4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.1.1.1, ht.1.1.1.1.2⟩, ht.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x != c.a1) (fun x => x != c.a2) (fun x => x == c.b34_3) (fun x => x == c.b34_4)
  rw [countP_range_ne, countP_range_ne, countP_range_eq, countP_range_eq, ite_eq_left ha1, ite_eq_left ha2] at hsep
  change countP (box4 3 q r s) _ = 2 * (q - 1) * (if c.b34_3 < r then 1 else 0) * (if c.b34_4 < s then 1 else 0) at hsep
  have hb3 : (if c.b34_3 < r then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.b34_4 < s then 1 else 0) <= 1 := by split <;> omega
  have hp : 2 * (q - 1) * (if c.b34_3 < r then 1 else 0) * (if c.b34_4 < s then 1 else 0) <= 2 * (q - 1) := by
    calc _ <= 2 * (q - 1) * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb3) hb4
         _ = 2 * (q - 1) := by simp
  omega

theorem card_T123_le (q r s : Nat) (c : Cover15) (ha4 : c.a4 < s) :
    countP (box4 3 q r s) (inT123 c) <= s - 1 := by
  have hle : countP (box4 3 q r s) (inT123 c) <=
      countP (box4 3 q r s) (fun t => (t.1 == c.c123_1) && (t.2.1 == c.c123_2) && (t.2.2.1 == c.c123_3) && (t.2.2.2 != c.a4)) := by
    apply countP_mono; intro t ht; unfold inT123 inS4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.2, ht.1.2⟩, ht.2⟩, ht.1.1.1.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x == c.c123_1) (fun x => x == c.c123_2) (fun x => x == c.c123_3) (fun x => x != c.a4)
  rw [countP_range_eq, countP_range_eq, countP_range_eq, countP_range_ne, ite_eq_left ha4] at hsep
  have hb1 : (if c.c123_1 < 3 then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.c123_2 < q then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.c123_3 < r then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.c123_1 < 3 then 1 else 0) * (if c.c123_2 < q then 1 else 0) * (if c.c123_3 < r then 1 else 0) * (s - 1) <= s - 1 := by
    calc _ <= 1 * 1 * 1 * (s - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3)
         _ = s - 1 := by simp
  omega

theorem card_T124_le (q r s : Nat) (c : Cover15) (ha3 : c.a3 < r) :
    countP (box4 3 q r s) (inT124 c) <= r - 1 := by
  have hle : countP (box4 3 q r s) (inT124 c) <=
      countP (box4 3 q r s) (fun t => (t.1 == c.c124_1) && (t.2.1 == c.c124_2) && (t.2.2.1 != c.a3) && (t.2.2.2 == c.c124_4)) := by
    apply countP_mono; intro t ht; unfold inT124 inS4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.2, ht.1.2⟩, ht.1.1.1.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x == c.c124_1) (fun x => x == c.c124_2) (fun x => x != c.a3) (fun x => x == c.c124_4)
  rw [countP_range_eq, countP_range_eq, countP_range_ne, countP_range_eq, ite_eq_left ha3] at hsep
  have hb1 : (if c.c124_1 < 3 then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.c124_2 < q then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.c124_4 < s then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.c124_1 < 3 then 1 else 0) * (if c.c124_2 < q then 1 else 0) * (r - 1) * (if c.c124_4 < s then 1 else 0) <= r - 1 := by
    calc _ <= 1 * 1 * (r - 1) * 1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb1 hb2)) hb4
         _ = r - 1 := by simp
  omega

theorem card_T134_le (q r s : Nat) (c : Cover15) (ha2 : c.a2 < q) :
    countP (box4 3 q r s) (inT134 c) <= q - 1 := by
  have hle : countP (box4 3 q r s) (inT134 c) <=
      countP (box4 3 q r s) (fun t => (t.1 == c.c134_1) && (t.2.1 != c.a2) && (t.2.2.1 == c.c134_3) && (t.2.2.2 == c.c134_4)) := by
    apply countP_mono; intro t ht; unfold inT134 inS4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.2, ht.1.1.1.1.1.2⟩, ht.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x == c.c134_1) (fun x => x != c.a2) (fun x => x == c.c134_3) (fun x => x == c.c134_4)
  rw [countP_range_eq, countP_range_ne, countP_range_eq, countP_range_eq, ite_eq_left ha2] at hsep
  have hb1 : (if c.c134_1 < 3 then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.c134_3 < r then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.c134_4 < s then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.c134_1 < 3 then 1 else 0) * (q - 1) * (if c.c134_3 < r then 1 else 0) * (if c.c134_4 < s then 1 else 0) <= q - 1 := by
    calc _ <= 1 * (q - 1) * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hb1) hb3) hb4
         _ = q - 1 := by simp
  omega

theorem card_T234_le (q r s : Nat) (c : Cover15) (ha1 : c.a1 < 3) :
    countP (box4 3 q r s) (inT234 c) <= 2 := by
  have hle : countP (box4 3 q r s) (inT234 c) <=
      countP (box4 3 q r s) (fun t => (t.1 != c.a1) && (t.2.1 == c.c234_2) && (t.2.2.1 == c.c234_3) && (t.2.2.2 == c.c234_4)) := by
    apply countP_mono; intro t ht; unfold inT234 inS4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.1.1.1.1, ht.1.1.2⟩, ht.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x != c.a1) (fun x => x == c.c234_2) (fun x => x == c.c234_3) (fun x => x == c.c234_4)
  rw [countP_range_ne, countP_range_eq, countP_range_eq, countP_range_eq, ite_eq_left ha1] at hsep
  change countP (box4 3 q r s) _ = 2 * (if c.c234_2 < q then 1 else 0) * (if c.c234_3 < r then 1 else 0) * (if c.c234_4 < s then 1 else 0) at hsep
  have hb2 : (if c.c234_2 < q then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.c234_3 < r then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.c234_4 < s then 1 else 0) <= 1 := by split <;> omega
  have hp : 2 * (if c.c234_2 < q then 1 else 0) * (if c.c234_3 < r then 1 else 0) * (if c.c234_4 < s then 1 else 0) <= 2 := by
    calc _ <= 2 * 1 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb2) hb3) hb4
         _ = 2 := by simp
  omega

theorem card_P4_le (q r s : Nat) (c : Cover15) :
    countP (box4 3 q r s) (inP4 c) <= 1 := by
  have hle : countP (box4 3 q r s) (inP4 c) <=
      countP (box4 3 q r s) (fun t => (t.1 == c.d1) && (t.2.1 == c.d2) && (t.2.2.1 == c.d3) && (t.2.2.2 == c.d4)) := by
    apply countP_mono; intro t ht; unfold inP4 at ht; simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.1.2, ht.1.1.2⟩, ht.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep 3 q r s (fun x => x == c.d1) (fun x => x == c.d2) (fun x => x == c.d3) (fun x => x == c.d4)
  rw [countP_range_eq, countP_range_eq, countP_range_eq, countP_range_eq] at hsep
  have hb1 : (if c.d1 < 3 then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.d2 < q then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.d3 < r then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.d4 < s then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.d1 < 3 then 1 else 0) * (if c.d2 < q then 1 else 0) * (if c.d3 < r then 1 else 0) * (if c.d4 < s then 1 else 0) <= 1 := by
    calc _ <= 1 * 1 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3) hb4
         _ = 1 := by simp
  omega

theorem add_drop_le (u f1 f2 f3 f4 f5 f6 m1 m2 m3 m4 m5 m6 t : Nat)
    (hu : u <= f1 + f2 + f3 + f4 + f5 + f6)
    (c1 : f1 <= m1) (c2 : f2 <= m2) (c3 : f3 <= m3) (c4 : f4 <= m4) (c5 : f5 <= m5) (c6 : f6 <= m6)
    (hdrop : (f1 = 0 ∧ t <= m1) ∨ (f2 = 0 ∧ t <= m2) ∨ (f3 = 0 ∧ t <= m3) ∨
             (f4 = 0 ∧ t <= m4) ∨ (f5 = 0 ∧ t <= m5) ∨ (f6 = 0 ∧ t <= m6)) :
    u + t <= m1 + m2 + m3 + m4 + m5 + m6 := by
  rcases hdrop with ⟨z, hm⟩ | ⟨z, hm⟩ | ⟨z, hm⟩ | ⟨z, hm⟩ | ⟨z, hm⟩ | ⟨z, hm⟩ <;> omega

theorem add_excess_le (u ex f1 f2 f3 f4 f5 f6 m1 m2 m3 m4 m5 m6 t : Nat)
    (hu : u + ex = f1 + f2 + f3 + f4 + f5 + f6)
    (c1 : f1 <= m1) (c2 : f2 <= m2) (c3 : f3 <= m3) (c4 : f4 <= m4) (c5 : f5 <= m5) (c6 : f6 <= m6)
    (hex : t <= ex) :
    u + t <= m1 + m2 + m3 + m4 + m5 + m6 := by omega

-- Master bound on the 6 codim-2 flats: union + (q + 2) <= sum_max for ALL 5 <= q <= r <= s!
theorem anyPair_3qrs_le (q r s : Nat) (hq : 5 <= q) (hr : q <= r) (hs : r <= s)
    (c : Cover15) (ha1 : c.a1 < 3) (ha2 : c.a2 < q) (ha3 : c.a3 < r) (ha4 : c.a4 < s) :
    countP (box4 3 q r s) (inAnyPair c) + (q + 2) <=
    (r - 1) * (s - 1) + (q - 1) * (s - 1) + (q - 1) * (r - 1) +
    2 * (s - 1) + 2 * (r - 1) + 2 * (q - 1) := by
  have hu := pair_union_add_excess 3 q r s c
  have c12 := card_F12_le q r s c ha3 ha4
  have c13 := card_F13_le q r s c ha2 ha4
  have c14 := card_F14_le q r s c ha2 ha3
  have c23 := card_F23_le q r s c ha1 ha4
  have c24 := card_F24_le q r s c ha1 ha3
  have c34 := card_F34_le q r s c ha1 ha2
  have hge_rs : q + 2 <= (r - 1) * (s - 1) := by
    have := Nat.mul_le_mul (show 4 <= r - 1 by omega) (show q - 1 <= s - 1 by omega); omega
  have hge_qs : q + 2 <= (q - 1) * (s - 1) := by
    have := Nat.mul_le_mul (show q - 1 <= q - 1 by omega) (show 4 <= s - 1 by omega); omega
  have hge_qr : q + 2 <= (q - 1) * (r - 1) := by
    have := Nat.mul_le_mul (show q - 1 <= q - 1 by omega) (show 4 <= r - 1 by omega); omega
  have hge_2s : q + 2 <= 2 * (s - 1) := by omega
  have hge_2r : q + 2 <= 2 * (r - 1) := by omega
  have hge_2q : q + 2 <= 2 * (q - 1) := by omega
  have hu_le : countP (box4 3 q r s) (inAnyPair c) <=
      countP (box4 3 q r s) (inF12 c) + countP (box4 3 q r s) (inF13 c) +
      countP (box4 3 q r s) (inF14 c) + countP (box4 3 q r s) (inF23 c) +
      countP (box4 3 q r s) (inF24 c) + countP (box4 3 q r s) (inF34 c) := by
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hu)
  have mem_p : forall t, t ∈ box4 3 q r s -> t.1 < 3 ∧ t.2.1 < q ∧ t.2.2.1 < r ∧ t.2.2.2 < s :=
    fun t ht => (mem_box4_iff ..).mp ht
  have bad_f : forall (f : Pt4 -> Bool) (proj : Pt4 -> Nat) (v n a : Nat),
      (forall t, t ∈ box4 3 q r s -> f t = true -> proj t = v ∧ proj t < n ∧ proj t ≠ a) ->
      ¬(v < n ∧ v ≠ a) -> countP (box4 3 q r s) f = 0 := by
    intro f proj v n a hproj hbad
    apply countP_eq_zero_of_false
    intro t ht
    cases hf : f t
    · rfl
    · obtain ⟨e, hlt, hne⟩ := hproj t ht hf
      exact absurd ⟨e ▸ hlt, e ▸ hne⟩ hbad
  have h12 : ((c.b12_1 < 3 ∧ c.b12_1 ≠ c.a1) ∧ (c.b12_2 < q ∧ c.b12_2 ≠ c.a2)) ∨ countP (box4 3 q r s) (inF12 c) = 0 := by
    by_cases h1 : c.b12_1 < 3 ∧ c.b12_1 ≠ c.a1
    · by_cases h2 : c.b12_2 < q ∧ c.b12_2 ≠ c.a2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (bad_f _ (fun t => t.2.1) _ q _ (fun t ht hf => by
          have hm := mem_p t ht; unfold inF12 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
          exact ⟨hf.2, hm.2.1, hf.1.1.1.1.2⟩) h2)
    · exact Or.inr (bad_f _ (fun t => t.1) _ 3 _ (fun t ht hf => by
        have hm := mem_p t ht; unfold inF12 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
        exact ⟨hf.1.2, hm.1, hf.1.1.1.1.1⟩) h1)
  have h13 : ((c.b13_1 < 3 ∧ c.b13_1 ≠ c.a1) ∧ (c.b13_3 < r ∧ c.b13_3 ≠ c.a3)) ∨ countP (box4 3 q r s) (inF13 c) = 0 := by
    by_cases h1 : c.b13_1 < 3 ∧ c.b13_1 ≠ c.a1
    · by_cases h2 : c.b13_3 < r ∧ c.b13_3 ≠ c.a3
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (bad_f _ (fun t => t.2.2.1) _ r _ (fun t ht hf => by
          have hm := mem_p t ht; unfold inF13 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
          exact ⟨hf.2, hm.2.2.1, hf.1.1.1.2⟩) h2)
    · exact Or.inr (bad_f _ (fun t => t.1) _ 3 _ (fun t ht hf => by
        have hm := mem_p t ht; unfold inF13 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
        exact ⟨hf.1.2, hm.1, hf.1.1.1.1.1⟩) h1)
  have h14 : ((c.b14_1 < 3 ∧ c.b14_1 ≠ c.a1) ∧ (c.b14_4 < s ∧ c.b14_4 ≠ c.a4)) ∨ countP (box4 3 q r s) (inF14 c) = 0 := by
    by_cases h1 : c.b14_1 < 3 ∧ c.b14_1 ≠ c.a1
    · by_cases h2 : c.b14_4 < s ∧ c.b14_4 ≠ c.a4
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (bad_f _ (fun t => t.2.2.2) _ s _ (fun t ht hf => by
          have hm := mem_p t ht; unfold inF14 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
          exact ⟨hf.2, hm.2.2.2, hf.1.1.2⟩) h2)
    · exact Or.inr (bad_f _ (fun t => t.1) _ 3 _ (fun t ht hf => by
        have hm := mem_p t ht; unfold inF14 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
        exact ⟨hf.1.2, hm.1, hf.1.1.1.1.1⟩) h1)
  have h23 : ((c.b23_2 < q ∧ c.b23_2 ≠ c.a2) ∧ (c.b23_3 < r ∧ c.b23_3 ≠ c.a3)) ∨ countP (box4 3 q r s) (inF23 c) = 0 := by
    by_cases h1 : c.b23_2 < q ∧ c.b23_2 ≠ c.a2
    · by_cases h2 : c.b23_3 < r ∧ c.b23_3 ≠ c.a3
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (bad_f _ (fun t => t.2.2.1) _ r _ (fun t ht hf => by
          have hm := mem_p t ht; unfold inF23 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
          exact ⟨hf.2, hm.2.2.1, hf.1.1.1.2⟩) h2)
    · exact Or.inr (bad_f _ (fun t => t.2.1) _ q _ (fun t ht hf => by
        have hm := mem_p t ht; unfold inF23 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
        exact ⟨hf.1.2, hm.2.1, hf.1.1.1.1.2⟩) h1)
  have h24 : ((c.b24_2 < q ∧ c.b24_2 ≠ c.a2) ∧ (c.b24_4 < s ∧ c.b24_4 ≠ c.a4)) ∨ countP (box4 3 q r s) (inF24 c) = 0 := by
    by_cases h1 : c.b24_2 < q ∧ c.b24_2 ≠ c.a2
    · by_cases h2 : c.b24_4 < s ∧ c.b24_4 ≠ c.a4
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (bad_f _ (fun t => t.2.2.2) _ s _ (fun t ht hf => by
          have hm := mem_p t ht; unfold inF24 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
          exact ⟨hf.2, hm.2.2.2, hf.1.1.2⟩) h2)
    · exact Or.inr (bad_f _ (fun t => t.2.1) _ q _ (fun t ht hf => by
        have hm := mem_p t ht; unfold inF24 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
        exact ⟨hf.1.2, hm.2.1, hf.1.1.1.1.2⟩) h1)
  have h34 : ((c.b34_3 < r ∧ c.b34_3 ≠ c.a3) ∧ (c.b34_4 < s ∧ c.b34_4 ≠ c.a4)) ∨ countP (box4 3 q r s) (inF34 c) = 0 := by
    by_cases h1 : c.b34_3 < r ∧ c.b34_3 ≠ c.a3
    · by_cases h2 : c.b34_4 < s ∧ c.b34_4 ≠ c.a4
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (bad_f _ (fun t => t.2.2.2) _ s _ (fun t ht hf => by
          have hm := mem_p t ht; unfold inF34 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
          exact ⟨hf.2, hm.2.2.2, hf.1.1.2⟩) h2)
    · exact Or.inr (bad_f _ (fun t => t.2.2.1) _ r _ (fun t ht hf => by
        have hm := mem_p t ht; unfold inF34 inS4 at hf; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
        exact ⟨hf.1.2, hm.2.2.1, hf.1.1.1.2⟩) h1)
  rcases h12 with ⟨h12_1, h12_2⟩ | hz
  · rcases h13 with ⟨h13_1, h13_3⟩ | hz
    · rcases h14 with ⟨h14_1, h14_4⟩ | hz
      · rcases h23 with ⟨h23_2, h23_3⟩ | hz
        · rcases h24 with ⟨h24_2, h24_4⟩ | hz
          · rcases h34 with ⟨h34_3, h34_4⟩ | hz
            · exact add_excess_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu c12 c13 c14 c23 c24 c34
                (pair_excess_3qrs_ge q r s hq hr hs c ha1 ha2 ha3 ha4
                  h12_1 h12_2 h13_1 h13_3 h14_1 h14_4 h23_2 h23_3 h24_2 h24_4 h34_3 h34_4)
            · exact add_drop_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu_le c12 c13 c14 c23 c24 c34 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hz, hge_2q⟩)))))
          · exact add_drop_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu_le c12 c13 c14 c23 c24 c34 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, hge_2r⟩)))))
        · exact add_drop_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu_le c12 c13 c14 c23 c24 c34 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, hge_2s⟩))))
      · exact add_drop_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu_le c12 c13 c14 c23 c24 c34 (Or.inr (Or.inr (Or.inl ⟨hz, hge_qr⟩)))
    · exact add_drop_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu_le c12 c13 c14 c23 c24 c34 (Or.inr (Or.inl ⟨hz, hge_qs⟩))
  · exact add_drop_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu_le c12 c13 c14 c23 c24 c34 (Or.inl ⟨hz, hge_rs⟩)

-- Exact Nat identity for (3, q, r, s)
theorem id_3qrs (q r s : Nat) (hq : 5 <= q) (hr : q <= r) (hs : r <= s) :
    2 * (q - 1) * (r - 1) * (s - 1) + (q + 2) =
    (2 * q * r * s - 3 * (q * r + q * s + r * s) + 2 * q + r + s + 3) +
    ((r - 1) * (s - 1) + (q - 1) * (s - 1) + (q - 1) * (r - 1) +
     2 * (s - 1) + 2 * (r - 1) + 2 * (q - 1) +
     (s - 1) + (r - 1) + (q - 1) + 2 + 1) := by
  have hge : 3 * (q * r + q * s + r * s) <= 2 * q * r * s := by
    have m1 : 5 * (q * r) <= s * (q * r) := Nat.mul_le_mul_right _ (by omega)
    have m2 : 5 * (q * s) <= r * (q * s) := Nat.mul_le_mul_right _ (by omega)
    have m3 : 5 * (r * s) <= q * (r * s) := Nat.mul_le_mul_right _ (by omega)
    have e1 : s * (q * r) = q * r * s := by ac_rfl
    have e2 : r * (q * s) = q * r * s := by ac_rfl
    have e3 : q * (r * s) = q * r * s := by ac_rfl
    have e4 : 2 * q * r * s = 2 * (q * r * s) := by ac_rfl
    omega
  obtain ⟨b, rfl⟩ : exists b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨c, rfl⟩ : exists c, r = c + 1 := ⟨r - 1, by omega⟩
  obtain ⟨d, rfl⟩ : exists d, s = d + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e3 : (b + 1) * (c + 1) * (d + 1) = b * c * d + b * c + b * d + c * d + b + c + d + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  have e3' : 2 * (b + 1) * (c + 1) * (d + 1) = 2 * (b * c * d) + 2 * (b * c) + 2 * (b * d) + 2 * (c * d) + 2 * b + 2 * c + 2 * d + 2 := by
    have : 2 * (b + 1) * (c + 1) * (d + 1) = 2 * ((b + 1) * (c + 1) * (d + 1)) := by ac_rfl
    rw [this, e3]; simp only [Nat.mul_add, Nat.mul_one]
  have e2bcd : 2 * b * c * d = 2 * (b * c * d) := by ac_rfl
  have ebc : (b + 1) * (c + 1) = b * c + b + c + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  have ebd : (b + 1) * (d + 1) = b * d + b + d + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  have ecd : (c + 1) * (d + 1) = c * d + c + d + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  have e_sub : 3 * ((b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1)) <=
      2 * (b + 1) * (c + 1) * (d + 1) := by
    have : 2 * (b + 1) * (c + 1) * (d + 1) = 2 * ((b + 1) * (c + 1) * (d + 1)) := by ac_rfl
    omega
  omega

-- MAIN LOWER BOUND for ALL 5 <= q <= r <= s
theorem erdos7_3qrs_lower (q r s : Nat) (hq : 5 <= q) (hr : q <= r) (hs : r <= s)
    (c : Cover15) (ha1 : c.a1 < 3) (ha2 : c.a2 < q) (ha3 : c.a3 < r) (ha4 : c.a4 < s) :
    2 * q * r * s - 3 * (q * r + q * s + r * s) + 2 * q + r + s + 3 <=
    uncovered4 3 q r s c := by
  have hsum := uncov4_add_eq_S4 3 q r s c
  rw [card_S4 q r s c ha1 ha2 ha3 ha4] at hsum
  have hpair := anyPair_3qrs_le q r s hq hr hs c ha1 ha2 ha3 ha4
  have hu0 := countP_or_le (box4 3 q r s) (inAnyPair c) (inAnyRest c)
  have hu1 := countP_or_le (box4 3 q r s) (fun t => inT123 c t || inT124 c t || inT134 c t || inT234 c t) (inP4 c)
  have hu2 := countP_or_le (box4 3 q r s) (fun t => inT123 c t || inT124 c t || inT134 c t) (inT234 c)
  have hu3 := countP_or_le (box4 3 q r s) (fun t => inT123 c t || inT124 c t) (inT134 c)
  have hu4 := countP_or_le (box4 3 q r s) (inT123 c) (inT124 c)
  have ct123 := card_T123_le q r s c ha4
  have ct124 := card_T124_le q r s c ha3
  have ct134 := card_T134_le q r s c ha2
  have ct234 := card_T234_le q r s c ha1
  have cp := card_P4_le q r s c
  have hrest : countP (box4 3 q r s) (inAnyRest c) <= (s - 1) + (r - 1) + (q - 1) + 2 + 1 := by
    unfold inAnyRest; omega
  have hall : countP (box4 3 q r s) (inAny11 c) + (q + 2) <=
      (r - 1) * (s - 1) + (q - 1) * (s - 1) + (q - 1) * (r - 1) +
      2 * (s - 1) + 2 * (r - 1) + 2 * (q - 1) +
      (s - 1) + (r - 1) + (q - 1) + 2 + 1 := by
    unfold inAny11; omega
  have hid := id_3qrs q r s hq hr hs
  omega

-- Explicit universal optimal witness for ALL 5 <= q <= r <= s
-- (uses {0,1,2} on x1, {0..3} on x2,x3, {0..4} on x4!)
def optCover3qrs : Cover15 :=
  { a1 := 0, a2 := 0, a3 := 0, a4 := 0
    b12_1 := 2, b12_2 := 1
    b13_1 := 1, b13_3 := 1
    b14_1 := 1, b14_4 := 1
    b23_2 := 2, b23_3 := 2
    b24_2 := 3, b24_4 := 2
    b34_3 := 3, b34_4 := 3
    c123_1 := 2, c123_2 := 2, c123_3 := 1
    c124_1 := 2, c124_2 := 3, c124_4 := 1
    c134_1 := 1, c134_3 := 3, c134_4 := 4
    c234_2 := 2, c234_3 := 3, c234_4 := 2
    d1 := 1, d2 := 1, d3 := 2, d4 := 2 }

theorem erdos7_3qrs_upper (q r s : Nat) (hq : 5 <= q) (hr : q <= r) (hs : r <= s) :
    uncovered4 3 q r s optCover3qrs =
    2 * q * r * s - 3 * (q * r + q * s + r * s) + 2 * q + r + s + 3 := by
  have hsum := uncov4_add_eq_S4 3 q r s optCover3qrs
  rw [card_S4 q r s optCover3qrs (by simp [optCover3qrs]) (by simp [optCover3qrs]; omega)
        (by simp [optCover3qrs]; omega) (by simp [optCover3qrs]; omega)] at hsum
  -- Exact size of each of the 6 pairs
  have c12 : countP (box4 3 q r s) (inF12 optCover3qrs) = (r - 1) * (s - 1) := by
    have heq : inF12 optCover3qrs = fun t => (t.1 == 2) && (t.2.1 == 1) && (t.2.2.1 != 0) && (t.2.2.2 != 0) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF12 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x == 2) (fun x => x == 1) (fun x => x != 0) (fun x => x != 0),
        countP_range_eq, countP_range_eq, countP_range_ne, countP_range_ne,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; simp
  have c13 : countP (box4 3 q r s) (inF13 optCover3qrs) = (q - 1) * (s - 1) := by
    have heq : inF13 optCover3qrs = fun t => (t.1 == 1) && (t.2.1 != 0) && (t.2.2.1 == 1) && (t.2.2.2 != 0) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF13 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x == 1) (fun x => x != 0) (fun x => x == 1) (fun x => x != 0),
        countP_range_eq, countP_range_ne, countP_range_eq, countP_range_ne,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; simp
  have c14 : countP (box4 3 q r s) (inF14 optCover3qrs) = (q - 1) * (r - 1) := by
    have heq : inF14 optCover3qrs = fun t => (t.1 == 1) && (t.2.1 != 0) && (t.2.2.1 != 0) && (t.2.2.2 == 1) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF14 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x == 1) (fun x => x != 0) (fun x => x != 0) (fun x => x == 1),
        countP_range_eq, countP_range_ne, countP_range_ne, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; simp
  have c23 : countP (box4 3 q r s) (inF23 optCover3qrs) = 2 * (s - 1) := by
    have heq : inF23 optCover3qrs = fun t => (t.1 != 0) && (t.2.1 == 2) && (t.2.2.1 == 2) && (t.2.2.2 != 0) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF23 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x != 0) (fun x => x == 2) (fun x => x == 2) (fun x => x != 0),
        countP_range_ne, countP_range_eq, countP_range_eq, countP_range_ne,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  have c24 : countP (box4 3 q r s) (inF24 optCover3qrs) = 2 * (r - 1) := by
    have heq : inF24 optCover3qrs = fun t => (t.1 != 0) && (t.2.1 == 3) && (t.2.2.1 != 0) && (t.2.2.2 == 2) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF24 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x != 0) (fun x => x == 3) (fun x => x != 0) (fun x => x == 2),
        countP_range_ne, countP_range_eq, countP_range_ne, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; simp
  have c34 : countP (box4 3 q r s) (inF34 optCover3qrs) = 2 * (q - 1) := by
    have heq : inF34 optCover3qrs = fun t => (t.1 != 0) && (t.2.1 != 0) && (t.2.2.1 == 3) && (t.2.2.2 == 3) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF34 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro _ _; simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x != 0) (fun x => x != 0) (fun x => x == 3) (fun x => x == 3),
        countP_range_ne, countP_range_ne, countP_range_eq, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; simp
  have ct123 : countP (box4 3 q r s) (inT123 optCover3qrs) = s - 1 := by
    have heq : inT123 optCover3qrs = fun t => (t.1 == 2) && (t.2.1 == 2) && (t.2.2.1 == 1) && (t.2.2.2 != 0) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inT123 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x == 2) (fun x => x == 2) (fun x => x == 1) (fun x => x != 0),
        countP_range_eq, countP_range_eq, countP_range_eq, countP_range_ne,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; simp
  have ct124 : countP (box4 3 q r s) (inT124 optCover3qrs) = r - 1 := by
    have heq : inT124 optCover3qrs = fun t => (t.1 == 2) && (t.2.1 == 3) && (t.2.2.1 != 0) && (t.2.2.2 == 1) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inT124 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x == 2) (fun x => x == 3) (fun x => x != 0) (fun x => x == 1),
        countP_range_eq, countP_range_eq, countP_range_ne, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; simp
  have ct134 : countP (box4 3 q r s) (inT134 optCover3qrs) = q - 1 := by
    have heq : inT134 optCover3qrs = fun t => (t.1 == 1) && (t.2.1 != 0) && (t.2.2.1 == 3) && (t.2.2.2 == 4) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inT134 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro _ _; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x == 1) (fun x => x != 0) (fun x => x == 3) (fun x => x == 4),
        countP_range_eq, countP_range_ne, countP_range_eq, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; simp
  have ct234 : countP (box4 3 q r s) (inT234 optCover3qrs) = 2 := by
    have heq : inT234 optCover3qrs = fun t => (t.1 != 0) && (t.2.1 == 2) && (t.2.2.1 == 3) && (t.2.2.2 == 2) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inT234 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro _ _ _; simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x != 0) (fun x => x == 2) (fun x => x == 3) (fun x => x == 2),
        countP_range_ne, countP_range_eq, countP_range_eq, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  have cp : countP (box4 3 q r s) (inP4 optCover3qrs) = 1 := by
    have heq : inP4 optCover3qrs = fun t => (t.1 == 1) && (t.2.1 == 1) && (t.2.2.1 == 2) && (t.2.2.2 == 2) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inP4 inS4 optCover3qrs; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro _ _ _ _; simp_all
    rw [heq, countP_box4_sep 3 q r s (fun x => x == 1) (fun x => x == 1) (fun x => x == 2) (fun x => x == 2),
        countP_range_eq, countP_range_eq, countP_range_eq, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  -- Exact excess = q + 2: line L = {(1,y,1,1) : y != 0} (q-1) + q1=(2,1,3,3) + q2=(1,3,1,2) + q3=(1,2,2,1)
  have hex_exact : sumNat (box4 3 q r s) (pairExcess optCover3qrs) = q + 2 := by
    let inL : Pt4 -> Bool := fun t => (t.1 == 1) && (t.2.1 != 0) && (t.2.2.1 == 1) && (t.2.2.2 == 1)
    let q1 : Pt4 := (2, 1, 3, 3)
    let q2 : Pt4 := (1, 3, 1, 2)
    let q3 : Pt4 := (1, 2, 2, 1)
    have hpt : forall t, pairExcess optCover3qrs t =
        (if inL t then 1 else 0) + (if t == q1 then 1 else 0) + (if t == q2 then 1 else 0) + (if t == q3 then 1 else 0) := by
      intro ⟨x1, x2, x3, x4⟩
      unfold pairExcess pairDeg inAnyPair inF12 inF13 inF14 inF23 inF24 inF34 inS4 optCover3qrs
      simp only [inL, q1, q2, q3, Prod.mk.injEq, beq_iff_eq]
      by_cases hx0 : x1 = 0 ∨ x2 = 0 ∨ x3 = 0 ∨ x4 = 0
      · rcases hx0 with rfl | rfl | rfl | rfl <;> simp
      · have hnz1 : x1 ≠ 0 := by omega
        have hnz2 : x2 ≠ 0 := by omega
        have hnz3 : x3 ≠ 0 := by omega
        have hnz4 : x4 ≠ 0 := by omega
        have hb1 : (x1 != 0) = true := by simp [bne_iff_ne, hnz1]
        have hb2 : (x2 != 0) = true := by simp [bne_iff_ne, hnz2]
        have hb3 : (x3 != 0) = true := by simp [bne_iff_ne, hnz3]
        have hb4 : (x4 != 0) = true := by simp [bne_iff_ne, hnz4]
        simp only [hb1, hb2, hb3, hb4, Bool.true_and, Bool.and_true]
        by_cases h12 : x1 = 2 ∧ x2 = 1
        · rcases h12 with ⟨rfl, rfl⟩
          by_cases h34 : x3 = 3 ∧ x4 = 3
          · rcases h34 with ⟨rfl, rfl⟩; decide
          · simp [h34]
        · by_cases h13 : x1 = 1 ∧ x3 = 1
          · rcases h13 with ⟨rfl, rfl⟩
            by_cases h14 : x4 = 1
            · subst h14; simp
            · by_cases h24 : x2 = 3 ∧ x4 = 2
              · rcases h24 with ⟨rfl, rfl⟩; decide
              · simp [h14, h24]
          · by_cases h14 : x1 = 1 ∧ x4 = 1
            · rcases h14 with ⟨rfl, rfl⟩
              by_cases h23 : x2 = 2 ∧ x3 = 2
              · rcases h23 with ⟨rfl, rfl⟩; decide
              · simp [h23]
            · by_cases h23 : x2 = 2 ∧ x3 = 2
              · rcases h23 with ⟨rfl, rfl⟩; simp [h14]
              · by_cases h24 : x2 = 3 ∧ x4 = 2
                · rcases h24 with ⟨rfl, rfl⟩; simp [h13]
                · by_cases h34 : x3 = 3 ∧ x4 = 3
                  · rcases h34 with ⟨rfl, rfl⟩; simp [h12]
                  · have nl : ¬(x1 = 1 ∧ x3 = 1 ∧ x4 = 1) := fun h => h13 ⟨h.1, h.2.1⟩
                    have nq2 : ¬(x1 = 1 ∧ x2 = 3 ∧ x3 = 1 ∧ x4 = 2) := fun h => h13 ⟨h.1, h.2.2.1⟩
                    have nq3 : ¬(x1 = 1 ∧ x2 = 2 ∧ x3 = 2 ∧ x4 = 1) := fun h => h14 ⟨h.1, h.2.2.2⟩
                    simp [h12, h13, h14, h23, h24, h34, nq2, nq3]
    have hcongr : sumNat (box4 3 q r s) (pairExcess optCover3qrs) =
        countP (box4 3 q r s) inL +
        countP (box4 3 q r s) (fun t => t == q1) +
        countP (box4 3 q r s) (fun t => t == q2) +
        countP (box4 3 q r s) (fun t => t == q3) := by
      have h1' : sumNat (box4 3 q r s) (pairExcess optCover3qrs) =
          sumNat (box4 3 q r s) (fun t => (if inL t then 1 else 0) + (if t == q1 then 1 else 0) + (if t == q2 then 1 else 0) + (if t == q3 then 1 else 0)) := by
        induction (box4 3 q r s) with | nil => rfl | cons x xs ih => simp only [sumNat, hpt x, ih]
      rw [h1', sumNat_add, sumNat_add, sumNat_add, sumNat_ind, sumNat_ind, sumNat_ind, sumNat_ind]
    have hLcnt : countP (box4 3 q r s) inL = q - 1 := by
      rw [countP_box4_sep 3 q r s (fun x => x == 1) (fun x => x != 0) (fun x => x == 1) (fun x => x == 1),
          countP_range_eq, countP_range_ne, countP_range_eq, countP_range_eq,
          ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; simp
    have hcnt : forall a b c d : Nat, a < 3 -> b < q -> c < r -> d < s ->
        countP (box4 3 q r s) (fun t => t == (a, b, c, d)) = 1 := by
      intro a b c d ha hb hc hd
      have heq : (fun t : Pt4 => t == (a, b, c, d)) = fun t => (t.1 == a) && (t.2.1 == b) && (t.2.2.1 == c) && (t.2.2.2 == d) := by
        funext ⟨x1, x2, x3, x4⟩; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, Prod.mk.injEq, and_assoc]
      rw [heq, countP_box4_sep 3 q r s (fun x => x == a) (fun x => x == b) (fun x => x == c) (fun x => x == d),
          countP_range_eq, countP_range_eq, countP_range_eq, countP_range_eq,
          ite_eq_left ha, ite_eq_left hb, ite_eq_left hc, ite_eq_left hd]
    rw [hcongr, hLcnt, hcnt 2 1 3 3 (by omega) (by omega) (by omega) (by omega),
        hcnt 1 3 1 2 (by omega) (by omega) (by omega) (by omega),
        hcnt 1 2 2 1 (by omega) (by omega) (by omega) (by omega)]
    omega
  have hpair_eq : countP (box4 3 q r s) (inAnyPair optCover3qrs) + (q + 2) =
      (r - 1) * (s - 1) + (q - 1) * (s - 1) + (q - 1) * (r - 1) +
      2 * (s - 1) + 2 * (r - 1) + 2 * (q - 1) := by
    have hu := pair_union_add_excess 3 q r s optCover3qrs; omega
  have hd_pair_rest : forall t, t ∈ box4 3 q r s -> inAnyPair optCover3qrs t = true -> inAnyRest optCover3qrs t = false := by
    intro ⟨x1, x2, x3, x4⟩ _ hp
    unfold inAnyPair inAnyRest inF12 inF13 inF14 inF23 inF24 inF34 inT123 inT124 inT134 inT234 inP4 inS4 optCover3qrs at *
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with (((((h|h)|h)|h)|h)|h) <;> simp_all
  have hd_t123_124 : forall t, t ∈ box4 3 q r s -> inT123 optCover3qrs t = true -> inT124 optCover3qrs t = false := by
    intro t _ ht; unfold inT123 inT124 inS4 optCover3qrs at *; simp only [Bool.and_eq_true, beq_iff_eq] at ht; simp [ht.1.2]
  have hd_12_134 : forall t, t ∈ box4 3 q r s -> (inT123 optCover3qrs t || inT124 optCover3qrs t) = true -> inT134 optCover3qrs t = false := by
    intro t _ ht; simp only [Bool.or_eq_true] at ht
    rcases ht with h | h
    · unfold inT123 inS4 optCover3qrs at h; unfold inT134 inS4 optCover3qrs; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.1.2]
    · unfold inT124 inS4 optCover3qrs at h; unfold inT134 inS4 optCover3qrs; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.1.2]
  have hd_123_234 : forall t, t ∈ box4 3 q r s -> (inT123 optCover3qrs t || inT124 optCover3qrs t || inT134 optCover3qrs t) = true -> inT234 optCover3qrs t = false := by
    intro t _ ht; simp only [Bool.or_eq_true] at ht
    rcases ht with ((h | h) | h)
    · unfold inT123 inS4 optCover3qrs at h; unfold inT234 inS4 optCover3qrs; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.2]
    · unfold inT124 inS4 optCover3qrs at h; unfold inT234 inS4 optCover3qrs; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.2]
    · unfold inT134 inS4 optCover3qrs at h; unfold inT234 inS4 optCover3qrs; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.2]
  have hd_all_P : forall t, t ∈ box4 3 q r s -> (inT123 optCover3qrs t || inT124 optCover3qrs t || inT134 optCover3qrs t || inT234 optCover3qrs t) = true -> inP4 optCover3qrs t = false := by
    intro t _ ht; simp only [Bool.or_eq_true] at ht
    rcases ht with (((h | h) | h) | h)
    · unfold inT123 inS4 optCover3qrs at h; unfold inP4 inS4 optCover3qrs; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.1.2]
    · unfold inT124 inS4 optCover3qrs at h; unfold inP4 inS4 optCover3qrs; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.1.2]
    · unfold inT134 inS4 optCover3qrs at h; unfold inP4 inS4 optCover3qrs; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.2]
    · unfold inT234 inS4 optCover3qrs at h; unfold inP4 inS4 optCover3qrs; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.1.2]
  have hrest_eq : countP (box4 3 q r s) (inAnyRest optCover3qrs) = (s - 1) + (r - 1) + (q - 1) + 2 + 1 := by
    unfold inAnyRest
    rw [countP_or_disjoint _ _ _ hd_all_P, countP_or_disjoint _ _ _ hd_123_234,
        countP_or_disjoint _ _ _ hd_12_134, countP_or_disjoint _ _ _ hd_t123_124,
        ct123, ct124, ct134, ct234, cp]
  have hall_eq : countP (box4 3 q r s) (inAny11 optCover3qrs) + (q + 2) =
      (r - 1) * (s - 1) + (q - 1) * (s - 1) + (q - 1) * (r - 1) +
      2 * (s - 1) + 2 * (r - 1) + 2 * (q - 1) +
      (s - 1) + (r - 1) + (q - 1) + 2 + 1 := by
    unfold inAny11; rw [countP_or_disjoint _ _ _ hd_pair_rest]; omega
  have hid := id_3qrs q r s hq hr hs
  omega

theorem erdos7_3qrs_exact_4d (q r s : Nat) (hq : 5 <= q) (hr : q <= r) (hs : r <= s) :
    (forall c : Cover15, c.a1 < 3 -> c.a2 < q -> c.a3 < r -> c.a4 < s ->
      2 * q * r * s - 3 * (q * r + q * s + r * s) + 2 * q + r + s + 3 <=
      uncovered4 3 q r s c)
    ∧ uncovered4 3 q r s optCover3qrs =
      2 * q * r * s - 3 * (q * r + q * s + r * s) + 2 * q + r + s + 3 :=
  ⟨fun c ha1 ha2 ha3 ha4 => erdos7_3qrs_lower q r s hq hr hs c ha1 ha2 ha3 ha4,
   erdos7_3qrs_upper q r s hq hr hs⟩

#print axioms erdos7_3qrs_lower
#print axioms erdos7_3qrs_upper
#print axioms erdos7_3qrs_exact_4d

end Erdos7_3qrs
