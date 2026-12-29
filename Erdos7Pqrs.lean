-- Unconditional proof of the exact four-prime formula for Erdos Problem #7:
--   u(p1 * p2 * p3 * p4) =
--     p1*p2*p3*p4 - (p1*p2*p3 + p1*p2*p4 + p1*p3*p4 + p2*p3*p4) + (p1+p2+p3+p4) + 1
-- for all pairwise coprime integers p1, p2, p3, p4 >= 4 (in particular, for all
-- distinct primes 5 <= p1 < p2 < p3 < p4).
--
-- Self-contained core Lean 4 (v4.37.1), zero Mathlib, zero sorry, zero native_decide.
-- Standard axioms only (checked via #print axioms at the end).
-- Author: @staccoverflow

namespace Erdos7Pqrs

def countP {α : Type} (l : List α) (pred : α -> Bool) : Nat :=
  match l with
  | [] => 0
  | x :: xs => (if pred x then 1 else 0) + countP xs pred

def sumNat {α : Type} (l : List α) (f : α -> Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumNat xs f

theorem sumNat_ge_of_mem {α : Type} (l : List α) (f : α -> Nat) {a : α} (ha : a ∈ l) :
    f a <= sumNat l f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [sumNat]
    cases List.mem_cons.mp ha with
    | inl heq => subst heq; omega
    | inr hmem =>
      have := ih hmem
      omega

theorem sumNat_ge_two_mem {α : Type} [DecidableEq α] (l : List α) (f : α -> Nat)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    f a + f b <= sumNat l f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [sumNat]
    cases List.mem_cons.mp ha with
    | inl hax =>
      subst hax
      cases List.mem_cons.mp hb with
      | inl hbx => exact absurd hbx.symm hab
      | inr hbxs =>
        have := sumNat_ge_of_mem xs f hbxs
        omega
    | inr haxs =>
      cases List.mem_cons.mp hb with
      | inl hbx =>
        subst hbx
        have := sumNat_ge_of_mem xs f haxs
        omega
      | inr hbxs =>
        have := ih haxs hbxs
        omega

theorem sumNat_ge_three_mem {α : Type} [DecidableEq α] (l : List α) (f : α -> Nat)
    {a b c : α} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c <= sumNat l f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [sumNat]
    cases List.mem_cons.mp ha with
    | inl hax =>
      subst hax
      have hbxs : b ∈ xs := (List.mem_cons.mp hb).resolve_left hab.symm
      have hcxs : c ∈ xs := (List.mem_cons.mp hc).resolve_left hac.symm
      have := sumNat_ge_two_mem xs f hbxs hcxs hbc
      omega
    | inr haxs =>
      cases List.mem_cons.mp hb with
      | inl hbx =>
        subst hbx
        have hcxs : c ∈ xs := (List.mem_cons.mp hc).resolve_left hbc.symm
        have := sumNat_ge_two_mem xs f haxs hcxs hac
        omega
      | inr hbxs =>
        cases List.mem_cons.mp hc with
        | inl hcx =>
          subst hcx
          have := sumNat_ge_two_mem xs f haxs hbxs hab
          omega
        | inr hcxs =>
          have := ih haxs hbxs hcxs
          omega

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

theorem countP_range_const_true (n : Nat) :
    countP (List.range n) (fun _ => true) = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.range_succ, countP_append, ih]; simp [countP]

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
    intro x1 x2 x3
    rw [countP_map]; simp only; rw [countP_and_const_left]
    cases (f1 x1 && f2 x2 && f3 x3) <;> simp
  have h2 : forall x1 x2 : Nat,
      countP ((List.range p3).flatMap fun x3 => (List.range p4).map fun x4 => (x1, x2, x3, x4))
        (fun t => f1 t.1 && f2 t.2.1 && f3 t.2.2.1 && f4 t.2.2.2) =
      (if f1 x1 && f2 x2 then 1 else 0) * (countP (List.range p3) f3 * countP (List.range p4) f4) := by
    intro x1 x2
    rw [countP_flatMap]; simp only [h3]; rw [foldr_add_mul]
    have hm : (List.range p3).foldr (fun x3 acc => (if f1 x1 && f2 x2 && f3 x3 then 1 else 0) + acc) 0 =
        countP (List.range p3) (fun x3 => f1 x1 && f2 x2 && f3 x3) := by
      generalize List.range p3 = ys
      induction ys with
      | nil => rfl
      | cons a as ih => simp only [List.foldr_cons, countP, ih]
    rw [hm, countP_and_const_left]
    cases (f1 x1 && f2 x2) <;> simp
  have h1 : forall x1 : Nat,
      countP ((List.range p2).flatMap fun x2 => (List.range p3).flatMap fun x3 => (List.range p4).map fun x4 => (x1, x2, x3, x4))
        (fun t => f1 t.1 && f2 t.2.1 && f3 t.2.2.1 && f4 t.2.2.2) =
      (if f1 x1 then 1 else 0) * (countP (List.range p2) f2 * (countP (List.range p3) f3 * countP (List.range p4) f4)) := by
    intro x1
    rw [countP_flatMap]; simp only [h2]; rw [foldr_add_mul]
    have hm : (List.range p2).foldr (fun x2 acc => (if f1 x1 && f2 x2 then 1 else 0) + acc) 0 =
        countP (List.range p2) (fun x2 => f1 x1 && f2 x2) := by
      generalize List.range p2 = ys
      induction ys with
      | nil => rfl
      | cons a as ih => simp only [List.foldr_cons, countP, ih]
    rw [hm, countP_and_const_left]
    cases f1 x1 <;> simp
  simp only [h1]; rw [foldr_add_mul]
  have hm : (List.range p1).foldr (fun x1 acc => (if f1 x1 then 1 else 0) + acc) 0 =
      countP (List.range p1) f1 := by
    generalize List.range p1 = ys
    induction ys with
    | nil => rfl
    | cons a as ih => simp only [List.foldr_cons, countP, ih]
  rw [hm]
  ac_rfl

-- 15 nontrivial divisors of p1*p2*p3*p4 in 4D CRT coordinates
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

def inAny11 (c : Cover15) (t : Pt4) : Bool :=
  inAnyPair c t || inAnyRest c t

def covered15 (c : Cover15) (t : Pt4) : Bool :=
  !inS4 c t || inAny11 c t

def uncovered4 (p1 p2 p3 p4 : Nat) (c : Cover15) : Nat :=
  countP (box4 p1 p2 p3 p4) (fun t => !covered15 c t)

theorem uncov4_add_eq_S4 (p1 p2 p3 p4 : Nat) (c : Cover15) :
    uncovered4 p1 p2 p3 p4 c + countP (box4 p1 p2 p3 p4) (inAny11 c) =
    countP (box4 p1 p2 p3 p4) (inS4 c) := by
  have hdisj : forall t, t ∈ box4 p1 p2 p3 p4 -> (!covered15 c t) = true -> inAny11 c t = false := by
    intro t _ ht
    unfold covered15 at ht
    cases h1 : inS4 c t <;> cases h2 : inAny11 c t <;> simp_all
  have heq : (fun t => (!covered15 c t) || inAny11 c t) = inS4 c := by
    funext t
    unfold covered15
    cases hs : inS4 c t
    · unfold inAny11 inAnyPair inAnyRest
      simp [inF12, inF13, inF14, inF23, inF24, inF34, inT123, inT124, inT134, inT234, inP4, hs]
    · cases ha : inAny11 c t <;> simp
  have h1 := countP_or_disjoint (box4 p1 p2 p3 p4) (fun t => !covered15 c t) (inAny11 c) hdisj
  rw [heq] at h1
  unfold uncovered4
  omega

theorem card_S4 (p1 p2 p3 p4 : Nat) (c : Cover15)
    (h1 : c.a1 < p1) (h2 : c.a2 < p2) (h3 : c.a3 < p3) (h4 : c.a4 < p4) :
    countP (box4 p1 p2 p3 p4) (inS4 c) = (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
  have h := countP_box4_sep p1 p2 p3 p4 (fun x => x != c.a1) (fun x => x != c.a2) (fun x => x != c.a3) (fun x => x != c.a4)
  rw [countP_range_ne, countP_range_ne, countP_range_ne, countP_range_ne,
      ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4] at h
  exact h

-- Exact upper bound on each codim-2 flat inside S4
theorem card_F12_le (p1 p2 p3 p4 : Nat) (c : Cover15) (h3 : c.a3 < p3) (h4 : c.a4 < p4) :
    countP (box4 p1 p2 p3 p4) (inF12 c) <= (p3 - 1) * (p4 - 1) := by
  have hle : countP (box4 p1 p2 p3 p4) (inF12 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 == c.b12_1) && (t.2.1 == c.b12_2) && (t.2.2.1 != c.a3) && (t.2.2.2 != c.a4)) := by
    apply countP_mono; intro t ht; unfold inF12 inS4 at ht
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.2, ht.2⟩, ht.1.1.1.2⟩, ht.1.1.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x == c.b12_1) (fun x => x == c.b12_2) (fun x => x != c.a3) (fun x => x != c.a4)
  rw [countP_range_eq, countP_range_eq, countP_range_ne, countP_range_ne, ite_eq_left h3, ite_eq_left h4] at hsep
  have hb1 : (if c.b12_1 < p1 then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.b12_2 < p2 then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.b12_1 < p1 then 1 else 0) * (if c.b12_2 < p2 then 1 else 0) * (p3 - 1) * (p4 - 1) <= (p3 - 1) * (p4 - 1) := by
    calc _ <= 1 * 1 * (p3 - 1) * (p4 - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb1 hb2))
         _ = (p3 - 1) * (p4 - 1) := by simp
  omega

theorem card_F12_zero (p1 p2 p3 p4 : Nat) (c : Cover15)
    (hbad : c.b12_1 = c.a1 ∨ c.b12_2 = c.a2 ∨ ¬(c.b12_1 < p1) ∨ ¬(c.b12_2 < p2)) :
    countP (box4 p1 p2 p3 p4) (inF12 c) = 0 := by
  have hzero : forall t, t ∈ box4 p1 p2 p3 p4 -> inF12 c t = false := by
    intro t ht
    obtain ⟨h1, h2, _, _⟩ := (mem_box4_iff p1 p2 p3 p4 t.1 t.2.1 t.2.2.1 t.2.2.2).mp ht
    unfold inF12 inS4
    cases hf1 : (t.1 == c.b12_1)
    · simp
    · cases hf2 : (t.2.1 == c.b12_2)
      · simp
      · have e1 : t.1 = c.b12_1 := eq_of_beq hf1
        have e2 : t.2.1 = c.b12_2 := eq_of_beq hf2
        rcases hbad with e | e | e | e
        · simp [e1, e]
        · simp [e2, e]
        · exact absurd (e1 ▸ h1) e
        · exact absurd (e2 ▸ h2) e
  suffices h : forall l : List Pt4, (forall t, t ∈ l -> inF12 c t = false) -> countP l (inF12 c) = 0 from h _ hzero
  intro l hl
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [countP, hl x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy))

-- Helper: prove countP = 0 from pointwise false on box4
theorem countP_eq_zero_of_false {α : Type} (l : List α) (f : α -> Bool)
    (h : forall x, x ∈ l -> f x = false) : countP l f = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [countP, h x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem card_F13_le (p1 p2 p3 p4 : Nat) (c : Cover15) (h2 : c.a2 < p2) (h4 : c.a4 < p4) :
    countP (box4 p1 p2 p3 p4) (inF13 c) <= (p2 - 1) * (p4 - 1) := by
  have hle : countP (box4 p1 p2 p3 p4) (inF13 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 == c.b13_1) && (t.2.1 != c.a2) && (t.2.2.1 == c.b13_3) && (t.2.2.2 != c.a4)) := by
    apply countP_mono; intro t ht; unfold inF13 inS4 at ht
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.2, ht.1.1.1.1.2⟩, ht.2⟩, ht.1.1.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x == c.b13_1) (fun x => x != c.a2) (fun x => x == c.b13_3) (fun x => x != c.a4)
  rw [countP_range_eq, countP_range_ne, countP_range_eq, countP_range_ne, ite_eq_left h2, ite_eq_left h4] at hsep
  have hb1 : (if c.b13_1 < p1 then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.b13_3 < p3 then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.b13_1 < p1 then 1 else 0) * (p2 - 1) * (if c.b13_3 < p3 then 1 else 0) * (p4 - 1) <= (p2 - 1) * (p4 - 1) := by
    calc _ <= 1 * (p2 - 1) * 1 * (p4 - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hb1) hb3)
         _ = (p2 - 1) * (p4 - 1) := by simp
  omega

theorem card_F14_le (p1 p2 p3 p4 : Nat) (c : Cover15) (h2 : c.a2 < p2) (h3 : c.a3 < p3) :
    countP (box4 p1 p2 p3 p4) (inF14 c) <= (p2 - 1) * (p3 - 1) := by
  have hle : countP (box4 p1 p2 p3 p4) (inF14 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 == c.b14_1) && (t.2.1 != c.a2) && (t.2.2.1 != c.a3) && (t.2.2.2 == c.b14_4)) := by
    apply countP_mono; intro t ht; unfold inF14 inS4 at ht
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.2, ht.1.1.1.1.2⟩, ht.1.1.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x == c.b14_1) (fun x => x != c.a2) (fun x => x != c.a3) (fun x => x == c.b14_4)
  rw [countP_range_eq, countP_range_ne, countP_range_ne, countP_range_eq, ite_eq_left h2, ite_eq_left h3] at hsep
  have hb1 : (if c.b14_1 < p1 then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.b14_4 < p4 then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.b14_1 < p1 then 1 else 0) * (p2 - 1) * (p3 - 1) * (if c.b14_4 < p4 then 1 else 0) <= (p2 - 1) * (p3 - 1) := by
    calc _ <= 1 * (p2 - 1) * (p3 - 1) * 1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb1)) hb4
         _ = (p2 - 1) * (p3 - 1) := by simp
  omega

theorem card_F23_le (p1 p2 p3 p4 : Nat) (c : Cover15) (h1 : c.a1 < p1) (h4 : c.a4 < p4) :
    countP (box4 p1 p2 p3 p4) (inF23 c) <= (p1 - 1) * (p4 - 1) := by
  have hle : countP (box4 p1 p2 p3 p4) (inF23 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 != c.a1) && (t.2.1 == c.b23_2) && (t.2.2.1 == c.b23_3) && (t.2.2.2 != c.a4)) := by
    apply countP_mono; intro t ht; unfold inF23 inS4 at ht
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.1.1.1, ht.1.2⟩, ht.2⟩, ht.1.1.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x != c.a1) (fun x => x == c.b23_2) (fun x => x == c.b23_3) (fun x => x != c.a4)
  rw [countP_range_ne, countP_range_eq, countP_range_eq, countP_range_ne, ite_eq_left h1, ite_eq_left h4] at hsep
  have hb2 : (if c.b23_2 < p2 then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.b23_3 < p3 then 1 else 0) <= 1 := by split <;> omega
  have hp : (p1 - 1) * (if c.b23_2 < p2 then 1 else 0) * (if c.b23_3 < p3 then 1 else 0) * (p4 - 1) <= (p1 - 1) * (p4 - 1) := by
    calc _ <= (p1 - 1) * 1 * 1 * (p4 - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb2) hb3)
         _ = (p1 - 1) * (p4 - 1) := by simp
  omega

theorem card_F24_le (p1 p2 p3 p4 : Nat) (c : Cover15) (h1 : c.a1 < p1) (h3 : c.a3 < p3) :
    countP (box4 p1 p2 p3 p4) (inF24 c) <= (p1 - 1) * (p3 - 1) := by
  have hle : countP (box4 p1 p2 p3 p4) (inF24 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 != c.a1) && (t.2.1 == c.b24_2) && (t.2.2.1 != c.a3) && (t.2.2.2 == c.b24_4)) := by
    apply countP_mono; intro t ht; unfold inF24 inS4 at ht
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.1.1.1, ht.1.2⟩, ht.1.1.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x != c.a1) (fun x => x == c.b24_2) (fun x => x != c.a3) (fun x => x == c.b24_4)
  rw [countP_range_ne, countP_range_eq, countP_range_ne, countP_range_eq, ite_eq_left h1, ite_eq_left h3] at hsep
  have hb2 : (if c.b24_2 < p2 then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.b24_4 < p4 then 1 else 0) <= 1 := by split <;> omega
  have hp : (p1 - 1) * (if c.b24_2 < p2 then 1 else 0) * (p3 - 1) * (if c.b24_4 < p4 then 1 else 0) <= (p1 - 1) * (p3 - 1) := by
    calc _ <= (p1 - 1) * 1 * (p3 - 1) * 1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb2)) hb4
         _ = (p1 - 1) * (p3 - 1) := by simp
  omega

theorem card_F34_le (p1 p2 p3 p4 : Nat) (c : Cover15) (h1 : c.a1 < p1) (h2 : c.a2 < p2) :
    countP (box4 p1 p2 p3 p4) (inF34 c) <= (p1 - 1) * (p2 - 1) := by
  have hle : countP (box4 p1 p2 p3 p4) (inF34 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 != c.a1) && (t.2.1 != c.a2) && (t.2.2.1 == c.b34_3) && (t.2.2.2 == c.b34_4)) := by
    apply countP_mono; intro t ht; unfold inF34 inS4 at ht
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨⟨ht.1.1.1.1.1, ht.1.1.1.1.2⟩, ht.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x != c.a1) (fun x => x != c.a2) (fun x => x == c.b34_3) (fun x => x == c.b34_4)
  rw [countP_range_ne, countP_range_ne, countP_range_eq, countP_range_eq, ite_eq_left h1, ite_eq_left h2] at hsep
  have hb3 : (if c.b34_3 < p3 then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.b34_4 < p4 then 1 else 0) <= 1 := by split <;> omega
  have hp : (p1 - 1) * (p2 - 1) * (if c.b34_3 < p3 then 1 else 0) * (if c.b34_4 < p4 then 1 else 0) <= (p1 - 1) * (p2 - 1) := by
    calc _ <= (p1 - 1) * (p2 - 1) * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb3) hb4
         _ = (p1 - 1) * (p2 - 1) := by simp
  omega

-- Upper bounds on the 4 triples and 1 point
theorem card_T123_le (p1 p2 p3 p4 : Nat) (c : Cover15) (h4 : c.a4 < p4) :
    countP (box4 p1 p2 p3 p4) (inT123 c) <= p4 - 1 := by
  have hle : countP (box4 p1 p2 p3 p4) (inT123 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 == c.c123_1) && (t.2.1 == c.c123_2) && (t.2.2.1 == c.c123_3) && (t.2.2.2 != c.a4)) := by
    apply countP_mono; intro t ht; unfold inT123 inS4 at ht
    simp only [Bool.and_eq_true] at ht ⊢; exact ⟨⟨⟨ht.1.1.2, ht.1.2⟩, ht.2⟩, ht.1.1.1.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x == c.c123_1) (fun x => x == c.c123_2) (fun x => x == c.c123_3) (fun x => x != c.a4)
  rw [countP_range_eq, countP_range_eq, countP_range_eq, countP_range_ne, ite_eq_left h4] at hsep
  have hb1 : (if c.c123_1 < p1 then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.c123_2 < p2 then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.c123_3 < p3 then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.c123_1 < p1 then 1 else 0) * (if c.c123_2 < p2 then 1 else 0) * (if c.c123_3 < p3 then 1 else 0) * (p4 - 1) <= p4 - 1 := by
    calc _ <= 1 * 1 * 1 * (p4 - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3)
         _ = p4 - 1 := by simp
  omega

theorem card_T124_le (p1 p2 p3 p4 : Nat) (c : Cover15) (h3 : c.a3 < p3) :
    countP (box4 p1 p2 p3 p4) (inT124 c) <= p3 - 1 := by
  have hle : countP (box4 p1 p2 p3 p4) (inT124 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 == c.c124_1) && (t.2.1 == c.c124_2) && (t.2.2.1 != c.a3) && (t.2.2.2 == c.c124_4)) := by
    apply countP_mono; intro t ht; unfold inT124 inS4 at ht
    simp only [Bool.and_eq_true] at ht ⊢; exact ⟨⟨⟨ht.1.1.2, ht.1.2⟩, ht.1.1.1.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x == c.c124_1) (fun x => x == c.c124_2) (fun x => x != c.a3) (fun x => x == c.c124_4)
  rw [countP_range_eq, countP_range_eq, countP_range_ne, countP_range_eq, ite_eq_left h3] at hsep
  have hb1 : (if c.c124_1 < p1 then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.c124_2 < p2 then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.c124_4 < p4 then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.c124_1 < p1 then 1 else 0) * (if c.c124_2 < p2 then 1 else 0) * (p3 - 1) * (if c.c124_4 < p4 then 1 else 0) <= p3 - 1 := by
    calc _ <= 1 * 1 * (p3 - 1) * 1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb1 hb2)) hb4
         _ = p3 - 1 := by simp
  omega

theorem card_T134_le (p1 p2 p3 p4 : Nat) (c : Cover15) (h2 : c.a2 < p2) :
    countP (box4 p1 p2 p3 p4) (inT134 c) <= p2 - 1 := by
  have hle : countP (box4 p1 p2 p3 p4) (inT134 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 == c.c134_1) && (t.2.1 != c.a2) && (t.2.2.1 == c.c134_3) && (t.2.2.2 == c.c134_4)) := by
    apply countP_mono; intro t ht; unfold inT134 inS4 at ht
    simp only [Bool.and_eq_true] at ht ⊢; exact ⟨⟨⟨ht.1.1.2, ht.1.1.1.1.1.2⟩, ht.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x == c.c134_1) (fun x => x != c.a2) (fun x => x == c.c134_3) (fun x => x == c.c134_4)
  rw [countP_range_eq, countP_range_ne, countP_range_eq, countP_range_eq, ite_eq_left h2] at hsep
  have hb1 : (if c.c134_1 < p1 then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.c134_3 < p3 then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.c134_4 < p4 then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.c134_1 < p1 then 1 else 0) * (p2 - 1) * (if c.c134_3 < p3 then 1 else 0) * (if c.c134_4 < p4 then 1 else 0) <= p2 - 1 := by
    calc _ <= 1 * (p2 - 1) * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hb1) hb3) hb4
         _ = p2 - 1 := by simp
  omega

theorem card_T234_le (p1 p2 p3 p4 : Nat) (c : Cover15) (h1 : c.a1 < p1) :
    countP (box4 p1 p2 p3 p4) (inT234 c) <= p1 - 1 := by
  have hle : countP (box4 p1 p2 p3 p4) (inT234 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 != c.a1) && (t.2.1 == c.c234_2) && (t.2.2.1 == c.c234_3) && (t.2.2.2 == c.c234_4)) := by
    apply countP_mono; intro t ht; unfold inT234 inS4 at ht
    simp only [Bool.and_eq_true] at ht ⊢; exact ⟨⟨⟨ht.1.1.1.1.1.1, ht.1.1.2⟩, ht.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x != c.a1) (fun x => x == c.c234_2) (fun x => x == c.c234_3) (fun x => x == c.c234_4)
  rw [countP_range_ne, countP_range_eq, countP_range_eq, countP_range_eq, ite_eq_left h1] at hsep
  have hb2 : (if c.c234_2 < p2 then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.c234_3 < p3 then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.c234_4 < p4 then 1 else 0) <= 1 := by split <;> omega
  have hp : (p1 - 1) * (if c.c234_2 < p2 then 1 else 0) * (if c.c234_3 < p3 then 1 else 0) * (if c.c234_4 < p4 then 1 else 0) <= p1 - 1 := by
    calc _ <= (p1 - 1) * 1 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb2) hb3) hb4
         _ = p1 - 1 := by simp
  omega

theorem card_P4_le (p1 p2 p3 p4 : Nat) (c : Cover15) :
    countP (box4 p1 p2 p3 p4) (inP4 c) <= 1 := by
  have hle : countP (box4 p1 p2 p3 p4) (inP4 c) <=
      countP (box4 p1 p2 p3 p4) (fun t => (t.1 == c.d1) && (t.2.1 == c.d2) && (t.2.2.1 == c.d3) && (t.2.2.2 == c.d4)) := by
    apply countP_mono; intro t ht; unfold inP4 at ht
    simp only [Bool.and_eq_true] at ht ⊢; exact ⟨⟨⟨ht.1.1.1.2, ht.1.1.2⟩, ht.1.2⟩, ht.2⟩
  have hsep := countP_box4_sep p1 p2 p3 p4 (fun x => x == c.d1) (fun x => x == c.d2) (fun x => x == c.d3) (fun x => x == c.d4)
  rw [countP_range_eq, countP_range_eq, countP_range_eq, countP_range_eq] at hsep
  have hb1 : (if c.d1 < p1 then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.d2 < p2 then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.d3 < p3 then 1 else 0) <= 1 := by split <;> omega
  have hb4 : (if c.d4 < p4 then 1 else 0) <= 1 := by split <;> omega
  have hp : (if c.d1 < p1 then 1 else 0) * (if c.d2 < p2 then 1 else 0) * (if c.d3 < p3 then 1 else 0) * (if c.d4 < p4 then 1 else 0) <= 1 := by
    calc _ <= 1 * 1 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3) hb4
         _ = 1 := by simp
  omega

-- Multiplicity excess over the 6 codim-2 flats
def pairDeg (c : Cover15) (t : Pt4) : Nat :=
  (if inF12 c t then 1 else 0) + (if inF13 c t then 1 else 0) +
  (if inF14 c t then 1 else 0) + (if inF23 c t then 1 else 0) +
  (if inF24 c t then 1 else 0) + (if inF34 c t then 1 else 0)

def pairExcess (c : Cover15) (t : Pt4) : Nat :=
  pairDeg c t - (if inAnyPair c t then 1 else 0)

theorem pair_union_add_excess (p1 p2 p3 p4 : Nat) (c : Cover15) :
    countP (box4 p1 p2 p3 p4) (inAnyPair c) + sumNat (box4 p1 p2 p3 p4) (pairExcess c) =
    countP (box4 p1 p2 p3 p4) (inF12 c) + countP (box4 p1 p2 p3 p4) (inF13 c) +
    countP (box4 p1 p2 p3 p4) (inF14 c) + countP (box4 p1 p2 p3 p4) (inF23 c) +
    countP (box4 p1 p2 p3 p4) (inF24 c) + countP (box4 p1 p2 p3 p4) (inF34 c) := by
  have hpt : forall t, (if inAnyPair c t then 1 else 0) + pairExcess c t = pairDeg c t := by
    intro t
    unfold pairExcess pairDeg inAnyPair
    cases inF12 c t <;> cases inF13 c t <;> cases inF14 c t <;>
    cases inF23 c t <;> cases inF24 c t <;> cases inF34 c t <;> decide
  have hs := sumNat_add (box4 p1 p2 p3 p4) (fun t => if inAnyPair c t then 1 else 0) (pairExcess c)
  have hcongr : sumNat (box4 p1 p2 p3 p4) (fun t => (if inAnyPair c t then 1 else 0) + pairExcess c t) =
      sumNat (box4 p1 p2 p3 p4) (pairDeg c) := by
    induction (box4 p1 p2 p3 p4) with
    | nil => rfl
    | cons x xs ih => simp only [sumNat, hpt x, ih]
  rw [hcongr, sumNat_ind] at hs
  rw [← hs]
  unfold pairDeg
  repeat rw [sumNat_add]
  repeat rw [sumNat_ind]

-- Key lemma: whenever all 6 pairs lie inside S4, the excess is AT MOST? No: AT LEAST 3!
theorem pair_excess_ge_3 (p1 p2 p3 p4 : Nat) (c : Cover15)
    (h12_1 : c.b12_1 < p1 ∧ c.b12_1 ≠ c.a1) (h12_2 : c.b12_2 < p2 ∧ c.b12_2 ≠ c.a2)
    (h13_1 : c.b13_1 < p1 ∧ c.b13_1 ≠ c.a1) (h13_3 : c.b13_3 < p3 ∧ c.b13_3 ≠ c.a3)
    (h14_1 : c.b14_1 < p1 ∧ c.b14_1 ≠ c.a1) (h14_4 : c.b14_4 < p4 ∧ c.b14_4 ≠ c.a4)
    (h23_2 : c.b23_2 < p2 ∧ c.b23_2 ≠ c.a2) (h23_3 : c.b23_3 < p3 ∧ c.b23_3 ≠ c.a3)
    (h24_2 : c.b24_2 < p2 ∧ c.b24_2 ≠ c.a2) (h24_4 : c.b24_4 < p4 ∧ c.b24_4 ≠ c.a4)
    (h34_3 : c.b34_3 < p3 ∧ c.b34_3 ≠ c.a3) (h34_4 : c.b34_4 < p4 ∧ c.b34_4 ≠ c.a4) :
    3 <= sumNat (box4 p1 p2 p3 p4) (pairExcess c) := by
  let q1 : Pt4 := (c.b12_1, c.b12_2, c.b34_3, c.b34_4)
  let q2 : Pt4 := (c.b13_1, c.b24_2, c.b13_3, c.b24_4)
  let q3 : Pt4 := (c.b14_1, c.b23_2, c.b23_3, c.b14_4)
  have hq1_mem : q1 ∈ box4 p1 p2 p3 p4 := (mem_box4_iff ..).mpr ⟨h12_1.1, h12_2.1, h34_3.1, h34_4.1⟩
  have hq2_mem : q2 ∈ box4 p1 p2 p3 p4 := (mem_box4_iff ..).mpr ⟨h13_1.1, h24_2.1, h13_3.1, h24_4.1⟩
  have hq3_mem : q3 ∈ box4 p1 p2 p3 p4 := (mem_box4_iff ..).mpr ⟨h14_1.1, h23_2.1, h23_3.1, h14_4.1⟩
  have hs1 : inS4 c q1 = true := by simp [inS4, q1, bne_iff_ne, h12_1.2, h12_2.2, h34_3.2, h34_4.2]
  have hs2 : inS4 c q2 = true := by simp [inS4, q2, bne_iff_ne, h13_1.2, h24_2.2, h13_3.2, h24_4.2]
  have hs3 : inS4 c q3 = true := by simp [inS4, q3, bne_iff_ne, h14_1.2, h23_2.2, h23_3.2, h14_4.2]
  have hf12_q1 : inF12 c q1 = true := by simp [inF12, hs1, q1]
  have hf34_q1 : inF34 c q1 = true := by simp [inF34, hs1, q1]
  have hf13_q2 : inF13 c q2 = true := by simp [inF13, hs2, q2]
  have hf24_q2 : inF24 c q2 = true := by simp [inF24, hs2, q2]
  have hf14_q3 : inF14 c q3 = true := by simp [inF14, hs3, q3]
  have hf23_q3 : inF23 c q3 = true := by simp [inF23, hs3, q3]
  have he1 : 1 <= pairExcess c q1 := by
    unfold pairExcess pairDeg inAnyPair; simp [hf12_q1, hf34_q1]; omega
  have he2 : 1 <= pairExcess c q2 := by
    unfold pairExcess pairDeg inAnyPair; simp [hf13_q2, hf24_q2]; omega
  have he3 : 1 <= pairExcess c q3 := by
    unfold pairExcess pairDeg inAnyPair; simp [hf14_q3, hf23_q3]; omega
  by_cases h12 : q1 = q2
  · have hq1_13 : inF13 c q1 = true := h12 ▸ hf13_q2
    have hq1_24 : inF24 c q1 = true := h12 ▸ hf24_q2
    have he1_big : 3 <= pairExcess c q1 := by
      unfold pairExcess pairDeg inAnyPair; simp [hf12_q1, hf34_q1, hq1_13, hq1_24]; omega
    exact Nat.le_trans he1_big (sumNat_ge_of_mem _ _ hq1_mem)
  · by_cases h13 : q1 = q3
    · have hq1_14 : inF14 c q1 = true := h13 ▸ hf14_q3
      have hq1_23 : inF23 c q1 = true := h13 ▸ hf23_q3
      have he1_big : 3 <= pairExcess c q1 := by
        unfold pairExcess pairDeg inAnyPair; simp [hf12_q1, hf34_q1, hq1_14, hq1_23]; omega
      exact Nat.le_trans he1_big (sumNat_ge_of_mem _ _ hq1_mem)
    · by_cases h23 : q2 = q3
      · have hq2_14 : inF14 c q2 = true := h23 ▸ hf14_q3
        have hq2_23 : inF23 c q2 = true := h23 ▸ hf23_q3
        have he2_big : 3 <= pairExcess c q2 := by
          unfold pairExcess pairDeg inAnyPair; simp [hf13_q2, hf24_q2, hq2_14, hq2_23]; omega
        exact Nat.le_trans he2_big (sumNat_ge_of_mem _ _ hq2_mem)
      · have hsum := sumNat_ge_three_mem (box4 p1 p2 p3 p4) (pairExcess c) hq1_mem hq2_mem hq3_mem h12 h13 h23
        omega

-- Master bound on the 6 codim-2 flats: union <= sum_max - 3 for ALL p1, p2, p3, p4 >= 4!
-- (In fact holds for all p1, p2, p3, p4 >= 3 since 2*2 = 4 >= 3!)
theorem anyPair_le (p1 p2 p3 p4 : Nat) (hp1 : 3 <= p1) (hp2 : 3 <= p2) (hp3 : 3 <= p3) (hp4 : 3 <= p4)
    (c : Cover15) (ha1 : c.a1 < p1) (ha2 : c.a2 < p2) (ha3 : c.a3 < p3) (ha4 : c.a4 < p4) :
    countP (box4 p1 p2 p3 p4) (inAnyPair c) + 3 <=
    (p3 - 1) * (p4 - 1) + (p2 - 1) * (p4 - 1) + (p2 - 1) * (p3 - 1) +
    (p1 - 1) * (p4 - 1) + (p1 - 1) * (p3 - 1) + (p1 - 1) * (p2 - 1) := by
  have hu := pair_union_add_excess p1 p2 p3 p4 c
  have c12 := card_F12_le p1 p2 p3 p4 c ha3 ha4
  have c13 := card_F13_le p1 p2 p3 p4 c ha2 ha4
  have c14 := card_F14_le p1 p2 p3 p4 c ha2 ha3
  have c23 := card_F23_le p1 p2 p3 p4 c ha1 ha4
  have c24 := card_F24_le p1 p2 p3 p4 c ha1 ha3
  have c34 := card_F34_le p1 p2 p3 p4 c ha1 ha2
  by_cases h12_1 : c.b12_1 < p1 ∧ c.b12_1 ≠ c.a1
  · by_cases h12_2 : c.b12_2 < p2 ∧ c.b12_2 ≠ c.a2
    · by_cases h13_1 : c.b13_1 < p1 ∧ c.b13_1 ≠ c.a1
      · by_cases h13_3 : c.b13_3 < p3 ∧ c.b13_3 ≠ c.a3
        · by_cases h14_1 : c.b14_1 < p1 ∧ c.b14_1 ≠ c.a1
          · by_cases h14_4 : c.b14_4 < p4 ∧ c.b14_4 ≠ c.a4
            · by_cases h23_2 : c.b23_2 < p2 ∧ c.b23_2 ≠ c.a2
              · by_cases h23_3 : c.b23_3 < p3 ∧ c.b23_3 ≠ c.a3
                · by_cases h24_2 : c.b24_2 < p2 ∧ c.b24_2 ≠ c.a2
                  · by_cases h24_4 : c.b24_4 < p4 ∧ c.b24_4 ≠ c.a4
                    · by_cases h34_3 : c.b34_3 < p3 ∧ c.b34_3 ≠ c.a3
                      · by_cases h34_4 : c.b34_4 < p4 ∧ c.b34_4 ≠ c.a4
                        · have hex := pair_excess_ge_3 p1 p2 p3 p4 c h12_1 h12_2 h13_1 h13_3 h14_1 h14_4 h23_2 h23_3 h24_2 h24_4 h34_3 h34_4
                          omega
                        · have hz : countP (box4 p1 p2 p3 p4) (inF34 c) = 0 :=
                            countP_eq_zero_of_false _ _ (fun t ht => by
                              have hm := (mem_box4_iff ..).mp ht; unfold inF34 inS4
                              cases hf : (t.2.2.2 == c.b34_4)
                              · simp
                              · have e : t.2.2.2 = c.b34_4 := eq_of_beq hf
                                by_cases hlt : c.b34_4 < p4
                                · have : c.b34_4 = c.a4 := by omega
                                  simp [e, this]
                                · exact absurd (e ▸ hm.2.2.2) hlt)
                          have h4ge : 4 <= (p1 - 1) * (p2 - 1) := by
                            have := Nat.mul_le_mul (show 2 <= p1 - 1 by omega) (show 2 <= p2 - 1 by omega); omega
                          omega
                      · have hz : countP (box4 p1 p2 p3 p4) (inF34 c) = 0 :=
                          countP_eq_zero_of_false _ _ (fun t ht => by
                            have hm := (mem_box4_iff ..).mp ht; unfold inF34 inS4
                            cases hf : (t.2.2.1 == c.b34_3)
                            · simp
                            · have e : t.2.2.1 = c.b34_3 := eq_of_beq hf
                              by_cases hlt : c.b34_3 < p3
                              · have : c.b34_3 = c.a3 := by omega
                                simp [e, this]
                              · exact absurd (e ▸ hm.2.2.1) hlt)
                        have h4ge : 4 <= (p1 - 1) * (p2 - 1) := by
                          have := Nat.mul_le_mul (show 2 <= p1 - 1 by omega) (show 2 <= p2 - 1 by omega); omega
                        omega
                    · have hz : countP (box4 p1 p2 p3 p4) (inF24 c) = 0 :=
                        countP_eq_zero_of_false _ _ (fun t ht => by
                          have hm := (mem_box4_iff ..).mp ht; unfold inF24 inS4
                          cases hf : (t.2.2.2 == c.b24_4)
                          · simp
                          · have e : t.2.2.2 = c.b24_4 := eq_of_beq hf
                            by_cases hlt : c.b24_4 < p4
                            · have : c.b24_4 = c.a4 := by omega
                              simp [e, this]
                            · exact absurd (e ▸ hm.2.2.2) hlt)
                      have h4ge : 4 <= (p1 - 1) * (p3 - 1) := by
                        have := Nat.mul_le_mul (show 2 <= p1 - 1 by omega) (show 2 <= p3 - 1 by omega); omega
                      omega
                  · have hz : countP (box4 p1 p2 p3 p4) (inF24 c) = 0 :=
                      countP_eq_zero_of_false _ _ (fun t ht => by
                        have hm := (mem_box4_iff ..).mp ht; unfold inF24 inS4
                        cases hf : (t.2.1 == c.b24_2)
                        · simp
                        · have e : t.2.1 = c.b24_2 := eq_of_beq hf
                          by_cases hlt : c.b24_2 < p2
                          · have : c.b24_2 = c.a2 := by omega
                            simp [e, this]
                          · exact absurd (e ▸ hm.2.1) hlt)
                    have h4ge : 4 <= (p1 - 1) * (p3 - 1) := by
                      have := Nat.mul_le_mul (show 2 <= p1 - 1 by omega) (show 2 <= p3 - 1 by omega); omega
                    omega
                · have hz : countP (box4 p1 p2 p3 p4) (inF23 c) = 0 :=
                    countP_eq_zero_of_false _ _ (fun t ht => by
                      have hm := (mem_box4_iff ..).mp ht; unfold inF23 inS4
                      cases hf : (t.2.2.1 == c.b23_3)
                      · simp
                      · have e : t.2.2.1 = c.b23_3 := eq_of_beq hf
                        by_cases hlt : c.b23_3 < p3
                        · have : c.b23_3 = c.a3 := by omega
                          simp [e, this]
                        · exact absurd (e ▸ hm.2.2.1) hlt)
                  have h4ge : 4 <= (p1 - 1) * (p4 - 1) := by
                    have := Nat.mul_le_mul (show 2 <= p1 - 1 by omega) (show 2 <= p4 - 1 by omega); omega
                  omega
              · have hz : countP (box4 p1 p2 p3 p4) (inF23 c) = 0 :=
                  countP_eq_zero_of_false _ _ (fun t ht => by
                    have hm := (mem_box4_iff ..).mp ht; unfold inF23 inS4
                    cases hf : (t.2.1 == c.b23_2)
                    · simp
                    · have e : t.2.1 = c.b23_2 := eq_of_beq hf
                      by_cases hlt : c.b23_2 < p2
                      · have : c.b23_2 = c.a2 := by omega
                        simp [e, this]
                      · exact absurd (e ▸ hm.2.1) hlt)
                have h4ge : 4 <= (p1 - 1) * (p4 - 1) := by
                  have := Nat.mul_le_mul (show 2 <= p1 - 1 by omega) (show 2 <= p4 - 1 by omega); omega
                omega
            · have hz : countP (box4 p1 p2 p3 p4) (inF14 c) = 0 :=
                countP_eq_zero_of_false _ _ (fun t ht => by
                  have hm := (mem_box4_iff ..).mp ht; unfold inF14 inS4
                  cases hf : (t.2.2.2 == c.b14_4)
                  · simp
                  · have e : t.2.2.2 = c.b14_4 := eq_of_beq hf
                    by_cases hlt : c.b14_4 < p4
                    · have : c.b14_4 = c.a4 := by omega
                      simp [e, this]
                    · exact absurd (e ▸ hm.2.2.2) hlt)
              have h4ge : 4 <= (p2 - 1) * (p3 - 1) := by
                have := Nat.mul_le_mul (show 2 <= p2 - 1 by omega) (show 2 <= p3 - 1 by omega); omega
              omega
          · have hz : countP (box4 p1 p2 p3 p4) (inF14 c) = 0 :=
              countP_eq_zero_of_false _ _ (fun t ht => by
                have hm := (mem_box4_iff ..).mp ht; unfold inF14 inS4
                cases hf : (t.1 == c.b14_1)
                · simp
                · have e : t.1 = c.b14_1 := eq_of_beq hf
                  by_cases hlt : c.b14_1 < p1
                  · have : c.b14_1 = c.a1 := by omega
                    simp [e, this]
                  · exact absurd (e ▸ hm.1) hlt)
            have h4ge : 4 <= (p2 - 1) * (p3 - 1) := by
              have := Nat.mul_le_mul (show 2 <= p2 - 1 by omega) (show 2 <= p3 - 1 by omega); omega
            omega
        · have hz : countP (box4 p1 p2 p3 p4) (inF13 c) = 0 :=
            countP_eq_zero_of_false _ _ (fun t ht => by
              have hm := (mem_box4_iff ..).mp ht; unfold inF13 inS4
              cases hf : (t.2.2.1 == c.b13_3)
              · simp
              · have e : t.2.2.1 = c.b13_3 := eq_of_beq hf
                by_cases hlt : c.b13_3 < p3
                · have : c.b13_3 = c.a3 := by omega
                  simp [e, this]
                · exact absurd (e ▸ hm.2.2.1) hlt)
          have h4ge : 4 <= (p2 - 1) * (p4 - 1) := by
            have := Nat.mul_le_mul (show 2 <= p2 - 1 by omega) (show 2 <= p4 - 1 by omega); omega
          omega
      · have hz : countP (box4 p1 p2 p3 p4) (inF13 c) = 0 :=
          countP_eq_zero_of_false _ _ (fun t ht => by
            have hm := (mem_box4_iff ..).mp ht; unfold inF13 inS4
            cases hf : (t.1 == c.b13_1)
            · simp
            · have e : t.1 = c.b13_1 := eq_of_beq hf
              by_cases hlt : c.b13_1 < p1
              · have : c.b13_1 = c.a1 := by omega
                simp [e, this]
              · exact absurd (e ▸ hm.1) hlt)
        have h4ge : 4 <= (p2 - 1) * (p4 - 1) := by
          have := Nat.mul_le_mul (show 2 <= p2 - 1 by omega) (show 2 <= p4 - 1 by omega); omega
        omega
    · have hz : countP (box4 p1 p2 p3 p4) (inF12 c) = 0 :=
        countP_eq_zero_of_false _ _ (fun t ht => by
          have hm := (mem_box4_iff ..).mp ht; unfold inF12 inS4
          cases hf : (t.2.1 == c.b12_2)
          · simp
          · have e : t.2.1 = c.b12_2 := eq_of_beq hf
            by_cases hlt : c.b12_2 < p2
            · have : c.b12_2 = c.a2 := by omega
              simp [e, this]
            · exact absurd (e ▸ hm.2.1) hlt)
      have h4ge : 4 <= (p3 - 1) * (p4 - 1) := by
        have := Nat.mul_le_mul (show 2 <= p3 - 1 by omega) (show 2 <= p4 - 1 by omega); omega
      omega
  · have hz : countP (box4 p1 p2 p3 p4) (inF12 c) = 0 :=
      countP_eq_zero_of_false _ _ (fun t ht => by
        have hm := (mem_box4_iff ..).mp ht; unfold inF12 inS4
        cases hf : (t.1 == c.b12_1)
        · simp
        · have e : t.1 = c.b12_1 := eq_of_beq hf
          by_cases hlt : c.b12_1 < p1
          · have : c.b12_1 = c.a1 := by omega
            simp [e, this]
          · exact absurd (e ▸ hm.1) hlt)
    have h4ge : 4 <= (p3 - 1) * (p4 - 1) := by
      have := Nat.mul_le_mul (show 2 <= p3 - 1 by omega) (show 2 <= p4 - 1 by omega); omega
    omega

-- Exact Nat identity for k = 4 (avoids Nat subtraction underflow)
theorem pqrs_identity (p1 p2 p3 p4 : Nat)
    (h1 : 4 <= p1) (h2 : 4 <= p2) (h3 : 4 <= p3) (h4 : 4 <= p4) :
    (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) + 3 =
    (p1 * p2 * p3 * p4 - (p1 * p2 * p3 + p1 * p2 * p4 + p1 * p3 * p4 + p2 * p3 * p4) + (p1 + p2 + p3 + p4) + 1) +
    ((p3 - 1) * (p4 - 1) + (p2 - 1) * (p4 - 1) + (p2 - 1) * (p3 - 1) +
     (p1 - 1) * (p4 - 1) + (p1 - 1) * (p3 - 1) + (p1 - 1) * (p2 - 1) +
     (p4 - 1) + (p3 - 1) + (p2 - 1) + (p1 - 1) + 1) := by
  have hge : p1 * p2 * p3 + p1 * p2 * p4 + p1 * p3 * p4 + p2 * p3 * p4 <= p1 * p2 * p3 * p4 := by
    have m1 : 4 * (p1 * p2 * p3) <= p4 * (p1 * p2 * p3) := Nat.mul_le_mul_right _ h4
    have m2 : 4 * (p1 * p2 * p4) <= p3 * (p1 * p2 * p4) := Nat.mul_le_mul_right _ h3
    have m3 : 4 * (p1 * p3 * p4) <= p2 * (p1 * p3 * p4) := Nat.mul_le_mul_right _ h2
    have m4 : 4 * (p2 * p3 * p4) <= p1 * (p2 * p3 * p4) := Nat.mul_le_mul_right _ h1
    have e1 : p4 * (p1 * p2 * p3) = p1 * p2 * p3 * p4 := by ac_rfl
    have e2 : p3 * (p1 * p2 * p4) = p1 * p2 * p3 * p4 := by ac_rfl
    have e3 : p2 * (p1 * p3 * p4) = p1 * p2 * p3 * p4 := by ac_rfl
    have e4 : p1 * (p2 * p3 * p4) = p1 * p2 * p3 * p4 := by ac_rfl
    omega
  obtain ⟨a, rfl⟩ : exists a, p1 = a + 1 := ⟨p1 - 1, by omega⟩
  obtain ⟨b, rfl⟩ : exists b, p2 = b + 1 := ⟨p2 - 1, by omega⟩
  obtain ⟨c, rfl⟩ : exists c, p3 = c + 1 := ⟨p3 - 1, by omega⟩
  obtain ⟨d, rfl⟩ : exists d, p4 = d + 1 := ⟨p4 - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e4 : (a + 1) * (b + 1) * (c + 1) * (d + 1) =
      a * b * c * d + (a * b * c + a * b * d + a * c * d + b * c * d) +
      (a * b + a * c + a * d + b * c + b * d + c * d) + (a + b + c + d) + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  have e3a : (a + 1) * (b + 1) * (c + 1) = a * b * c + a * b + a * c + b * c + a + b + c + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  have e3b : (a + 1) * (b + 1) * (d + 1) = a * b * d + a * b + a * d + b * d + a + b + d + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  have e3c : (a + 1) * (c + 1) * (d + 1) = a * c * d + a * c + a * d + c * d + a + c + d + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  have e3d : (b + 1) * (c + 1) * (d + 1) = b * c * d + b * c + b * d + c * d + b + c + d + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  omega

-- MAIN LOWER BOUND for ALL p1, p2, p3, p4 >= 4
theorem erdos7_pqrs_lower (p1 p2 p3 p4 : Nat)
    (h1 : 4 <= p1) (h2 : 4 <= p2) (h3 : 4 <= p3) (h4 : 4 <= p4)
    (c : Cover15) (ha1 : c.a1 < p1) (ha2 : c.a2 < p2) (ha3 : c.a3 < p3) (ha4 : c.a4 < p4) :
    p1 * p2 * p3 * p4 - (p1 * p2 * p3 + p1 * p2 * p4 + p1 * p3 * p4 + p2 * p3 * p4) + (p1 + p2 + p3 + p4) + 1 <=
    uncovered4 p1 p2 p3 p4 c := by
  have hsum := uncov4_add_eq_S4 p1 p2 p3 p4 c
  rw [card_S4 p1 p2 p3 p4 c ha1 ha2 ha3 ha4] at hsum
  have hpair := anyPair_le p1 p2 p3 p4 (by omega) (by omega) (by omega) (by omega) c ha1 ha2 ha3 ha4
  have hu0 := countP_or_le (box4 p1 p2 p3 p4) (inAnyPair c) (inAnyRest c)
  have hu1 := countP_or_le (box4 p1 p2 p3 p4) (fun t => inT123 c t || inT124 c t || inT134 c t || inT234 c t) (inP4 c)
  have hu2 := countP_or_le (box4 p1 p2 p3 p4) (fun t => inT123 c t || inT124 c t || inT134 c t) (inT234 c)
  have hu3 := countP_or_le (box4 p1 p2 p3 p4) (fun t => inT123 c t || inT124 c t) (inT134 c)
  have hu4 := countP_or_le (box4 p1 p2 p3 p4) (inT123 c) (inT124 c)
  have ct123 := card_T123_le p1 p2 p3 p4 c ha4
  have ct124 := card_T124_le p1 p2 p3 p4 c ha3
  have ct134 := card_T134_le p1 p2 p3 p4 c ha2
  have ct234 := card_T234_le p1 p2 p3 p4 c ha1
  have cp := card_P4_le p1 p2 p3 p4 c
  have hrest : countP (box4 p1 p2 p3 p4) (inAnyRest c) <= (p4 - 1) + (p3 - 1) + (p2 - 1) + (p1 - 1) + 1 := by
    unfold inAnyRest; omega
  have hall : countP (box4 p1 p2 p3 p4) (inAny11 c) + 3 <=
      (p3 - 1) * (p4 - 1) + (p2 - 1) * (p4 - 1) + (p2 - 1) * (p3 - 1) +
      (p1 - 1) * (p4 - 1) + (p1 - 1) * (p3 - 1) + (p1 - 1) * (p2 - 1) +
      (p4 - 1) + (p3 - 1) + (p2 - 1) + (p1 - 1) + 1 := by
    unfold inAny11; omega
  have hid := pqrs_identity p1 p2 p3 p4 h1 h2 h3 h4
  omega

-- Explicit universal optimal witness for ALL p1, p2, p3, p4 >= 4 (only uses {0, 1, 2, 3}!)
def optCover4 : Cover15 :=
  { a1 := 0, a2 := 0, a3 := 0, a4 := 0
    b12_1 := 1, b12_2 := 1
    b13_1 := 2, b13_3 := 1
    b14_1 := 3, b14_4 := 1
    b23_2 := 2, b23_3 := 2
    b24_2 := 3, b24_4 := 2
    b34_3 := 3, b34_4 := 3
    c123_1 := 1, c123_2 := 2, c123_3 := 1
    c124_1 := 1, c124_2 := 3, c124_4 := 1
    c134_1 := 2, c134_3 := 3, c134_4 := 1
    c234_2 := 2, c234_3 := 3, c234_4 := 2
    d1 := 1, d2 := 2, d3 := 3, d4 := 1 }

theorem erdos7_pqrs_upper (p1 p2 p3 p4 : Nat)
    (h1 : 4 <= p1) (h2 : 4 <= p2) (h3 : 4 <= p3) (h4 : 4 <= p4) :
    uncovered4 p1 p2 p3 p4 optCover4 =
    p1 * p2 * p3 * p4 - (p1 * p2 * p3 + p1 * p2 * p4 + p1 * p3 * p4 + p2 * p3 * p4) + (p1 + p2 + p3 + p4) + 1 := by
  have hsum := uncov4_add_eq_S4 p1 p2 p3 p4 optCover4
  rw [card_S4 p1 p2 p3 p4 optCover4 (by simp [optCover4]; omega) (by simp [optCover4]; omega)
        (by simp [optCover4]; omega) (by simp [optCover4]; omega)] at hsum
  -- Exact size of each of the 6 pairs
  have c12 : countP (box4 p1 p2 p3 p4) (inF12 optCover4) = (p3 - 1) * (p4 - 1) := by
    have heq : inF12 optCover4 = fun t => (t.1 == 1) && (t.2.1 == 1) && (t.2.2.1 != 0) && (t.2.2.2 != 0) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF12 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x == 1) (fun x => x == 1) (fun x => x != 0) (fun x => x != 0),
        countP_range_eq, countP_range_eq, countP_range_ne, countP_range_ne,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have c13 : countP (box4 p1 p2 p3 p4) (inF13 optCover4) = (p2 - 1) * (p4 - 1) := by
    have heq : inF13 optCover4 = fun t => (t.1 == 2) && (t.2.1 != 0) && (t.2.2.1 == 1) && (t.2.2.2 != 0) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF13 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x == 2) (fun x => x != 0) (fun x => x == 1) (fun x => x != 0),
        countP_range_eq, countP_range_ne, countP_range_eq, countP_range_ne,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have c14 : countP (box4 p1 p2 p3 p4) (inF14 optCover4) = (p2 - 1) * (p3 - 1) := by
    have heq : inF14 optCover4 = fun t => (t.1 == 3) && (t.2.1 != 0) && (t.2.2.1 != 0) && (t.2.2.2 == 1) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF14 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x == 3) (fun x => x != 0) (fun x => x != 0) (fun x => x == 1),
        countP_range_eq, countP_range_ne, countP_range_ne, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have c23 : countP (box4 p1 p2 p3 p4) (inF23 optCover4) = (p1 - 1) * (p4 - 1) := by
    have heq : inF23 optCover4 = fun t => (t.1 != 0) && (t.2.1 == 2) && (t.2.2.1 == 2) && (t.2.2.2 != 0) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF23 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x != 0) (fun x => x == 2) (fun x => x == 2) (fun x => x != 0),
        countP_range_ne, countP_range_eq, countP_range_eq, countP_range_ne,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have c24 : countP (box4 p1 p2 p3 p4) (inF24 optCover4) = (p1 - 1) * (p3 - 1) := by
    have heq : inF24 optCover4 = fun t => (t.1 != 0) && (t.2.1 == 3) && (t.2.2.1 != 0) && (t.2.2.2 == 2) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF24 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x != 0) (fun x => x == 3) (fun x => x != 0) (fun x => x == 2),
        countP_range_ne, countP_range_eq, countP_range_ne, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have c34 : countP (box4 p1 p2 p3 p4) (inF34 optCover4) = (p1 - 1) * (p2 - 1) := by
    have heq : inF34 optCover4 = fun t => (t.1 != 0) && (t.2.1 != 0) && (t.2.2.1 == 3) && (t.2.2.2 == 3) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inF34 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro _ _; simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x != 0) (fun x => x != 0) (fun x => x == 3) (fun x => x == 3),
        countP_range_ne, countP_range_ne, countP_range_eq, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  -- Exact sizes of the 4 triples and 1 point
  have ct123 : countP (box4 p1 p2 p3 p4) (inT123 optCover4) = p4 - 1 := by
    have heq : inT123 optCover4 = fun t => (t.1 == 1) && (t.2.1 == 2) && (t.2.2.1 == 1) && (t.2.2.2 != 0) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inT123 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x == 1) (fun x => x == 2) (fun x => x == 1) (fun x => x != 0),
        countP_range_eq, countP_range_eq, countP_range_eq, countP_range_ne,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have ct124 : countP (box4 p1 p2 p3 p4) (inT124 optCover4) = p3 - 1 := by
    have heq : inT124 optCover4 = fun t => (t.1 == 1) && (t.2.1 == 3) && (t.2.2.1 != 0) && (t.2.2.2 == 1) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inT124 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x == 1) (fun x => x == 3) (fun x => x != 0) (fun x => x == 1),
        countP_range_eq, countP_range_eq, countP_range_ne, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have ct134 : countP (box4 p1 p2 p3 p4) (inT134 optCover4) = p2 - 1 := by
    have heq : inT134 optCover4 = fun t => (t.1 == 2) && (t.2.1 != 0) && (t.2.2.1 == 3) && (t.2.2.2 == 1) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inT134 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro _ _; constructor <;> intro h <;> simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x == 2) (fun x => x != 0) (fun x => x == 3) (fun x => x == 1),
        countP_range_eq, countP_range_ne, countP_range_eq, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have ct234 : countP (box4 p1 p2 p3 p4) (inT234 optCover4) = p1 - 1 := by
    have heq : inT234 optCover4 = fun t => (t.1 != 0) && (t.2.1 == 2) && (t.2.2.1 == 3) && (t.2.2.2 == 2) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inT234 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro _ _ _; simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x != 0) (fun x => x == 2) (fun x => x == 3) (fun x => x == 2),
        countP_range_ne, countP_range_eq, countP_range_eq, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have cp : countP (box4 p1 p2 p3 p4) (inP4 optCover4) = 1 := by
    have heq : inP4 optCover4 = fun t => (t.1 == 1) && (t.2.1 == 2) && (t.2.2.1 == 3) && (t.2.2.2 == 1) := by
      funext ⟨x1, x2, x3, x4⟩; unfold inP4 inS4 optCover4; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, bne_iff_ne]; intro _ _ _ _; simp_all
    rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x == 1) (fun x => x == 2) (fun x => x == 3) (fun x => x == 1),
        countP_range_eq, countP_range_eq, countP_range_eq, countP_range_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  -- Exact excess = 3 for optCover4: the ONLY points with pairDeg >= 2 are q1=(1,1,3,3), q2=(2,3,1,2), q3=(3,2,2,1)
  have hex_exact : sumNat (box4 p1 p2 p3 p4) (pairExcess optCover4) = 3 := by
    let q1 : Pt4 := (1, 1, 3, 3)
    let q2 : Pt4 := (2, 3, 1, 2)
    let q3 : Pt4 := (3, 2, 2, 1)
    have hpt : forall t, pairExcess optCover4 t =
        (if t == q1 then 1 else 0) + (if t == q2 then 1 else 0) + (if t == q3 then 1 else 0) := by
      intro ⟨x1, x2, x3, x4⟩
      unfold pairExcess pairDeg inAnyPair inF12 inF13 inF14 inF23 inF24 inF34 inS4 optCover4
      simp only [q1, q2, q3, Prod.mk.injEq, beq_iff_eq]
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
        by_cases h12 : x1 = 1 ∧ x2 = 1
        · rcases h12 with ⟨rfl, rfl⟩
          by_cases h34 : x3 = 3 ∧ x4 = 3
          · rcases h34 with ⟨rfl, rfl⟩; decide
          · simp [h34]
        · by_cases h13 : x1 = 2 ∧ x3 = 1
          · rcases h13 with ⟨rfl, rfl⟩
            by_cases h24 : x2 = 3 ∧ x4 = 2
            · rcases h24 with ⟨rfl, rfl⟩; decide
            · simp [h24]
          · by_cases h14 : x1 = 3 ∧ x4 = 1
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
                  · have nq2 : ¬(x1 = 2 ∧ x2 = 3 ∧ x3 = 1 ∧ x4 = 2) := fun h => h13 ⟨h.1, h.2.2.1⟩
                    have nq3 : ¬(x1 = 3 ∧ x2 = 2 ∧ x3 = 2 ∧ x4 = 1) := fun h => h14 ⟨h.1, h.2.2.2⟩
                    simp [h12, h13, h14, h23, h24, h34, nq2, nq3]
    have hcongr : sumNat (box4 p1 p2 p3 p4) (pairExcess optCover4) =
        countP (box4 p1 p2 p3 p4) (fun t => t == q1) +
        countP (box4 p1 p2 p3 p4) (fun t => t == q2) +
        countP (box4 p1 p2 p3 p4) (fun t => t == q3) := by
      have h1' : sumNat (box4 p1 p2 p3 p4) (pairExcess optCover4) =
          sumNat (box4 p1 p2 p3 p4) (fun t => (if t == q1 then 1 else 0) + (if t == q2 then 1 else 0) + (if t == q3 then 1 else 0)) := by
        induction (box4 p1 p2 p3 p4) with
        | nil => rfl
        | cons x xs ih => simp only [sumNat, hpt x, ih]
      rw [h1', sumNat_add, sumNat_add, sumNat_ind, sumNat_ind, sumNat_ind]
    have hcnt : forall a b c d : Nat, a < p1 -> b < p2 -> c < p3 -> d < p4 ->
        countP (box4 p1 p2 p3 p4) (fun t => t == (a, b, c, d)) = 1 := by
      intro a b c d ha hb hc hd
      have heq : (fun t : Pt4 => t == (a, b, c, d)) = fun t => (t.1 == a) && (t.2.1 == b) && (t.2.2.1 == c) && (t.2.2.2 == d) := by
        funext ⟨x1, x2, x3, x4⟩; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, Prod.mk.injEq, and_assoc]
      rw [heq, countP_box4_sep p1 p2 p3 p4 (fun x => x == a) (fun x => x == b) (fun x => x == c) (fun x => x == d),
          countP_range_eq, countP_range_eq, countP_range_eq, countP_range_eq,
          ite_eq_left ha, ite_eq_left hb, ite_eq_left hc, ite_eq_left hd]
    rw [hcongr, hcnt 1 1 3 3 (by omega) (by omega) (by omega) (by omega),
        hcnt 2 3 1 2 (by omega) (by omega) (by omega) (by omega),
        hcnt 3 2 2 1 (by omega) (by omega) (by omega) (by omega)]
  have hpair_eq : countP (box4 p1 p2 p3 p4) (inAnyPair optCover4) + 3 =
      (p3 - 1) * (p4 - 1) + (p2 - 1) * (p4 - 1) + (p2 - 1) * (p3 - 1) +
      (p1 - 1) * (p4 - 1) + (p1 - 1) * (p3 - 1) + (p1 - 1) * (p2 - 1) := by
    have hu := pair_union_add_excess p1 p2 p3 p4 optCover4
    omega
  -- Disjointness of all 4 triples, point P, and all 6 pairs
  have hd_pair_rest : forall t, t ∈ box4 p1 p2 p3 p4 -> inAnyPair optCover4 t = true -> inAnyRest optCover4 t = false := by
    intro ⟨x1, x2, x3, x4⟩ _ hp
    unfold inAnyPair inAnyRest inF12 inF13 inF14 inF23 inF24 inF34 inT123 inT124 inT134 inT234 inP4 inS4 optCover4 at *
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with (((((h|h)|h)|h)|h)|h) <;> simp_all
  have hd_t123_124 : forall t, t ∈ box4 p1 p2 p3 p4 -> inT123 optCover4 t = true -> inT124 optCover4 t = false := by
    intro t _ ht; unfold inT123 inT124 inS4 optCover4 at *; simp only [Bool.and_eq_true, beq_iff_eq] at ht; simp [ht.1.2]
  have hd_12_134 : forall t, t ∈ box4 p1 p2 p3 p4 -> (inT123 optCover4 t || inT124 optCover4 t) = true -> inT134 optCover4 t = false := by
    intro t _ ht; simp only [Bool.or_eq_true] at ht
    rcases ht with h | h
    · unfold inT123 inS4 optCover4 at h; unfold inT134 inS4 optCover4; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.1.2]
    · unfold inT124 inS4 optCover4 at h; unfold inT134 inS4 optCover4; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.1.2]
  have hd_123_234 : forall t, t ∈ box4 p1 p2 p3 p4 -> (inT123 optCover4 t || inT124 optCover4 t || inT134 optCover4 t) = true -> inT234 optCover4 t = false := by
    intro t _ ht; simp only [Bool.or_eq_true] at ht
    rcases ht with ((h | h) | h)
    · unfold inT123 inS4 optCover4 at h; unfold inT234 inS4 optCover4; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.2]
    · unfold inT124 inS4 optCover4 at h; unfold inT234 inS4 optCover4; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.2]
    · unfold inT134 inS4 optCover4 at h; unfold inT234 inS4 optCover4; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.2]
  have hd_all_P : forall t, t ∈ box4 p1 p2 p3 p4 -> (inT123 optCover4 t || inT124 optCover4 t || inT134 optCover4 t || inT234 optCover4 t) = true -> inP4 optCover4 t = false := by
    intro t _ ht; simp only [Bool.or_eq_true] at ht
    rcases ht with (((h | h) | h) | h)
    · unfold inT123 inS4 optCover4 at h; unfold inP4 inS4 optCover4; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.2]
    · unfold inT124 inS4 optCover4 at h; unfold inP4 inS4 optCover4; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.2]
    · unfold inT134 inS4 optCover4 at h; unfold inP4 inS4 optCover4; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1.1.2]
    · unfold inT234 inS4 optCover4 at h; unfold inP4 inS4 optCover4; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.2]
  have hrest_eq : countP (box4 p1 p2 p3 p4) (inAnyRest optCover4) = (p4 - 1) + (p3 - 1) + (p2 - 1) + (p1 - 1) + 1 := by
    unfold inAnyRest
    rw [countP_or_disjoint _ _ _ hd_all_P,
        countP_or_disjoint _ _ _ hd_123_234,
        countP_or_disjoint _ _ _ hd_12_134,
        countP_or_disjoint _ _ _ hd_t123_124,
        ct123, ct124, ct134, ct234, cp]
  have hall_eq : countP (box4 p1 p2 p3 p4) (inAny11 optCover4) + 3 =
      (p3 - 1) * (p4 - 1) + (p2 - 1) * (p4 - 1) + (p2 - 1) * (p3 - 1) +
      (p1 - 1) * (p4 - 1) + (p1 - 1) * (p3 - 1) + (p1 - 1) * (p2 - 1) +
      (p4 - 1) + (p3 - 1) + (p2 - 1) + (p1 - 1) + 1 := by
    unfold inAny11
    rw [countP_or_disjoint _ _ _ hd_pair_rest]
    omega
  have hid := pqrs_identity p1 p2 p3 p4 h1 h2 h3 h4
  omega

-- Combined exact theorem on the 4D CRT grid
theorem erdos7_pqrs_exact_4d (p1 p2 p3 p4 : Nat)
    (h1 : 4 <= p1) (h2 : 4 <= p2) (h3 : 4 <= p3) (h4 : 4 <= p4) :
    (forall c : Cover15, c.a1 < p1 -> c.a2 < p2 -> c.a3 < p3 -> c.a4 < p4 ->
      p1 * p2 * p3 * p4 - (p1 * p2 * p3 + p1 * p2 * p4 + p1 * p3 * p4 + p2 * p3 * p4) + (p1 + p2 + p3 + p4) + 1 <=
      uncovered4 p1 p2 p3 p4 c)
    ∧ uncovered4 p1 p2 p3 p4 optCover4 =
      p1 * p2 * p3 * p4 - (p1 * p2 * p3 + p1 * p2 * p4 + p1 * p3 * p4 + p2 * p3 * p4) + (p1 + p2 + p3 + p4) + 1 :=
  ⟨fun c ha1 ha2 ha3 ha4 => erdos7_pqrs_lower p1 p2 p3 p4 h1 h2 h3 h4 c ha1 ha2 ha3 ha4,
   erdos7_pqrs_upper p1 p2 p3 p4 h1 h2 h3 h4⟩

#print axioms erdos7_pqrs_lower
#print axioms erdos7_pqrs_upper
#print axioms erdos7_pqrs_exact_4d

end Erdos7Pqrs
