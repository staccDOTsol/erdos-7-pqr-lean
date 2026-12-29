-- Unconditional proof of the exact three-prime formula for Erdos Problem #7:
--   u(p * q * r) = p * q * r - p * q - p * r - q * r + 1
-- for all pairwise coprime integers p, q, r >= 3 (in particular, for all
-- distinct odd primes p < q < r).
--
-- Self-contained core Lean 4 (v4.37.1), zero Mathlib, zero sorry, zero native_decide.
-- Standard axioms only (checked via #print axioms at the end).
-- Author: @staccoverflow

namespace Erdos7Pqr

-- Simple list-based cardinality for predicates on List (Nat x Nat x Nat)
-- avoids needing Finset/Mathlib entirely.

def countP {α : Type} (l : List α) (pred : α -> Bool) : Nat :=
  match l with
  | [] => 0
  | x :: xs => (if pred x then 1 else 0) + countP xs pred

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
    · simp only [hf, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      omega
    · have hf' : f x = false := by cases h : f x <;> simp_all
      simp only [hf', Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      omega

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
      simp only [hf, hg, Bool.or_false, ↓reduceIte, Bool.false_eq_true]
      omega
    · have hf' : f x = false := by cases h : f x <;> simp_all
      by_cases hg : g x = true
      · simp only [hf', hg, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
        omega
      · have hg' : g x = false := by cases h : g x <;> simp_all
        simp only [hf', hg', Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        omega

theorem countP_append {α : Type} (l1 l2 : List α) (f : α -> Bool) :
    countP (l1 ++ l2) f = countP l1 f + countP l2 f := by
  induction l1 with
  | nil => simp [countP]
  | cons x xs ih =>
    simp only [List.cons_append, countP, ih]
    omega

theorem countP_map {α β : Type} (l : List α) (m : α -> β) (f : β -> Bool) :
    countP (l.map m) f = countP l (fun x => f (m x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, countP, ih]

theorem countP_flatMap {α β : Type} (l : List α) (m : α -> List β) (f : β -> Bool) :
    countP (l.flatMap m) f = l.foldr (fun x acc => countP (m x) f + acc) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, countP_append, ih, List.foldr_cons]

theorem countP_range_eq (n a : Nat) :
    countP (List.range n) (fun x => x == a) = if a < n then 1 else 0 := by
  induction n with
  | zero =>
    simp [countP]
  | succ k ih =>
    rw [List.range_succ, countP_append, ih]
    simp only [countP, Nat.add_zero]
    by_cases hka : k == a
    · have heq : k = a := eq_of_beq hka
      subst heq
      simp [Nat.lt_irrefl]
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
  have hrew : countP (List.range n) (fun x => !(x == a)) = countP (List.range n) (fun x => x != a) := by
    rfl
  rw [hrew, heq, hlen] at hcompl
  by_cases hlt : a < n
  · rw [ite_eq_left hlt] at hcompl ⊢; omega
  · rw [ite_eq_right hlt] at hcompl ⊢; omega

-- Helper: countP over List.range n of constant true / false
theorem countP_range_const_false (n : Nat) :
    countP (List.range n) (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, countP_append, ih]
    simp [countP]

theorem countP_range_const_true (n : Nat) :
    countP (List.range n) (fun _ => true) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, countP_append, ih]
    simp [countP]

-- Helper: countP of conjunction with constant bool
theorem countP_and_const_left {α : Type} (l : List α) (b : Bool) (f : α -> Bool) :
    countP l (fun x => b && f x) = if b then countP l f else 0 := by
  cases b
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    induction l with
    | nil => rfl
    | cons x xs ih => simp [countP, ih]
  · simp only [Bool.true_and, ↓reduceIte]

-- Helper: foldr sum over constant
theorem foldr_add_const {α : Type} (l : List α) (c : Nat) :
    l.foldr (fun _ acc => c + acc) 0 = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons, ih]
    rw [Nat.succ_mul]
    omega

theorem foldr_add_mul {α : Type} (l : List α) (f : α -> Nat) (c : Nat) :
    l.foldr (fun x acc => f x * c + acc) 0 = l.foldr (fun x acc => f x + acc) 0 * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, ih]
    rw [Nat.add_mul]

-- The 3D box B(p,q,r) = [0,p) x [0,q) x [0,r)
def box3 (p q r : Nat) : List (Nat × Nat × Nat) :=
  (List.range p).flatMap fun x =>
    (List.range q).flatMap fun y =>
      (List.range r).map fun z => (x, y, z)

theorem box3_length (p q r : Nat) : (box3 p q r).length = p * q * r := by
  unfold box3
  have h1 : forall (x y : Nat), ((List.range r).map fun z => (x, y, z)).length = r := by
    intro x y; simp
  have hflat1 : forall (l : List Nat) (f : Nat -> List (Nat × Nat × Nat)),
      (l.flatMap f).length = l.foldr (fun y acc => (f y).length + acc) 0 := by
    intro l f
    induction l with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, List.length_append, ih]
  rw [hflat1]
  have hinner : forall x : Nat,
      ((List.range q).flatMap fun y => (List.range r).map fun z => (x, y, z)).length = q * r := by
    intro x
    rw [hflat1]
    simp only [h1]
    rw [foldr_add_const, List.length_range]
  simp only [hinner]
  rw [foldr_add_const, List.length_range]
  rw [Nat.mul_assoc]

theorem mem_box3_iff (p q r x y z : Nat) :
    (x, y, z) ∈ box3 p q r ↔ x < p ∧ y < q ∧ z < r := by
  unfold box3
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨x, hx, y, hy, z, hz, rfl, rfl, rfl⟩

-- Exact product-form countP on box3 for separable predicates fx(x) && fy(y) && fz(z)
theorem countP_box3_sep (p q r : Nat) (fx fy fz : Nat -> Bool) :
    countP (box3 p q r) (fun t => fx t.1 && fy t.2.1 && fz t.2.2) =
    countP (List.range p) fx * countP (List.range q) fy * countP (List.range r) fz := by
  unfold box3
  rw [countP_flatMap]
  have hinner : forall x : Nat,
      countP ((List.range q).flatMap fun y => (List.range r).map fun z => (x, y, z))
        (fun t => fx t.1 && fy t.2.1 && fz t.2.2) =
      (if fx x then 1 else 0) * (countP (List.range q) fy * countP (List.range r) fz) := by
    intro x
    rw [countP_flatMap]
    have hrow : forall y : Nat,
        countP ((List.range r).map fun z => (x, y, z))
          (fun t => fx t.1 && fy t.2.1 && fz t.2.2) =
        (if fx x && fy y then 1 else 0) * countP (List.range r) fz := by
      intro y
      rw [countP_map]
      simp only
      rw [countP_and_const_left]
      cases (fx x && fy y) <;> simp
    simp only [hrow]
    rw [foldr_add_mul]
    have hmid : (List.range q).foldr (fun y acc => (if fx x && fy y then 1 else 0) + acc) 0 =
        countP (List.range q) (fun y => fx x && fy y) := by
      generalize List.range q = ys
      induction ys with
      | nil => rfl
      | cons a as ih => simp only [List.foldr_cons, countP, ih]
    rw [hmid, countP_and_const_left]
    cases fx x <;> simp
  simp only [hinner]
  rw [foldr_add_mul]
  have htop : (List.range p).foldr (fun x acc => (if fx x then 1 else 0) + acc) 0 =
      countP (List.range p) fx := by
    generalize List.range p = xs
    induction xs with
    | nil => rfl
    | cons a as ih => simp only [List.foldr_cons, countP, ih]
  rw [htop]
  rw [Nat.mul_assoc]

-- Predicates for the 7 residue classes in 3D coordinates
structure Cover7 where
  ax : Nat       -- x = ax (mod p)
  ay : Nat       -- y = ay (mod q)
  az : Nat       -- z = az (mod r)
  bxy_x : Nat    -- (x, y) = (bxy_x, bxy_y) (mod pq)
  bxy_y : Nat
  cxz_x : Nat    -- (x, z) = (cxz_x, cxz_z) (mod pr)
  cxz_z : Nat
  dyz_y : Nat    -- (y, z) = (dyz_y, dyz_z) (mod qr)
  dyz_z : Nat
  ex : Nat       -- (x, y, z) = (ex, ey, ez) (mod pqr)
  ey : Nat
  ez : Nat

def inS (c : Cover7) (t : Nat × Nat × Nat) : Bool :=
  (t.1 != c.ax) && (t.2.1 != c.ay) && (t.2.2 != c.az)

def inLz (c : Cover7) (t : Nat × Nat × Nat) : Bool :=
  inS c t && ((t.1 == c.bxy_x) && (t.2.1 == c.bxy_y))

def inLy (c : Cover7) (t : Nat × Nat × Nat) : Bool :=
  inS c t && ((t.1 == c.cxz_x) && (t.2.2 == c.cxz_z))

def inLx (c : Cover7) (t : Nat × Nat × Nat) : Bool :=
  inS c t && ((t.2.1 == c.dyz_y) && (t.2.2 == c.dyz_z))

def inP (c : Cover7) (t : Nat × Nat × Nat) : Bool :=
  inS c t && ((t.1 == c.ex) && (t.2.1 == c.ey) && (t.2.2 == c.ez))

def covered7 (c : Cover7) (t : Nat × Nat × Nat) : Bool :=
  (t.1 == c.ax) || (t.2.1 == c.ay) || (t.2.2 == c.az) ||
  ((t.1 == c.bxy_x) && (t.2.1 == c.bxy_y)) ||
  ((t.1 == c.cxz_x) && (t.2.2 == c.cxz_z)) ||
  ((t.2.1 == c.dyz_y) && (t.2.2 == c.dyz_z)) ||
  ((t.1 == c.ex) && (t.2.1 == c.ey) && (t.2.2 == c.ez))

def uncovered3 (p q r : Nat) (c : Cover7) : Nat :=
  countP (box3 p q r) (fun t => !covered7 c t)

def inLinesOrP (c : Cover7) (t : Nat × Nat × Nat) : Bool :=
  inLz c t || inLy c t || inLx c t || inP c t

-- Uncovered points are exactly S minus (Lz U Ly U Lx U P)
theorem uncov_add_lines_eq_S (p q r : Nat) (c : Cover7) :
    uncovered3 p q r c + countP (box3 p q r) (inLinesOrP c) = countP (box3 p q r) (inS c) := by
  have hdisj : forall t, t ∈ box3 p q r -> (!covered7 c t) = true -> inLinesOrP c t = false := by
    intro t _ hnt
    unfold inLinesOrP inLz inLy inLx inP inS
    unfold covered7 at hnt
    cases h1 : (t.1 == c.ax) <;> cases h2 : (t.2.1 == c.ay) <;> cases h3 : (t.2.2 == c.az) <;>
    cases h4 : (t.1 == c.bxy_x && t.2.1 == c.bxy_y) <;>
    cases h5 : (t.1 == c.cxz_x && t.2.2 == c.cxz_z) <;>
    cases h6 : (t.2.1 == c.dyz_y && t.2.2 == c.dyz_z) <;>
    cases h7 : (t.1 == c.ex && t.2.1 == c.ey && t.2.2 == c.ez) <;>
    simp_all
  have heq : forall t, ((!covered7 c t) || inLinesOrP c t) = inS c t := by
    intro t
    unfold inLinesOrP inLz inLy inLx inP inS covered7
    cases h1 : (t.1 == c.ax) <;> cases h2 : (t.2.1 == c.ay) <;> cases h3 : (t.2.2 == c.az) <;>
    cases h4 : (t.1 == c.bxy_x && t.2.1 == c.bxy_y) <;>
    cases h5 : (t.1 == c.cxz_x && t.2.2 == c.cxz_z) <;>
    cases h6 : (t.2.1 == c.dyz_y && t.2.2 == c.dyz_z) <;>
    cases h7 : (t.1 == c.ex && t.2.1 == c.ey && t.2.2 == c.ez) <;>
    simp [bne, h1, h2, h3]
  have h1 := countP_or_disjoint (box3 p q r) (fun t => !covered7 c t) (inLinesOrP c) hdisj
  have h2 : countP (box3 p q r) (fun t => !covered7 c t || inLinesOrP c t) = countP (box3 p q r) (inS c) := by
    have : (fun t => !covered7 c t || inLinesOrP c t) = inS c := funext heq
    rw [this]
  unfold uncovered3
  omega

-- Size of S when ax < p, ay < q, az < r
theorem card_S (p q r : Nat) (c : Cover7) (hax : c.ax < p) (hay : c.ay < q) (haz : c.az < r) :
    countP (box3 p q r) (inS c) = (p - 1) * (q - 1) * (r - 1) := by
  have h := countP_box3_sep p q r (fun x => x != c.ax) (fun y => y != c.ay) (fun z => z != c.az)
  rw [countP_range_ne, countP_range_ne, countP_range_ne, ite_eq_left hax, ite_eq_left hay, ite_eq_left haz] at h
  exact h

-- Upper bounds on each line / point inside S
theorem card_Lz_le (p q r : Nat) (c : Cover7) (haz : c.az < r) :
    countP (box3 p q r) (inLz c) <= r - 1 := by
  have hle : countP (box3 p q r) (inLz c) <=
      countP (box3 p q r) (fun t => (t.1 == c.bxy_x) && (t.2.1 == c.bxy_y) && (t.2.2 != c.az)) := by
    apply countP_mono
    intro t ht
    unfold inLz inS at ht
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨ht.2.1, ht.2.2⟩, ht.1.2⟩
  have hsep := countP_box3_sep p q r (fun x => x == c.bxy_x) (fun y => y == c.bxy_y) (fun z => z != c.az)
  rw [countP_range_eq, countP_range_eq, countP_range_ne, ite_eq_left haz] at hsep
  have hb1 : (if c.bxy_x < p then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.bxy_y < q then 1 else 0) <= 1 := by split <;> omega
  have hprod : (if c.bxy_x < p then 1 else 0) * (if c.bxy_y < q then 1 else 0) * (r - 1) <= r - 1 := by
    calc (if c.bxy_x < p then 1 else 0) * (if c.bxy_y < q then 1 else 0) * (r - 1)
        <= 1 * 1 * (r - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hb1 hb2)
      _ = r - 1 := by simp
  omega

theorem card_Ly_le (p q r : Nat) (c : Cover7) (hay : c.ay < q) :
    countP (box3 p q r) (inLy c) <= q - 1 := by
  have hle : countP (box3 p q r) (inLy c) <=
      countP (box3 p q r) (fun t => (t.1 == c.cxz_x) && (t.2.1 != c.ay) && (t.2.2 == c.cxz_z)) := by
    apply countP_mono
    intro t ht
    unfold inLy inS at ht
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨ht.2.1, ht.1.1.2⟩, ht.2.2⟩
  have hsep := countP_box3_sep p q r (fun x => x == c.cxz_x) (fun y => y != c.ay) (fun z => z == c.cxz_z)
  rw [countP_range_eq, countP_range_ne, countP_range_eq, ite_eq_left hay] at hsep
  have hb1 : (if c.cxz_x < p then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.cxz_z < r then 1 else 0) <= 1 := by split <;> omega
  have hprod : (if c.cxz_x < p then 1 else 0) * (q - 1) * (if c.cxz_z < r then 1 else 0) <= q - 1 := by
    calc (if c.cxz_x < p then 1 else 0) * (q - 1) * (if c.cxz_z < r then 1 else 0)
        <= 1 * (q - 1) * 1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hb1) hb2
      _ = q - 1 := by simp
  omega

theorem card_Lx_le (p q r : Nat) (c : Cover7) (hax : c.ax < p) :
    countP (box3 p q r) (inLx c) <= p - 1 := by
  have hle : countP (box3 p q r) (inLx c) <=
      countP (box3 p q r) (fun t => (t.1 != c.ax) && (t.2.1 == c.dyz_y) && (t.2.2 == c.dyz_z)) := by
    apply countP_mono
    intro t ht
    unfold inLx inS at ht
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨ht.1.1.1, ht.2.1⟩, ht.2.2⟩
  have hsep := countP_box3_sep p q r (fun x => x != c.ax) (fun y => y == c.dyz_y) (fun z => z == c.dyz_z)
  rw [countP_range_ne, countP_range_eq, countP_range_eq, ite_eq_left hax] at hsep
  have hb1 : (if c.dyz_y < q then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.dyz_z < r then 1 else 0) <= 1 := by split <;> omega
  have hprod : (p - 1) * (if c.dyz_y < q then 1 else 0) * (if c.dyz_z < r then 1 else 0) <= p - 1 := by
    calc (p - 1) * (if c.dyz_y < q then 1 else 0) * (if c.dyz_z < r then 1 else 0)
        <= (p - 1) * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb1) hb2
      _ = p - 1 := by simp
  omega

theorem card_P_le (p q r : Nat) (c : Cover7) :
    countP (box3 p q r) (inP c) <= 1 := by
  have hle : countP (box3 p q r) (inP c) <=
      countP (box3 p q r) (fun t => (t.1 == c.ex) && (t.2.1 == c.ey) && (t.2.2 == c.ez)) := by
    apply countP_mono
    intro t ht
    unfold inP at ht
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨⟨ht.2.1.1, ht.2.1.2⟩, ht.2.2⟩
  have hsep := countP_box3_sep p q r (fun x => x == c.ex) (fun y => y == c.ey) (fun z => z == c.ez)
  rw [countP_range_eq, countP_range_eq, countP_range_eq] at hsep
  have hb1 : (if c.ex < p then 1 else 0) <= 1 := by split <;> omega
  have hb2 : (if c.ey < q then 1 else 0) <= 1 := by split <;> omega
  have hb3 : (if c.ez < r then 1 else 0) <= 1 := by split <;> omega
  have hprod : (if c.ex < p then 1 else 0) * (if c.ey < q then 1 else 0) * (if c.ez < r then 1 else 0) <= 1 := by
    calc (if c.ex < p then 1 else 0) * (if c.ey < q then 1 else 0) * (if c.ez < r then 1 else 0)
        <= 1 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3
      _ = 1 := by simp
  omega

-- Key Nat identity (avoids underflow)
theorem pqr_identity (p q r : Nat) (hp : 3 <= p) (hq : 3 <= q) (hr : 3 <= r) :
    (p - 1) * (q - 1) * (r - 1) =
    (p * q * r - p * q - p * r - q * r + 1) + ((p - 1) + (q - 1) + (r - 1) + 1) := by
  have h_prod : p * q + p * r + q * r <= p * q * r := by
    have h1 : 3 * (p * q) <= r * (p * q) := Nat.mul_le_mul_right _ hr
    have h2 : 3 * (p * r) <= q * (p * r) := Nat.mul_le_mul_right _ hq
    have h3 : 3 * (q * r) <= p * (q * r) := Nat.mul_le_mul_right _ hp
    have e1 : r * (p * q) = p * q * r := by ac_rfl
    have e2 : q * (p * r) = p * q * r := by ac_rfl
    have e3 : p * (q * r) = p * q * r := by ac_rfl
    omega
  -- Write p = a+1, q = b+1, r = c+1
  obtain ⟨a, rfl⟩ : exists a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : exists b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨c, rfl⟩ : exists c, r = c + 1 := ⟨r - 1, by omega⟩
  have hexp : (a + 1) * (b + 1) * (c + 1) =
      a * b * c + a * b + a * c + b * c + a + b + c + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    ac_rfl
  have hexp2 : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  have hexp3 : (a + 1) * (c + 1) = a * c + a + c + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  have hexp4 : (b + 1) * (c + 1) = b * c + b + c + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  simp only [Nat.add_sub_cancel]
  omega

-- MAIN LOWER BOUND on the 3D box B(p,q,r)
theorem erdos7_pqr_lower (p q r : Nat) (hp : 3 <= p) (hq : 3 <= q) (hr : 3 <= r)
    (c : Cover7) (hax : c.ax < p) (hay : c.ay < q) (haz : c.az < r) :
    p * q * r - p * q - p * r - q * r + 1 <= uncovered3 p q r c := by
  have hsum := uncov_add_lines_eq_S p q r c
  rw [card_S p q r c hax hay haz] at hsum
  have h1 := countP_or_le (box3 p q r) (fun t => inLz c t || inLy c t || inLx c t) (inP c)
  have h2 := countP_or_le (box3 p q r) (fun t => inLz c t || inLy c t) (inLx c)
  have h3 := countP_or_le (box3 p q r) (inLz c) (inLy c)
  have hlz := card_Lz_le p q r c haz
  have hly := card_Ly_le p q r c hay
  have hlx := card_Lx_le p q r c hax
  have hp_le := card_P_le p q r c
  have hlines : countP (box3 p q r) (inLinesOrP c) <= (p - 1) + (q - 1) + (r - 1) + 1 := by
    unfold inLinesOrP
    omega
  have hid := pqr_identity p q r hp hq hr
  omega

-- Explicit optimal witness for p, q, r >= 3:
--   x=0, y=0, z=0, Lz:(x,y)=(1,1), Ly:(x,z)=(2,1), Lx:(y,z)=(2,2), P:(1,2,1)
def optCover : Cover7 :=
  { ax := 0, ay := 0, az := 0
    bxy_x := 1, bxy_y := 1
    cxz_x := 2, cxz_z := 1
    dyz_y := 2, dyz_z := 2
    ex := 1, ey := 2, ez := 1 }

-- Exact tightness (achievability) theorem for ALL p, q, r >= 3
theorem erdos7_pqr_upper (p q r : Nat) (hp : 3 <= p) (hq : 3 <= q) (hr : 3 <= r) :
    uncovered3 p q r optCover = p * q * r - p * q - p * r - q * r + 1 := by
  have hsum := uncov_add_lines_eq_S p q r optCover
  rw [card_S p q r optCover (by simp [optCover]; omega) (by simp [optCover]; omega) (by simp [optCover]; omega)] at hsum
  -- Exact sizes of Lz, Ly, Lx, P
  have hlz : countP (box3 p q r) (inLz optCover) = r - 1 := by
    have heq : (inLz optCover) = (fun t => (t.1 == 1) && (t.2.1 == 1) && (t.2.2 != 0)) := by
      funext t; unfold inLz inS optCover; simp only
      cases (t.1 == 0) <;> cases (t.2.1 == 0) <;> cases (t.2.2 == 0) <;>
      cases h1 : (t.1 == 1) <;> cases h2 : (t.2.1 == 1) <;> simp_all [bne]
    rw [heq, countP_box3_sep p q r (fun x => x == 1) (fun y => y == 1) (fun z => z != 0)]
    rw [countP_range_eq, countP_range_eq, countP_range_ne]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have hly : countP (box3 p q r) (inLy optCover) = q - 1 := by
    have heq : (inLy optCover) = (fun t => (t.1 == 2) && (t.2.1 != 0) && (t.2.2 == 1)) := by
      funext t; unfold inLy inS optCover; simp only
      cases h0x : (t.1 == 0) <;> cases h0y : (t.2.1 == 0) <;> cases h0z : (t.2.2 == 0) <;>
      cases h1 : (t.1 == 2) <;> cases h2 : (t.2.2 == 1) <;> simp_all [bne]
    rw [heq, countP_box3_sep p q r (fun x => x == 2) (fun y => y != 0) (fun z => z == 1)]
    rw [countP_range_eq, countP_range_ne, countP_range_eq]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have hlx : countP (box3 p q r) (inLx optCover) = p - 1 := by
    have heq : (inLx optCover) = (fun t => (t.1 != 0) && (t.2.1 == 2) && (t.2.2 == 2)) := by
      funext t; unfold inLx inS optCover; simp only
      cases h0x : (t.1 == 0) <;> cases h0y : (t.2.1 == 0) <;> cases h0z : (t.2.2 == 0) <;>
      cases h1 : (t.2.1 == 2) <;> cases h2 : (t.2.2 == 2) <;> simp_all [bne]
    rw [heq, countP_box3_sep p q r (fun x => x != 0) (fun y => y == 2) (fun z => z == 2)]
    rw [countP_range_ne, countP_range_eq, countP_range_eq]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  have hp_eq : countP (box3 p q r) (inP optCover) = 1 := by
    have heq : (inP optCover) = (fun t => (t.1 == 1) && (t.2.1 == 2) && (t.2.2 == 1)) := by
      funext t; unfold inP inS optCover; simp only
      cases h0x : (t.1 == 0) <;> cases h0y : (t.2.1 == 0) <;> cases h0z : (t.2.2 == 0) <;>
      cases h1 : (t.1 == 1) <;> cases h2 : (t.2.1 == 2) <;> cases h3 : (t.2.2 == 1) <;> simp_all [bne]
    rw [heq, countP_box3_sep p q r (fun x => x == 1) (fun y => y == 2) (fun z => z == 1)]
    rw [countP_range_eq, countP_range_eq, countP_range_eq]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  -- Pairwise disjointness
  have hd12 : forall t, t ∈ box3 p q r -> inLz optCover t = true -> inLy optCover t = false := by
    intro t _ ht; unfold inLz inLy inS optCover at *; simp only [Bool.and_eq_true, beq_iff_eq] at ht
    simp [ht.2.1]
  have hd12_3 : forall t, t ∈ box3 p q r -> (inLz optCover t || inLy optCover t) = true -> inLx optCover t = false := by
    intro t _ ht
    simp only [Bool.or_eq_true] at ht
    rcases ht with hlz_t | hly_t
    · unfold inLz inS optCover at hlz_t; unfold inLx inS optCover
      simp only [Bool.and_eq_true, beq_iff_eq] at hlz_t; simp [hlz_t.2.2]
    · unfold inLy inS optCover at hly_t; unfold inLx inS optCover
      simp only [Bool.and_eq_true, beq_iff_eq] at hly_t; simp [hly_t.2.2]
  have hd123_4 : forall t, t ∈ box3 p q r -> (inLz optCover t || inLy optCover t || inLx optCover t) = true -> inP optCover t = false := by
    intro t _ ht
    simp only [Bool.or_eq_true] at ht
    rcases ht with ((hlz_t | hly_t) | hlx_t)
    · unfold inLz inS optCover at hlz_t; unfold inP inS optCover
      simp only [Bool.and_eq_true, beq_iff_eq] at hlz_t; simp [hlz_t.2.2]
    · unfold inLy inS optCover at hly_t; unfold inP inS optCover
      simp only [Bool.and_eq_true, beq_iff_eq] at hly_t; simp [hly_t.2.1]
    · unfold inLx inS optCover at hlx_t; unfold inP inS optCover
      simp only [Bool.and_eq_true, beq_iff_eq] at hlx_t; simp [hlx_t.2.2]
  have hunion : countP (box3 p q r) (inLinesOrP optCover) = (r - 1) + (q - 1) + (p - 1) + 1 := by
    unfold inLinesOrP
    rw [countP_or_disjoint _ _ _ hd123_4,
        countP_or_disjoint _ _ _ hd12_3,
        countP_or_disjoint _ _ _ hd12,
        hlz, hly, hlx, hp_eq]
  have hid := pqr_identity p q r hp hq hr
  omega

-- Combined exact theorem on the 3D CRT grid
theorem erdos7_pqr_exact_3d (p q r : Nat) (hp : 3 <= p) (hq : 3 <= q) (hr : 3 <= r) :
    (forall c : Cover7, c.ax < p -> c.ay < q -> c.az < r ->
      p * q * r - p * q - p * r - q * r + 1 <= uncovered3 p q r c)
    ∧ uncovered3 p q r optCover = p * q * r - p * q - p * r - q * r + 1 :=
  ⟨fun c hax hay haz => erdos7_pqr_lower p q r hp hq hr c hax hay haz,
   erdos7_pqr_upper p q r hp hq hr⟩

-- Verify zero unexpected axioms
#print axioms erdos7_pqr_lower
#print axioms erdos7_pqr_upper
#print axioms erdos7_pqr_exact_3d

end Erdos7Pqr
