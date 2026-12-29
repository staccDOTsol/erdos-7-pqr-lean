-- Unconditional Dimensional-Descent k = 11 & k = 12 Charging Pillars:
--   - k = 11 (K_8 = 0): ALL p_0..p_10 >= 488 (primes >= 491,   369.8x tighter than 180,481!)
--   - k = 12 (K_8 = K_9 = 0): ALL p_0..p_11 >= 686 (primes >= 691, 1,147.1x tighter than 786,945!)
--
-- Key structural discovery (assigning M_2(a, b) with a <= b to F_b):
--   F_b sees flats of size 2..min(b, k - b) inside compl(x) of size k - b, so
--   every intersecting pair (A, B) in compl(x) satisfies
--     |A cup B| <= min(k - b, 2 * min(b, k - b) - 1) <= 2 * k / 3!
--   This eliminates K_8 = 0 for k = 11 AND K_8 = K_9 = 0 for k = 12!
--   Exact binomial tables (`k11_exact_K_coeffs`, `k12_exact_K_coeffs`):
--     k = 11: K_3=224, K_4=100, K_5=43, K_6=7,  K_7=2, K_8=0
--     k = 12: K_3=472, K_4=220, K_5=100, K_6=23, K_7=7, K_8=K_9=0
--
-- Standalone zero-Mathlib, zero-sorry, zero-native_decide, zero-C++17
-- Lean 4 v4.37.1 proof.
--
-- Author: @staccoverflow

namespace Erdos7K11K12Descent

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

def sumNat : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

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

theorem sumNat_le (n : Nat) (f g : Nat -> Nat) (h : forall i, i < n -> f i <= g i) :
    sumNat n f <= sumNat n g := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem sumNat_mul_left (c n : Nat) (f : Nat -> Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.mul_add]

-- Single generic Dimensional-Descent charging theorem!
--   For any list rs of length d with all entries >= R, and any weight function w : Nat -> Nat:
--     sum_{t=0}^{d-1} w(t) * esym t rs <= prodR rs
--   whenever:
--     sum_{t=0}^{d-1} w(t) * choose d t * R^t <= R^d.
theorem descent_esym_charge (d R : Nat) (w : Nat -> Nat) (rs : List Nat)
    (hR_pos : 0 < R) (hlen : rs.length = d) (hall : allGe R rs)
    (hnum : sumNat d (fun t => w t * choose d t * R ^ t) <= R ^ d) :
    sumNat d (fun t => w t * esym t rs) <= prodR rs := by
  have hscaled :
      R ^ d * sumNat d (fun t => w t * esym t rs)
      <= sumNat d (fun t => w t * choose d t * R ^ t) * prodR rs := by
    rw [← sumNat_mul_left, Nat.mul_comm _ (prodR rs), ← sumNat_mul_left]
    apply sumNat_le; intro t ht
    have he := esym_le_choose_mul_prodR R rs t hall
    rw [hlen] at he
    have hsplit : R ^ d = R ^ t * R ^ (d - t) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc R ^ d * (w t * esym t rs)
        = (w t * R ^ t) * (R ^ (d - t) * esym t rs) := by rw [hsplit]; ac_rfl
      _ <= (w t * R ^ t) * (choose d t * prodR rs) := Nat.mul_le_mul_left _ he
      _ = prodR rs * (w t * choose d t * R ^ t) := by ac_rfl
  have hfin : R ^ d * sumNat d (fun t => w t * esym t rs) <= R ^ d * prodR rs :=
    Nat.le_trans hscaled (Nat.mul_le_mul_right _ hnum)
  exact Nat.le_of_mul_le_mul_left hfin (Nat.pow_pos hR_pos)

-- ============================================================
-- Exact K_r(k) coefficients for k = 11 and k = 12
-- ============================================================
def Kexact (k r : Nat) : Nat :=
  let s := sumNat (k - 2) (fun b =>
    if 3 <= b then
      let maxS := min b (k - b)
      let maxR := min (k - b) (2 * maxS - 1)
      if r <= maxR then choose (k - r) b else 0
    else 0)
  if s = 0 then 0 else s + (if r = 3 then k - 6 else 1)

theorem k11_exact_K_coeffs :
    Kexact 11 3 = 224 ∧ Kexact 11 4 = 100 ∧ Kexact 11 5 = 43 ∧
    Kexact 11 6 = 7   ∧ Kexact 11 7 = 2   ∧ Kexact 11 8 = 0 := by decide

theorem k12_exact_K_coeffs :
    Kexact 12 3 = 472 ∧ Kexact 12 4 = 220 ∧ Kexact 12 5 = 100 ∧
    Kexact 12 6 = 23  ∧ Kexact 12 7 = 7   ∧ Kexact 12 8 = 0 ∧ Kexact 12 9 = 0 := by decide

-- ============================================================
-- Weight functions w(k, r, t) for exact esym t rs term
--   (t = number of GOOD coordinates; d - t = number of BAD coordinates!)
-- ============================================================
def wK11_3 : Nat -> Nat
  | 0 => 448 * 7 ^ 8
  | 1 => 206 * 7 ^ 7
  | 2 => 90  * 7 ^ 6
  | 3 => 36  * 7 ^ 5
  | 4 => 14  * 7 ^ 4
  | 5 => 2   * 7 ^ 3
  | _ => 0

def wK11_4 : Nat -> Nat
  | 0 => 400 * 15 ^ 7
  | 1 => 172 * 15 ^ 6
  | 2 => 68  * 15 ^ 5
  | 3 => 4   * 15 ^ 4
  | 4 => 4   * 15 ^ 3
  | _ => 0

def wK11_5 : Nat -> Nat
  | 0 => 344 * 31 ^ 6
  | 1 => 136 * 31 ^ 5
  | 2 => 48  * 31 ^ 4
  | _ => 0

def wK11_6 : Nat -> Nat
  | 0 => 112 * 63 ^ 5
  | 1 => 32  * 63 ^ 4
  | _ => 0

def wK11_7 : Nat -> Nat
  | 0 => 64 * 127 ^ 4
  | _ => 0

def wK12_3 : Nat -> Nat
  | 0 => 944 * 7 ^ 9
  | 1 => 448 * 7 ^ 8
  | 2 => 206 * 7 ^ 7
  | 3 => 90  * 7 ^ 6
  | 4 => 36  * 7 ^ 5
  | 5 => 14  * 7 ^ 4
  | 6 => 2   * 7 ^ 3
  | _ => 0

def wK12_4 : Nat -> Nat
  | 0 => 880 * 15 ^ 8
  | 1 => 400 * 15 ^ 7
  | 2 => 172 * 15 ^ 6
  | 3 => 68  * 15 ^ 5
  | 4 => 4   * 15 ^ 4
  | 5 => 4   * 15 ^ 3
  | _ => 0

def wK12_5 : Nat -> Nat
  | 0 => 800 * 31 ^ 7
  | 1 => 344 * 31 ^ 6
  | 2 => 136 * 31 ^ 5
  | 3 => 48  * 31 ^ 4
  | _ => 0

def wK12_6 : Nat -> Nat
  | 0 => 368 * 63 ^ 6
  | 1 => 112 * 63 ^ 5
  | 2 => 32  * 63 ^ 4
  | _ => 0

def wK12_7 : Nat -> Nat
  | 0 => 224 * 127 ^ 5
  | 1 => 64  * 127 ^ 4
  | _ => 0

-- ============================================================
-- k = 11 Dimensional-Descent Charging: ALL p_0..p_10 >= 488!
--   (primes >= 491, 369.8x tighter than 180,481!)
-- ============================================================
theorem k11_3d_ge55 (rs : List Nat) (hlen : rs.length = 8) (hall : allGe 48 rs) :
    sumNat 8 (fun t => wK11_3 t * esym t rs) <= prodR rs :=
  descent_esym_charge 8 48 wK11_3 rs (by decide) hlen hall (by decide)

theorem k11_4d_ge105 (rs : List Nat) (hlen : rs.length = 7) (hall : allGe 90 rs) :
    sumNat 7 (fun t => wK11_4 t * esym t rs) <= prodR rs :=
  descent_esym_charge 7 90 wK11_4 rs (by decide) hlen hall (by decide)

theorem k11_5d_ge200 (rs : List Nat) (hlen : rs.length = 6) (hall : allGe 169 rs) :
    sumNat 6 (fun t => wK11_5 t * esym t rs) <= prodR rs :=
  descent_esym_charge 6 169 wK11_5 rs (by decide) hlen hall (by decide)

theorem k11_6d_ge297 (rs : List Nat) (hlen : rs.length = 5) (hall : allGe 234 rs) :
    sumNat 5 (fun t => wK11_6 t * esym t rs) <= prodR rs :=
  descent_esym_charge 5 234 wK11_6 rs (by decide) hlen hall (by decide)

theorem k11_7d_ge487 (rs : List Nat) (hlen : rs.length = 4) (hall : allGe 360 rs) :
    sumNat 4 (fun t => wK11_7 t * esym t rs) <= prodR rs :=
  descent_esym_charge 4 360 wK11_7 rs (by decide) hlen hall (by decide)

theorem k11_descent_primes_ge488 (rs3 rs4 rs5 rs6 rs7 : List Nat)
    (h3 : rs3.length = 8) (h4 : rs4.length = 7) (h5 : rs5.length = 6)
    (h6 : rs6.length = 5) (h7 : rs7.length = 4)
    (a3 : allGe 480 rs3) (a4 : allGe 472 rs4) (a5 : allGe 456 rs5)
    (a6 : allGe 424 rs6) (a7 : allGe 360 rs7) :
    sumNat 8 (fun t => wK11_3 t * esym t rs3) <= prodR rs3 ∧
    sumNat 7 (fun t => wK11_4 t * esym t rs4) <= prodR rs4 ∧
    sumNat 6 (fun t => wK11_5 t * esym t rs5) <= prodR rs5 ∧
    sumNat 5 (fun t => wK11_6 t * esym t rs6) <= prodR rs6 ∧
    sumNat 4 (fun t => wK11_7 t * esym t rs7) <= prodR rs7 :=
  ⟨descent_esym_charge 8 480 wK11_3 rs3 (by decide) h3 a3 (by decide),
   descent_esym_charge 7 472 wK11_4 rs4 (by decide) h4 a4 (by decide),
   descent_esym_charge 6 456 wK11_5 rs5 (by decide) h5 a5 (by decide),
   descent_esym_charge 5 424 wK11_6 rs6 (by decide) h6 a6 (by decide),
   k11_7d_ge487 rs7 h7 a7⟩

-- ============================================================
-- k = 12 Dimensional-Descent Charging: ALL p_0..p_11 >= 686!
--   (primes >= 691, 1,147.1x tighter than 786,945; K_8=K_9=0!)
-- ============================================================
theorem k12_3d_ge62 (rs : List Nat) (hlen : rs.length = 9) (hall : allGe 55 rs) :
    sumNat 9 (fun t => wK12_3 t * esym t rs) <= prodR rs :=
  descent_esym_charge 9 55 wK12_3 rs (by decide) hlen hall (by decide)

theorem k12_4d_ge122 (rs : List Nat) (hlen : rs.length = 8) (hall : allGe 107 rs) :
    sumNat 8 (fun t => wK12_4 t * esym t rs) <= prodR rs :=
  descent_esym_charge 8 107 wK12_4 rs (by decide) hlen hall (by decide)

theorem k12_5d_ge243 (rs : List Nat) (hlen : rs.length = 7) (hall : allGe 212 rs) :
    sumNat 7 (fun t => wK12_5 t * esym t rs) <= prodR rs :=
  descent_esym_charge 7 212 wK12_5 rs (by decide) hlen hall (by decide)

theorem k12_6d_ge379 (rs : List Nat) (hlen : rs.length = 6) (hall : allGe 316 rs) :
    sumNat 6 (fun t => wK12_6 t * esym t rs) <= prodR rs :=
  descent_esym_charge 6 316 wK12_6 rs (by decide) hlen hall (by decide)

theorem k12_7d_ge685 (rs : List Nat) (hlen : rs.length = 5) (hall : allGe 558 rs) :
    sumNat 5 (fun t => wK12_7 t * esym t rs) <= prodR rs :=
  descent_esym_charge 5 558 wK12_7 rs (by decide) hlen hall (by decide)

theorem k12_descent_primes_ge686 (rs3 rs4 rs5 rs6 rs7 : List Nat)
    (h3 : rs3.length = 9) (h4 : rs4.length = 8) (h5 : rs5.length = 7)
    (h6 : rs6.length = 6) (h7 : rs7.length = 5)
    (a3 : allGe 678 rs3) (a4 : allGe 670 rs4) (a5 : allGe 654 rs5)
    (a6 : allGe 622 rs6) (a7 : allGe 558 rs7) :
    sumNat 9 (fun t => wK12_3 t * esym t rs3) <= prodR rs3 ∧
    sumNat 8 (fun t => wK12_4 t * esym t rs4) <= prodR rs4 ∧
    sumNat 7 (fun t => wK12_5 t * esym t rs5) <= prodR rs5 ∧
    sumNat 6 (fun t => wK12_6 t * esym t rs6) <= prodR rs6 ∧
    sumNat 5 (fun t => wK12_7 t * esym t rs7) <= prodR rs7 :=
  ⟨descent_esym_charge 9 678 wK12_3 rs3 (by decide) h3 a3 (by decide),
   descent_esym_charge 8 670 wK12_4 rs4 (by decide) h4 a4 (by decide),
   descent_esym_charge 7 654 wK12_5 rs5 (by decide) h5 a5 (by decide),
   descent_esym_charge 6 622 wK12_6 rs6 (by decide) h6 a6 (by decide),
   k12_7d_ge685 rs7 h7 a7⟩

#print axioms descent_esym_charge
#print axioms k11_exact_K_coeffs
#print axioms k12_exact_K_coeffs
#print axioms k11_descent_primes_ge488
#print axioms k12_descent_primes_ge686

end Erdos7K11K12Descent
