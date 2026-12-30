-- Bell(6) coefficient checks at Q = 9 and an affine inequality for q3,q4,q5 >= 9.
-- verify_k6_ge9_bell6.cpp uses all 203 full partitions of six labels on
-- each axis, with independent P3/P4 minima per slice. These are relaxed
-- bounds, without a claim that one configuration realizes the minima.
-- To apply the inequality to configurations one still needs the orbit and
-- partition reduction (including missing planes), the extension from Q = 9
-- to unequal axes, and the total loss bound including overlapping lines.
-- Author: @staccoverflow

namespace Erdos7K6Uncond11

def SCALE : Nat := 10000

structure OrbitCert where
  mask         : Nat
  name         : String
  lb3d_q9      : Nat
  freeSlice_q9 : Nat  -- minimum for g5 = 0
  worstRow1D   : Nat  -- minimum over g5 and one axis partition
  worstBr      : Nat  -- minimum floor-scaled base over all 64 g5 masks

def cert2Pairs    : OrbitCert := ⟨ 3, "2pairs",     4388872, 586662, 15353, 2500⟩
def certPairTri   : OrbitCert := ⟨ 9, "pair+tri",   5656782, 695380, 32220, 4444⟩
def cert3Pairs    : OrbitCert := ⟨ 7, "3pairs",     3170064, 412987,  9612, 1666⟩
def cert2PairsTri : OrbitCert := ⟨11, "2pairs+tri", 3767888, 464665, 20594, 3000⟩
def certAll4      : OrbitCert := ⟨15, "all4",       2787999, 345545, 13290, 2000⟩

def allCerts : List OrbitCert :=
  [cert2Pairs, certPairTri, cert3Pairs, cert2PairsTri, certAll4]

theorem orbit_keys :
    allCerts.map (fun c => (c.mask, c.name)) =
      [(3, "2pairs"), (9, "pair+tri"), (7, "3pairs"), (11, "2pairs+tri"), (15, "all4")] := by
  decide

-- Base, two increments, and positivity of the base ratio. The last check
-- concerns the external extension argument, not the affine inequality itself.
def checkOrbitCert (c : OrbitCert) : Bool :=
  decide (2 * (12 * 9 + 1) * SCALE <= c.lb3d_q9) &&
  decide (8 * SCALE <= 9 * c.worstRow1D) &&
  decide (8 * SCALE <= c.freeSlice_q9) &&
  decide (0 < c.worstBr)

theorem all_five_orbits_ok : allCerts.all checkOrbitCert = true := by decide

-- Only the displayed expression is being bounded for arbitrary axis lengths.
theorem k6_ge9_orbit_induction (c : OrbitCert) (hc : checkOrbitCert c = true)
    (q3 q4 q5 : Nat) (h3 : 9 <= q3) (h4 : 9 <= q4) (h5 : 9 <= q5) :
    let d3 := q3 - 9
    let d4 := q4 - 9
    let d5 := q5 - 9
    let lb3d := c.lb3d_q9 + d3 * (9 * c.worstRow1D) + d4 * (9 * c.worstRow1D) + d5 * c.freeSlice_q9
    2 * (4 * (q3 + q4 + q5) + 1) * SCALE <= lb3d := by
  simp only [checkOrbitCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3s⟩, _⟩ := hc
  dsimp only
  have hsum : q3 + q4 + q5 = 27 + (q3 - 9) + (q4 - 9) + (q5 - 9) := by omega
  have hline : 2 * (4 * (q3 + q4 + q5) + 1) * SCALE =
      2 * (12 * 9 + 1) * SCALE +
      (q3 - 9) * (8 * SCALE) + (q4 - 9) * (8 * SCALE) + (q5 - 9) * (8 * SCALE) := by
    rw [hsum]; dsimp only [SCALE]; omega
  have hm3 : (q3 - 9) * (8 * SCALE) <= (q3 - 9) * (9 * c.worstRow1D) :=
    Nat.mul_le_mul_left (q3 - 9) h2
  have hm4 : (q4 - 9) * (8 * SCALE) <= (q4 - 9) * (9 * c.worstRow1D) :=
    Nat.mul_le_mul_left (q4 - 9) h2
  have hm5 : (q5 - 9) * (8 * SCALE) <= (q5 - 9) * c.freeSlice_q9 :=
    Nat.mul_le_mul_left (q5 - 9) h3s
  rw [hline]
  omega

-- The arithmetic corollary uses only the three size hypotheses, without primality.
theorem k6_all_orbits_primes_ge11 (c : OrbitCert) (hmem : c ∈ allCerts)
    (p3 p4 p5 : Nat) (h3 : 11 <= p3) (h4 : 11 <= p4) (h5 : 11 <= p5) :
    let q3 := p3 - 1; let q4 := p4 - 1; let q5 := p5 - 1
    let lb3d := c.lb3d_q9 + (q3 - 9) * (9 * c.worstRow1D) +
                (q4 - 9) * (9 * c.worstRow1D) + (q5 - 9) * c.freeSlice_q9
    2 * (4 * (q3 + q4 + q5) + 1) * SCALE <= lb3d := by
  have hc : checkOrbitCert c = true := by
    have hall := all_five_orbits_ok
    rw [List.all_eq_true] at hall
    exact hall c hmem
  exact k6_ge9_orbit_induction c hc (p3 - 1) (p4 - 1) (p5 - 1) (by omega) (by omega) (by omega)

theorem k6_ge9_min_margin_all4 :
    2 * (12 * 9 + 1) * SCALE + 607999 = certAll4.lb3d_q9 ∧
    allCerts.any (fun c => c.name == "all4" && c.lb3d_q9 == certAll4.lb3d_q9) = true ∧
    allCerts.all (fun c => decide (certAll4.lb3d_q9 <= c.lb3d_q9)) = true := by
  decide

-- Neither bound on an actual sum follows from coefficient checks alone.
theorem ge9_nonneg (c : OrbitCert) (hmem : c ∈ allCerts)
    (q3 q4 q5 : Nat) (h3 : 9 <= q3) (h4 : 9 <= q4) (h5 : 9 <= q5)
    (planeSum loss : Int)
    (hplanes : ((c.lb3d_q9 + (q3 - 9) * (9 * c.worstRow1D) +
      (q4 - 9) * (9 * c.worstRow1D) + (q5 - 9) * c.freeSlice_q9 : Nat) : Int) <= planeSum)
    (hlines : loss <= ((2 * (4 * (q3 + q4 + q5) + 1) * SCALE : Nat) : Int)) :
    0 <= planeSum - loss := by
  have h := k6_ge9_orbit_induction c (List.all_eq_true.mp all_five_orbits_ok c hmem)
    q3 q4 q5 h3 h4 h5
  exact Int.sub_nonneg_of_le (Int.le_trans hlines (Int.le_trans (Int.ofNat_le.mpr h) hplanes))

#print axioms orbit_keys
#print axioms all_five_orbits_ok
#print axioms k6_ge9_orbit_induction
#print axioms k6_all_orbits_primes_ge11
#print axioms k6_ge9_min_margin_all4
#print axioms ge9_nonneg

end Erdos7K6Uncond11
