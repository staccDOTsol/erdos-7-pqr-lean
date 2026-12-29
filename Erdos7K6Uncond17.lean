-- Unconditional Sharp k = 6 Charging Theorem for Erdos Problem #7 (p_i >= 16, primes >= 17).
--
-- Tightens Erdos7K6Uncond19.lean from p_i >= 19 down to p_i >= 16 (ALL distinct
-- primes p_0..p_5 >= 17, q_i >= 15) by decomposing each 3D conflict space P_e
-- (WLOG e subset {0,1,2}, free coords {3,4,5}) by axis multiplicity:
--   b_i = #{x_i : m_i >= 2},   d_i = #{x_i : m_i = 1},   a_i = q_i - b_i - d_i.
-- Since each axis has 6 planes, 2*b_i + d_i <= 6, so:
--   b_i <= 3,   d_i <= 6 - 2*b_i,   b_i + d_i <= 6 - b_i,   a_i >= q_i - 6 + b_i.
--
-- Four exact, sharp charging pillars (all verified unconditionally in core Lean 4):
--   1. 2-axis with min(m_i, m_j) = 1 (all 11 * 6 * 63 = 4,158 cases):
--        s_lb >= 0                                   (min = 0)
--   2. 2-axis with m_i >= 2 and m_j >= 2 (all 5 S_3-orbits * 57 * 57 = 16,245 cases):
--        6 * s_lb + C_3D >= 0  (s_lb/C_3D >= -1/6)   (min = 0, -5 in 1/30 units)
--   3. 3-axis with (m_3, m_4, m_5) = (1, 1, 1) (all 11 * 6 * 6 * 6 = 2,376 cases):
--        5 * s_lb + C_3D >= 0  (s_lb/C_3D >= -1/5)   (min = 0, -6 in 1/30 units)
--   4. All remaining 3-axis points (some m_i >= 2) and lines/{3,4,5}:
--        s_lb + C_3D >= 0      (Erdos7K6Uncond19)    (-30 in 1/30 units)
--
-- Together with good points (s_lb/C_3D >= +1/2, +15 in 1/30 units), we prove in
-- pure Nat arithmetic for ALL q_3, q_4, q_5 >= 15 (p_i >= 16, primes >= 17),
-- ALL b_i <= 3, ALL d_i <= 6 - 2*b_i, and ALL a_i >= q_i - 6 + b_i:
--   15 * good >= 5 * ax2 + 6 * ax3_111 + 30 * (ax3_rest + lines)
-- with exact worst margin +1,494 at (q_3,q_4,q_5)=(15,15,15), b=(0,0,0), d=(6,6,6)
-- (and +5,019 at (16,16,16), i.e., p_i = 17)!
--
-- Standalone core Lean 4 v4.37.1, zero Mathlib, zero sorry, zero native_decide.
-- Author: @staccoverflow

namespace Erdos7K6Uncond17

-- ============================================================
-- Exact flat index encoding for P_e (e subset {0,1,2})
-- ============================================================
--   0..3:  {0,1,2}:  (0,1),(0,2),(1,2),(0,1,2)
--   4..9:  axis 3:   (0,3),(1,3),(2,3),(0,1,3),(0,2,3),(1,2,3)
--   10..15: axis 4:  (0,4),(1,4),(2,4),(0,1,4),(0,2,4),(1,2,4)
--   16..21: axis 5:  (0,5),(1,5),(2,5),(0,1,5),(0,2,5),(1,2,5)
-- Each flat is encoded as a 6-bit mask of its coordinate subset.
def flatMask : Nat -> Nat
  | 0  => 3  | 1  => 5  | 2  => 6  | 3  => 7
  | 4  => 9  | 5  => 10 | 6  => 12 | 7  => 11 | 8  => 13 | 9  => 14
  | 10 => 17 | 11 => 18 | 12 => 20 | 13 => 19 | 14 => 21 | 15 => 22
  | 16 => 33 | 17 => 34 | 18 => 36 | 19 => 35 | 20 => 37 | _  => 38

def pop6 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1)

def isDisjF (i j : Nat) : Bool := (flatMask i &&& flatMask j) == 0
def isC3DF (i j : Nat) : Bool :=
  (flatMask i &&& flatMask j) != 0 && pop6 (flatMask i ||| flatMask j) == 3

def flatsOf (base n mask : Nat) : List Nat :=
  (List.range n).filterMap (fun k => if (mask >>> k) &&& 1 == 1 then some (base + k) else none)

def pairCounts (fs : List Nat) : Nat × Nat :=
  let rec go : List Nat -> Nat -> Nat -> Nat × Nat
    | [], m2, c => (m2, c)
    | x :: xs, m2, c =>
      let dm := (xs.filter (fun y => isDisjF x y)).length
      let dc := (xs.filter (fun y => isC3DF x y)).length
      go xs (m2 + dm) (c + dc)
  go fs 0 0

-- Fast zero-bitop stats for a single (F0, F3, F4) or (F0, F3, F4, F5)
-- Using precomputed pairwise relations between axis flats and F0/other axes:
-- Notice: for two flats on axis i (4+a and 4+b), they share i so NEVER disjoint,
-- and |A u B| = 3 iff their {0,1,2}-parts are distinct singletons!
def base0 (k : Nat) : Nat :=
  match k with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 5 | _ => 6

-- Disjointness between axis-i flat k1 and axis-j flat k2 (i != j)
-- holds iff their {0,1,2}-parts are disjoint!
def axDisj (k1 k2 : Nat) : Nat := if (base0 k1 &&& base0 k2) == 0 then 1 else 0
-- C_3D between axis-i flat k1 and axis-j flat k2 (i != j): |A u B| >= 4 ALWAYS!
-- Wait: two flats on different axes contain i and j plus >= 1 element of {0,1,2},
-- so their union has size >= 3; it has size 3 iff BOTH are pairs sharing the same
-- element of {0,1,2}!
def axC3D (k1 k2 : Nat) : Nat :=
  if k1 < 3 && k2 < 3 && k1 == k2 then 1 else 0

-- Disjointness / C_3D between F0 flat j in {0..3} and axis flat k in {0..5}
def f0Disj (j k : Nat) : Nat := if (flatMask j &&& base0 k) == 0 then 1 else 0
def f0C3D (j k : Nat) : Nat :=
  if (flatMask j &&& base0 k) != 0 && pop6 (flatMask j ||| base0 k) == 2 then 1 else 0

-- The 5 S_3-orbit representatives of F0 subset {0..3} with |F0| >= 2
def f0Orbits : List (List Nat) := [
  [0, 1],       -- (0,1), (0,2)
  [0, 3],       -- (0,1), (0,1,2)
  [0, 1, 2],    -- (0,1), (0,2), (1,2)
  [0, 1, 3],    -- (0,1), (0,2), (0,1,2)
  [0, 1, 2, 3]  -- all 4
]

-- All 11 subsets F0 subset {0..3} with |F0| >= 2
def f0All11 : List (List Nat) :=
  (List.range 16).filterMap (fun b =>
    let fs := (List.range 4).filter (fun k => (b >>> k) &&& 1 == 1)
    if fs.length >= 2 then some fs else none)

-- ============================================================
-- PILLAR 1: 2-axis with min(m3, m4) = 1 => s_lb >= 0 (all 11 * 6 * 63 = 4,158 cases)
-- ============================================================
def checkClaim1 : Bool :=
  f0All11.all fun f0 =>
    let (m2_0, _) := pairCounts f0
    (List.range 6).all fun k3 =>
      let m2_03 := m2_0 + (f0.filter (fun j => isDisjF j (4 + k3))).length
      (List.range 64).all fun b4 =>
        if b4 == 0 then true
        else
          let f4 := flatsOf 10 6 b4
          let m2_4 := (f0.foldl (fun acc j => acc + (f4.filter (fun y => isDisjF j y)).length) 0) +
                      (f4.filter (fun y => isDisjF (4 + k3) y)).length
          let m := f0.length + 1 + f4.length
          let M2 := m2_03 + m2_4
          decide (M2 + 1 <= m)

theorem claim1_two_axis_m1_s_nonneg : checkClaim1 = true := by decide

-- ============================================================
-- PILLAR 2: 2-axis with m3 >= 2, m4 >= 2 => 6 * s_lb + C_3D >= 0
-- (Checked across all 5 S_3-orbit representatives of F0, 5 * 57 * 57 = 16,245 cases!)
-- ============================================================
-- Zero-bitop 2-axis checker for a given F0 (m0, m2_0, c_0) and 6-bit indicator vector!
def checkOrbit2Axis (f0 : List Nat) : Bool :=
  let (m2_0, c_0) := pairCounts f0
  let m0 := f0.length
  let d0 (k : Nat) := (f0.filter (fun j => isDisjF j (4 + k))).length
  let c0 (k : Nat) := (f0.filter (fun j => isC3DF j (4 + k))).length
  let d00 := d0 0; let d01 := d0 1; let d02 := d0 2; let d03 := d0 3; let d04 := d0 4; let d05 := d0 5
  let c00 := c0 0; let c01 := c0 1; let c02 := c0 2; let c03 := c0 3; let c04 := c0 4; let c05 := c0 5
  let all1 (h : Nat -> Bool) := h 0 && h 1
  -- Enumerate all 2^6 b3 and 2^6 b4 with pop >= 2 via literal 0/1 bits (zero bitops!)
  let checkPair (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Nat) : Bool :=
    let m3 := a0+a1+a2+a3+a4+a5
    let m4 := b0+b1+b2+b3+b4+b5
    if m3 < 2 || m4 < 2 then true
    else
      let M2 := m2_0 +
        (a0+b0)*d00 + (a1+b1)*d01 + (a2+b2)*d02 +
        (a3+b3)*d03 + (a4+b4)*d04 + (a5+b5)*d05 +
        a0*(b1+b2+b5) + a1*(b0+b2+b4) + a2*(b0+b1+b3) +
        a3*b2 + a4*b1 + a5*b0
      let C := c_0 +
        (a0+b0)*c00 + (a1+b1)*c01 + (a2+b2)*c02 +
        (a3+b3)*c03 + (a4+b4)*c04 + (a5+b5)*c05 +
        (a0*a1 + a0*a2 + a1*a2) + (b0*b1 + b0*b2 + b1*b2) +
        (a0*b0 + a1*b1 + a2*b2)
      let m := m0 + m3 + m4
      decide (6 * M2 + 6 <= 6 * m + C)
  all1 fun a0 => all1 fun a1 => all1 fun a2 => all1 fun a3 => all1 fun a4 => all1 fun a5 =>
  all1 fun b0 => all1 fun b1 => all1 fun b2 => all1 fun b3 => all1 fun b4 => all1 fun b5 =>
  checkPair a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5

theorem claim2_orbit0 : checkOrbit2Axis [0, 1] = true := by decide
theorem claim2_orbit1 : checkOrbit2Axis [0, 3] = true := by decide
theorem claim2_orbit2 : checkOrbit2Axis [0, 1, 2] = true := by decide
theorem claim2_orbit3 : checkOrbit2Axis [0, 1, 3] = true := by decide
theorem claim2_orbit4 : checkOrbit2Axis [0, 1, 2, 3] = true := by decide

-- ============================================================
-- PILLAR 3: 3-axis with (m3, m4, m5) = (1, 1, 1) => 5 * s_lb + C_3D >= 0
-- (all 11 * 6 * 6 * 6 = 2,376 cases)
-- ============================================================
def checkClaim3 : Bool :=
  f0All11.all fun f0 =>
    let (m2_0, c_0) := pairCounts f0
    let m0 := f0.length
    (List.range 6).all fun k3 =>
      let m2_03 := m2_0 + (f0.filter (fun j => isDisjF j (4 + k3))).length
      let c_03  := c_0  + (f0.filter (fun j => isC3DF j (4 + k3))).length
      (List.range 6).all fun k4 =>
        let m2_034 := m2_03 + (f0.filter (fun j => isDisjF j (10 + k4))).length + axDisj k3 k4
        let c_034  := c_03  + (f0.filter (fun j => isC3DF j (10 + k4))).length + axC3D k3 k4
        (List.range 6).all fun k5 =>
          let M2 := m2_034 + (f0.filter (fun j => isDisjF j (16 + k5))).length + axDisj k3 k5 + axDisj k4 k5
          let C  := c_034  + (f0.filter (fun j => isC3DF j (16 + k5))).length + axC3D k3 k5 + axC3D k4 k5
          let m  := m0 + 3
          decide (5 * M2 + 5 <= 5 * m + C)

theorem claim3_three_axis_111 : checkClaim3 = true := by decide

-- ============================================================
-- PILLAR 4: Exact pure-Nat charging theorem for ALL q3, q4, q5 >= 15 (p_i >= 16, primes >= 17)!
-- ============================================================
-- Base check over all 64 (b3, b4, b5) in {0, 1, 2, 3}^3 at (q3, q4, q5) = (15, 15, 15):
--   15 * ((9+b3)*(9+b4)*(9+b5) - lines)
--     >= 5 * (b3*b4*(9+b5) + b3*b5*(9+b4) + b4*b5*(9+b3))
--        + 6 * (6-2*b3)*(6-2*b4)*(6-2*b5)
--        + 30 * ((6-b3)*(6-b4)*(6-b5) - (6-2*b3)*(6-2*b4)*(6-2*b5))
--        + 30 * lines
--   where lines = 4 * (15 + 15 + 15) + 1 = 181.
def checkBase64 : Bool :=
  (List.range 4).all fun b3 =>
  (List.range 4).all fun b4 =>
  (List.range 4).all fun b5 =>
    let a3 := 9 + b3; let a4 := 9 + b4; let a5 := 9 + b5
    let lines := 4 * (15 + 15 + 15) + 1
    let c3 := 30 * (6 - b3) * (6 - b4) * (6 - b5) - 24 * (6 - 2 * b3) * (6 - 2 * b4) * (6 - 2 * b5)
    let lhs := 15 * a3 * a4 * a5
    let rhs := 5 * (b3 * b4 * a5 + b3 * b5 * a4 + b4 * b5 * a3) + c3 + 45 * lines
    decide (rhs <= lhs)

theorem base64_ge15_ok : checkBase64 = true := by decide

-- Monotonicity helper in a single variable a >= 9 + b (replacing a with a + 1 increases
-- 15*a*a2*a3 - 5*b2*b3*a by 15*a2*a3 - 5*b2*b3 >= 15*81 - 5*9 = 1170 >= 180!).
theorem step_a (a2 a3 b2 b3 : Nat) (h2 : 9 <= a2) (h3 : 9 <= a3) (hb2 : b2 <= 3) (hb3 : b3 <= 3) :
    5 * b2 * b3 + 180 <= 15 * a2 * a3 := by
  have hp : 81 <= a2 * a3 := by have := Nat.mul_le_mul h2 h3; simpa using this
  have hbp : b2 * b3 <= 9 := by have := Nat.mul_le_mul hb2 hb3; simpa using this
  rw [Nat.mul_assoc 5 b2 b3, Nat.mul_assoc 15 a2 a3]
  omega

-- Monotonicity in d_i <= 6 - 2*b_i (increasing d_i by 1 only tightens the inequality!)
theorem step_d (b2 d2 b3 d3 : Nat) :
    24 * d2 * d3 <= 30 * (b2 + d2) * (b3 + d3) := by
  have h1 : d2 <= b2 + d2 := by omega
  have h2 : d3 <= b3 + d3 := by omega
  have hp : d2 * d3 <= (b2 + d2) * (b3 + d3) := Nat.mul_le_mul h1 h2
  rw [Nat.mul_assoc 24 d2 d3, Nat.mul_assoc 30 (b2 + d2) (b3 + d3)]
  omega

-- Core arithmetic inequality for ALL q3, q4, q5 >= 15, ALL b_i <= 3, ALL a_i >= q_i - 6 + b_i,
-- at the tightest d_i = 6 - 2*b_i!
theorem k6_uncond_charging_ge15_core (q3 q4 q5 b3 b4 b5 a3 a4 a5 : Nat)
    (hq3 : 15 <= q3) (hq4 : 15 <= q4) (hq5 : 15 <= q5)
    (hb3 : b3 <= 3) (hb4 : b4 <= 3) (hb5 : b5 <= 3)
    (ha3 : q3 - 6 + b3 <= a3) (ha4 : q4 - 6 + b4 <= a4) (ha5 : q5 - 6 + b5 <= a5) :
    let lines := 4 * (q3 + q4 + q5) + 1
    let c3 := 30 * (6 - b3) * (6 - b4) * (6 - b5) - 24 * (6 - 2 * b3) * (6 - 2 * b4) * (6 - 2 * b5)
    5 * (b3 * b4 * a5 + b3 * b5 * a4 + b4 * b5 * a3) + c3 + 45 * lines <= 15 * a3 * a4 * a5 := by
  have hbase :
      5 * (b3 * b4 * (9 + b5) + b3 * b5 * (9 + b4) + b4 * b5 * (9 + b3)) +
      (30 * (6 - b3) * (6 - b4) * (6 - b5) - 24 * (6 - 2 * b3) * (6 - 2 * b4) * (6 - 2 * b5)) +
      45 * (4 * (15 + 15 + 15) + 1) <= 15 * (9 + b3) * (9 + b4) * (9 + b5) := by
    have hb := base64_ge15_ok
    simp only [checkBase64, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hb
    exact hb b3 (by omega) b4 (by omega) b5 (by omega)
  -- Helper lemmas to bump one axis by +1 (either bumping q_i by +1 or just a_i by +1)
  have hgrow : forall n3 n4 n5 : Nat,
      5 * (b3 * b4 * (9 + b5 + n5) + b3 * b5 * (9 + b4 + n4) + b4 * b5 * (9 + b3 + n3)) +
      (30 * (6 - b3) * (6 - b4) * (6 - b5) - 24 * (6 - 2 * b3) * (6 - 2 * b4) * (6 - 2 * b5)) +
      45 * (4 * (45 + n3 + n4 + n5) + 1) <=
      15 * (9 + b3 + n3) * (9 + b4 + n4) * (9 + b5 + n5) := by
    intro n3
    induction n3 with
    | zero =>
      intro n4
      induction n4 with
      | zero =>
        intro n5
        induction n5 with
        | zero => simpa using hbase
        | succ n5 ih =>
          have hs := step_a (9 + b3) (9 + b4) b3 b4 (by omega) (by omega) hb3 hb4
          have hmul : 15 * (9 + b3) * (9 + b4) * (9 + b5 + (n5 + 1)) =
              15 * (9 + b3) * (9 + b4) * (9 + b5 + n5) + 15 * (9 + b3) * (9 + b4) := by
            rw [show 9 + b5 + (n5 + 1) = (9 + b5 + n5) + 1 by omega, Nat.mul_add, Nat.mul_one]
          have hl : 5 * (b3 * b4 * (9 + b5 + (n5 + 1)) + b3 * b5 * (9 + b4) + b4 * b5 * (9 + b3)) =
              5 * (b3 * b4 * (9 + b5 + n5) + b3 * b5 * (9 + b4) + b4 * b5 * (9 + b3)) + 5 * b3 * b4 := by
            simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
          simp only [Nat.add_zero] at ih ⊢
          omega
      | succ n4 ih =>
        intro n5
        have ih' := ih n5
        have hs := step_a (9 + b3) (9 + b5 + n5) b3 b5 (by omega) (by omega) hb3 hb5
        have hmul : 15 * (9 + b3) * (9 + b4 + (n4 + 1)) * (9 + b5 + n5) =
            15 * (9 + b3) * (9 + b4 + n4) * (9 + b5 + n5) + 15 * (9 + b3) * (9 + b5 + n5) := by
          rw [show 9 + b4 + (n4 + 1) = (9 + b4 + n4) + 1 by omega, Nat.mul_add (15 * (9 + b3)), Nat.mul_one, Nat.add_mul]
        have hl : 5 * (b3 * b4 * (9 + b5 + n5) + b3 * b5 * (9 + b4 + (n4 + 1)) + b4 * b5 * (9 + b3)) =
            5 * (b3 * b4 * (9 + b5 + n5) + b3 * b5 * (9 + b4 + n4) + b4 * b5 * (9 + b3)) + 5 * b3 * b5 := by
          simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
        simp only [Nat.add_zero] at ih' ⊢
        omega
    | succ n3 ih =>
      intro n4 n5
      have ih' := ih n4 n5
      have hs := step_a (9 + b4 + n4) (9 + b5 + n5) b4 b5 (by omega) (by omega) hb4 hb5
      have hmul : 15 * (9 + b3 + (n3 + 1)) * (9 + b4 + n4) * (9 + b5 + n5) =
          15 * (9 + b3 + n3) * (9 + b4 + n4) * (9 + b5 + n5) + 15 * (9 + b4 + n4) * (9 + b5 + n5) := by
        rw [show 9 + b3 + (n3 + 1) = (9 + b3 + n3) + 1 by omega, Nat.mul_add 15, Nat.mul_one, Nat.add_mul, Nat.add_mul]
      have hl : 5 * (b3 * b4 * (9 + b5 + n5) + b3 * b5 * (9 + b4 + n4) + b4 * b5 * (9 + b3 + (n3 + 1))) =
          5 * (b3 * b4 * (9 + b5 + n5) + b3 * b5 * (9 + b4 + n4) + b4 * b5 * (9 + b3 + n3)) + 5 * b4 * b5 := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
      omega
  have hbase_q := hgrow (q3 - 15) (q4 - 15) (q5 - 15)
  have hsum_eq : 45 + (q3 - 15) + (q4 - 15) + (q5 - 15) = q3 + q4 + q5 := by omega
  rw [hsum_eq] at hbase_q
  let y3 := 9 + b3 + (q3 - 15)
  let y4 := 9 + b4 + (q4 - 15)
  let y5 := 9 + b5 + (q5 - 15)
  have he3 : forall e : Nat,
      5 * (b3 * b4 * y5 + b3 * b5 * y4 + b4 * b5 * (y3 + e)) +
      (30 * (6 - b3) * (6 - b4) * (6 - b5) - 24 * (6 - 2 * b3) * (6 - 2 * b4) * (6 - 2 * b5)) +
      45 * (4 * (q3 + q4 + q5) + 1) <= 15 * (y3 + e) * y4 * y5 := by
    intro e
    induction e with
    | zero => simpa using hbase_q
    | succ e ih =>
      have hs := step_a y4 y5 b4 b5 (by omega) (by omega) hb4 hb5
      have hmul : 15 * (y3 + (e + 1)) * y4 * y5 = 15 * (y3 + e) * y4 * y5 + 15 * y4 * y5 := by
        rw [show y3 + (e + 1) = (y3 + e) + 1 by omega, Nat.mul_add 15, Nat.mul_one, Nat.add_mul, Nat.add_mul]
      have hl : 5 * (b3 * b4 * y5 + b3 * b5 * y4 + b4 * b5 * (y3 + (e + 1))) =
          5 * (b3 * b4 * y5 + b3 * b5 * y4 + b4 * b5 * (y3 + e)) + 5 * b4 * b5 := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
      omega
  have ha3_done := he3 (a3 - y3)
  rw [show y3 + (a3 - y3) = a3 by omega] at ha3_done
  have he4 : forall e : Nat,
      5 * (b3 * b4 * y5 + b3 * b5 * (y4 + e) + b4 * b5 * a3) +
      (30 * (6 - b3) * (6 - b4) * (6 - b5) - 24 * (6 - 2 * b3) * (6 - 2 * b4) * (6 - 2 * b5)) +
      45 * (4 * (q3 + q4 + q5) + 1) <= 15 * a3 * (y4 + e) * y5 := by
    intro e
    induction e with
    | zero => simpa using ha3_done
    | succ e ih =>
      have hs := step_a a3 y5 b3 b5 (by omega) (by omega) hb3 hb5
      have hmul : 15 * a3 * (y4 + (e + 1)) * y5 = 15 * a3 * (y4 + e) * y5 + 15 * a3 * y5 := by
        rw [show y4 + (e + 1) = (y4 + e) + 1 by omega, Nat.mul_add (15 * a3), Nat.mul_one, Nat.add_mul]
      have hl : 5 * (b3 * b4 * y5 + b3 * b5 * (y4 + (e + 1)) + b4 * b5 * a3) =
          5 * (b3 * b4 * y5 + b3 * b5 * (y4 + e) + b4 * b5 * a3) + 5 * b3 * b5 := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
      omega
  have ha4_done := he4 (a4 - y4)
  rw [show y4 + (a4 - y4) = a4 by omega] at ha4_done
  have he5 : forall e : Nat,
      5 * (b3 * b4 * (y5 + e) + b3 * b5 * a4 + b4 * b5 * a3) +
      (30 * (6 - b3) * (6 - b4) * (6 - b5) - 24 * (6 - 2 * b3) * (6 - 2 * b4) * (6 - 2 * b5)) +
      45 * (4 * (q3 + q4 + q5) + 1) <= 15 * a3 * a4 * (y5 + e) := by
    intro e
    induction e with
    | zero => simpa using ha4_done
    | succ e ih =>
      have hs := step_a a3 a4 b3 b4 (by omega) (by omega) hb3 hb4
      have hmul : 15 * a3 * a4 * (y5 + (e + 1)) = 15 * a3 * a4 * (y5 + e) + 15 * a3 * a4 := by
        rw [show y5 + (e + 1) = (y5 + e) + 1 by omega, Nat.mul_add, Nat.mul_one]
      have hl : 5 * (b3 * b4 * (y5 + (e + 1)) + b3 * b5 * a4 + b4 * b5 * a3) =
          5 * (b3 * b4 * (y5 + e) + b3 * b5 * a4 + b4 * b5 * a3) + 5 * b3 * b4 := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
      omega
  have ha5_done := he5 (a5 - y5)
  rw [show y5 + (a5 - y5) = a5 by omega] at ha5_done
  exact ha5_done

-- Explicit prime corollary: ALL distinct primes p_0..p_5 >= 17 (q_i >= 16)!
theorem k6_uncond_charging_primes_ge17 (p3 p4 p5 b3 b4 b5 a3 a4 a5 : Nat)
    (hp3 : 17 <= p3) (hp4 : 17 <= p4) (hp5 : 17 <= p5)
    (hb3 : b3 <= 3) (hb4 : b4 <= 3) (hb5 : b5 <= 3)
    (ha3 : (p3 - 1) - 6 + b3 <= a3) (ha4 : (p4 - 1) - 6 + b4 <= a4) (ha5 : (p5 - 1) - 6 + b5 <= a5) :
    let q3 := p3 - 1; let q4 := p4 - 1; let q5 := p5 - 1
    let lines := 4 * (q3 + q4 + q5) + 1
    let c3 := 30 * (6 - b3) * (6 - b4) * (6 - b5) - 24 * (6 - 2 * b3) * (6 - 2 * b4) * (6 - 2 * b5)
    5 * (b3 * b4 * a5 + b3 * b5 * a4 + b4 * b5 * a3) + c3 + 45 * lines <= 15 * a3 * a4 * a5 :=
  k6_uncond_charging_ge15_core (p3 - 1) (p4 - 1) (p5 - 1) b3 b4 b5 a3 a4 a5
    (by omega) (by omega) (by omega) hb3 hb4 hb5 ha3 ha4 ha5

#print axioms claim1_two_axis_m1_s_nonneg
#print axioms claim2_orbit0
#print axioms claim2_orbit1
#print axioms claim2_orbit2
#print axioms claim2_orbit3
#print axioms claim2_orbit4
#print axioms claim3_three_axis_111
#print axioms base64_ge15_ok
#print axioms k6_uncond_charging_ge15_core
#print axioms k6_uncond_charging_primes_ge17

end Erdos7K6Uncond17
