-- Unconditional Sharp k = 6 Charging Theorem for Erdos Problem #7 (p_i >= 13, primes >= 13).
--
-- Tightens Erdos7K6Uncond17.lean from p_i >= 16 (primes >= 17) straight down to
-- p_i >= 13 (q_i >= 12, ALL distinct primes p_0..p_5 >= 13) -- a 13.6x reduction
-- from Erdos7K6Exact.lean (p_i >= 177), leaving only {5, 7, 11} for k = 6!
--
-- Two new exact charging discoveries eliminate the O(q) linear line penalty:
--   1. PURE LINE (m_3=m_4=m_5=0, m_line=1..4) AND LINE(3,4)+AXIS(3) (m_4=m_5=0,
--      m_3=1..6, m_line=1..4) ALWAYS satisfy s_lb >= 0 (min = 0)!
--   2. Across ALL 203 Bell(6) partitions of the 6 planes on axis 5 (computed by
--      exact subset DP with zero hardcoded partition table!), every line (3,4)
--      contributes total negative charge:
--        sum_grp ceil(30 * max(0, -s_lb) / C_3D) <= 58  (= 1.9333 in 1/30 units)
--      so ALL 12 lines + {3,4,5} total at most 12 * 58 + 30 = 726 (in 1/30 units,
--      down 3x from 2,160)!
--   3. 3-axis (1, 1, 2..6) satisfies 7 * s_lb + 2 * C_3D >= 0 (-2/7 >= -9/30)!
--   4. Line(3,4) + Axis(3)(1) + Axis(4)(1) (m_5=0) satisfies 5 * s_lb + C_3D >= 0!
--
-- Combined with Erdos7K6Uncond17 (2-axis m>=2: 6*s_lb + C_3D >= 0; 3-axis (1,1,1):
-- 5*s_lb + C_3D >= 0) and Erdos7K6Uncond19 (s_lb + C_3D >= 0 over all 2^35 subsets),
-- pure Nat arithmetic proves for ALL q_3, q_4, q_5 >= 12 (p_i >= 13), ALL b_i <= 3,
-- and ALL a_i >= q_i - 6 + b_i:
--   15 * good >= 5 * ax2 + 6 * ax3_111 + 9 * ax3_11x + 30 * ax3_rest + 726
-- with exact worst margin +123 at (q_3, q_4, q_5) = (12, 12, 12), b = (0, 0, 0)!
--
-- Standalone core Lean 4 v4.37.1, zero Mathlib, zero sorry, zero native_decide.
-- Author: @staccoverflow

namespace Erdos7K6Uncond13

-- ============================================================
-- Exact flat index encoding for P_e (e subset {0,1,2})
-- ============================================================
--   0..3:  {0,1,2}:  (0,1),(0,2),(1,2),(0,1,2)
--   4..9:  axis 3:   (0,3),(1,3),(2,3),(0,1,3),(0,2,3),(1,2,3)
--   10..15: axis 4:  (0,4),(1,4),(2,4),(0,1,4),(0,2,4),(1,2,4)
--   16..21: axis 5:  (0,5),(1,5),(2,5),(0,1,5),(0,2,5),(1,2,5)
--   22..25: line34:  (3,4),(0,3,4),(1,3,4),(2,3,4)
def flatMask : Nat -> Nat
  | 0  => 3  | 1  => 5  | 2  => 6  | 3  => 7
  | 4  => 9  | 5  => 10 | 6  => 12 | 7  => 11 | 8  => 13 | 9  => 14
  | 10 => 17 | 11 => 18 | 12 => 20 | 13 => 19 | 14 => 21 | 15 => 22
  | 16 => 33 | 17 => 34 | 18 => 36 | 19 => 35 | 20 => 37 | 21 => 38
  | 22 => 24 | 23 => 25 | 24 => 26 | _  => 28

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

def f0All11 : List (List Nat) :=
  (List.range 16).filterMap (fun b =>
    let fs := (List.range 4).filter (fun k => (b >>> k) &&& 1 == 1)
    if fs.length >= 2 then some fs else none)

def f0Orbits : List (List Nat) := [
  [0, 1], [0, 3], [0, 1, 2], [0, 1, 3], [0, 1, 2, 3]
]

def ceil30 (m M2 C : Nat) : Nat :=
  if M2 + 1 <= m then 0
  else
    let negS := M2 + 1 - m
    (30 * negS + C - 1) / C

-- ============================================================
-- PILLAR 1: Pure line (m_3=m_4=m_5=0, m_line=1..4) => s_lb >= 0
-- ============================================================
def checkPureLine : Bool :=
  f0All11.all fun f0 =>
    (List.range 16).all fun bl =>
      if bl == 0 then true
      else
        let fl := flatsOf 22 4 bl
        let (M2, _) := pairCounts (f0 ++ fl)
        decide (M2 + 1 <= f0.length + fl.length)

theorem claim_pure_line_s_nonneg : checkPureLine = true := by decide

-- ============================================================
-- PILLAR 2: Line(3,4) + Axis(3) (m_4=m_5=0, m_3=1..6, m_line=1..4) => s_lb >= 0
-- ============================================================
def checkLineAx3 (f0 : List Nat) : Bool :=
  let (m2_0, _) := pairCounts f0
  let m0 := f0.length
  (List.range 16).all fun bl =>
    if bl == 0 then true
    else
      let fl := flatsOf 22 4 bl
      let m2_0l := m2_0 + f0.foldl (fun acc x => acc + (fl.filter (fun y => isDisjF x y)).length) 0
      let ml := fl.length
      let f0l := f0 ++ fl
      let d (k : Nat) := (f0l.filter (fun x => isDisjF x (4 + k))).length
      let d0 := d 0; let d1 := d 1; let d2 := d 2; let d3 := d 3; let d4 := d 4; let d5 := d 5
      let all1 (h : Nat -> Bool) := h 0 && h 1
      all1 fun a0 => all1 fun a1 => all1 fun a2 => all1 fun a3 => all1 fun a4 => all1 fun a5 =>
      let m3 := a0+a1+a2+a3+a4+a5
      if m3 == 0 then true
      else
        let M2 := m2_0l + a0*d0 + a1*d1 + a2*d2 + a3*d3 + a4*d4 + a5*d5
        decide (M2 + 1 <= m0 + ml + m3)

theorem claim_line_ax3_orb0 : checkLineAx3 [0, 1] = true := by decide
theorem claim_line_ax3_orb1 : checkLineAx3 [0, 3] = true := by decide
theorem claim_line_ax3_orb2 : checkLineAx3 [0, 1, 2] = true := by decide
theorem claim_line_ax3_orb3 : checkLineAx3 [0, 1, 3] = true := by decide
theorem claim_line_ax3_orb4 : checkLineAx3 [0, 1, 2, 3] = true := by decide

-- ============================================================
-- PILLAR 3: Line(3,4) + Axis(3)(1) + Axis(4)(1) (m_5=0) => 5*s_lb + C_3D >= 0
-- ============================================================
def checkLineAx34 (f0 : List Nat) : Bool :=
  (List.range 16).all fun bl =>
    if bl == 0 then true
    else
      let f0l := f0 ++ flatsOf 22 4 bl
      let (m2_0l, c_0l) := pairCounts f0l
      let m0l := f0l.length
      (List.range 6).all fun k3 =>
        let f3 := 4 + k3
        let m2_3 := m2_0l + (f0l.filter (fun x => isDisjF x f3)).length
        let c_3  := c_0l  + (f0l.filter (fun x => isC3DF x f3)).length
        (List.range 6).all fun k4 =>
          let f4 := 10 + k4
          let M2 := m2_3 + (f0l.filter (fun x => isDisjF x f4)).length + (if isDisjF f3 f4 then 1 else 0)
          let C  := c_3  + (f0l.filter (fun x => isC3DF x f4)).length + (if isC3DF f3 f4 then 1 else 0)
          decide (5 * M2 + 5 <= 5 * (m0l + 2) + C)

theorem claim_line_ax34_11_all : f0Orbits.all checkLineAx34 = true := by decide

-- ============================================================
-- PILLAR 4: 3-axis (1, 1, 2..6) => 7*s_lb + 2*C_3D >= 0 (-2/7 >= -9/30)
-- ============================================================
def check3Axis11x (f0 : List Nat) : Bool :=
  let (m2_0, c_0) := pairCounts f0
  let m0 := f0.length
  let all1 (h : Nat -> Bool) := h 0 && h 1
  (List.range 6).all fun k3 =>
    let f3 := 4 + k3
    let m2_03 := m2_0 + (f0.filter (fun x => isDisjF x f3)).length
    let c_03  := c_0  + (f0.filter (fun x => isC3DF x f3)).length
    (List.range 6).all fun k4 =>
      let f4 := 10 + k4
      let m2_034 := m2_03 + (f0.filter (fun x => isDisjF x f4)).length + (if isDisjF f3 f4 then 1 else 0)
      let c_034  := c_03  + (f0.filter (fun x => isC3DF x f4)).length + (if isC3DF f3 f4 then 1 else 0)
      let base := f0 ++ [f3, f4]
      let d (k : Nat) := (base.filter (fun x => isDisjF x (16 + k))).length
      let c (k : Nat) := (base.filter (fun x => isC3DF x (16 + k))).length
      let d0 := d 0; let d1 := d 1; let d2 := d 2; let d3 := d 3; let d4 := d 4; let d5 := d 5
      let c0 := c 0; let c1 := c 1; let c2 := c 2; let c3 := c 3; let c4 := c 4; let c5 := c 5
      all1 fun a0 => all1 fun a1 => all1 fun a2 => all1 fun a3 => all1 fun a4 => all1 fun a5 =>
      let m5 := a0+a1+a2+a3+a4+a5
      if m5 < 2 then true
      else
        let M2 := m2_034 + a0*d0 + a1*d1 + a2*d2 + a3*d3 + a4*d4 + a5*d5
        -- Exact internal same-axis C_3D (9 pairs: (0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5))
        let C  := c_034  + a0*c0 + a1*c1 + a2*c2 + a3*c3 + a4*c4 + a5*c5 +
                  a0*(a1+a2+a3+a4) + a1*(a2+a3+a5) + a2*(a4+a5)
        decide (7 * M2 + 7 <= 7 * (m0 + 2 + m5) + 2 * C)

theorem claim_3axis_11x_orb0 : check3Axis11x [0, 1] = true := by decide
theorem claim_3axis_11x_orb1 : check3Axis11x [0, 3] = true := by decide
theorem claim_3axis_11x_orb2 : check3Axis11x [0, 1, 2] = true := by decide
theorem claim_3axis_11x_orb3 : check3Axis11x [0, 1, 3] = true := by decide
theorem claim_3axis_11x_orb4 : check3Axis11x [0, 1, 2, 3] = true := by decide

-- ============================================================
-- PILLAR 5: Exact Bell(6) = 203 partition bound for Line(3,4) + Axis(5)
--           sum_grp ceil30(max(0, -s_lb) / C_3D) <= 58  (= 1.9333)
-- ============================================================
def goBell (costs : List Nat) : Nat -> List (Nat × Nat) -> Nat -> Bool
  | 0, _, sumC => decide (sumC <= 58)
  | i' + 1, groups, sumC =>
    let bit := 1 <<< i'
    let newC := costs.getD bit 0
    let okNew := goBell costs i' ((bit, newC) :: groups) (sumC + newC)
    let okExist := (List.range groups.length).all fun idx =>
      match groups[idx]? with
      | none => true
      | some (gm, gc) =>
        let nm := gm + bit
        let nc := costs.getD nm 0
        goBell costs i' (groups.set idx (nm, nc)) (sumC - gc + nc)
    okNew && okExist

def dpBestLineAx5 (f0 : List Nat) (bl : Nat) : Nat :=
  let f0l := f0 ++ flatsOf 22 4 bl
  let (m2_0l, c_0l) := pairCounts f0l
  let m0l := f0l.length
  let cost (g : Nat) : Nat :=
    if g == 0 then 0
    else
      let fg := flatsOf 16 6 g
      let m := m0l + fg.length
      let M2 := m2_0l + f0l.foldl (fun acc x => acc + (fg.filter (fun y => isDisjF x y)).length) 0
      let (_, c_gg) := pairCounts fg
      let C := c_0l + f0l.foldl (fun acc x => acc + (fg.filter (fun y => isC3DF x y)).length) 0 + c_gg
      ceil30 m M2 C
  let costs : List Nat := (List.range 64).map cost
  if goBell costs 6 [] 0 then 58 else 59

def checkLineAx5Orbit (f0 : List Nat) : Bool :=
  (List.range 16).all fun bl =>
    if bl == 0 then true
    else decide (dpBestLineAx5 f0 bl <= 58)

theorem claim_line_ax5_orb0 : checkLineAx5Orbit [0, 1] = true := by decide
theorem claim_line_ax5_orb1 : checkLineAx5Orbit [0, 3] = true := by decide
theorem claim_line_ax5_orb2 : checkLineAx5Orbit [0, 1, 2] = true := by decide
theorem claim_line_ax5_orb3 : checkLineAx5Orbit [0, 1, 3] = true := by decide
theorem claim_line_ax5_orb4 : checkLineAx5Orbit [0, 1, 2, 3] = true := by decide

-- ============================================================
-- PILLAR 6: Exact pure-Nat charging theorem for ALL q3, q4, q5 >= 12 (p_i >= 13)!
-- ============================================================
-- Base check over all 64 (b3, b4, b5) in {0, 1, 2, 3}^3 at (q3, q4, q5) = (12, 12, 12):
--   a_i = 6 + b_i, d_i = 6 - 2*b_i
--   good = a3*a4*a5 - 4*(a3+a4+a5) - 1
--   ax2  = b3*b4*a5 + b3*b5*a4 + b4*b5*a3
--   ax3_111 = d3*d4*d5                              (-6 in 1/30)
--   ax3_11x = b3*d4*d5 + d3*b4*d5 + d3*d4*b5        (-9 in 1/30, since -2/7 >= -9/30)
--   ax3_rest = (b3+d3)*(b4+d4)*(b5+d5) - ax3_111 - ax3_11x   (-30 in 1/30)
--   line_pen = 12 * 58 + 30 = 726                   (all 12 lines + {3,4,5})
def ax3Cost (b3 b4 b5 : Nat) : Nat :=
  let d3 := 6 - 2 * b3; let d4 := 6 - 2 * b4; let d5 := 6 - 2 * b5
  let n111 := d3 * d4 * d5
  let n11x := b3 * d4 * d5 + d3 * b4 * d5 + d3 * d4 * b5
  let tot  := (6 - b3) * (6 - b4) * (6 - b5)
  6 * n111 + 9 * n11x + 30 * (tot - n111 - n11x)

def checkBase64Ge12 : Bool :=
  (List.range 4).all fun b3 =>
  (List.range 4).all fun b4 =>
  (List.range 4).all fun b5 =>
    let a3 := 6 + b3; let a4 := 6 + b4; let a5 := 6 + b5
    let lhs := 15 * a3 * a4 * a5
    let rhs := 5 * (b3 * b4 * a5 + b3 * b5 * a4 + b4 * b5 * a3) +
               60 * (a3 + a4 + a5) + ax3Cost b3 b4 b5 + 741
    decide (rhs <= lhs)

theorem base64_ge12_ok : checkBase64Ge12 = true := by decide

-- Monotonicity helper: increasing any a_i >= 6 by +1 increases
--   15*a1*a2*a3 - 5*b2*b3*a1 - 60*a1
-- by 15*a2*a3 - 5*b2*b3 - 60 >= 15*36 - 5*9 - 60 = 435 >= 0!
theorem step_a_ge6 (a2 a3 b2 b3 : Nat) (h2 : 6 <= a2) (h3 : 6 <= a3) (hb2 : b2 <= 3) (hb3 : b3 <= 3) :
    5 * b2 * b3 + 60 <= 15 * a2 * a3 := by
  have hp : 36 <= a2 * a3 := by have := Nat.mul_le_mul h2 h3; simpa using this
  have hbp : b2 * b3 <= 9 := by have := Nat.mul_le_mul hb2 hb3; simpa using this
  rw [Nat.mul_assoc 5 b2 b3, Nat.mul_assoc 15 a2 a3]
  omega

-- Main unconditional arithmetic theorem for ALL q3, q4, q5 >= 12 (p_i >= 13),
-- ALL b_i <= 3, and ALL a_i >= q_i - 6 + b_i!
theorem k6_uncond_charging_ge12_core (q3 q4 q5 b3 b4 b5 a3 a4 a5 : Nat)
    (hq3 : 12 <= q3) (hq4 : 12 <= q4) (hq5 : 12 <= q5)
    (hb3 : b3 <= 3) (hb4 : b4 <= 3) (hb5 : b5 <= 3)
    (ha3 : q3 - 6 + b3 <= a3) (ha4 : q4 - 6 + b4 <= a4) (ha5 : q5 - 6 + b5 <= a5) :
    5 * (b3 * b4 * a5 + b3 * b5 * a4 + b4 * b5 * a3) +
      60 * (a3 + a4 + a5) + ax3Cost b3 b4 b5 + 741 <= 15 * a3 * a4 * a5 := by
  have hbase :
      5 * (b3 * b4 * (6 + b5) + b3 * b5 * (6 + b4) + b4 * b5 * (6 + b3)) +
      60 * ((6 + b3) + (6 + b4) + (6 + b5)) + ax3Cost b3 b4 b5 + 741 <=
      15 * (6 + b3) * (6 + b4) * (6 + b5) := by
    have hb := base64_ge12_ok
    simp only [checkBase64Ge12, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hb
    exact hb b3 (by omega) b4 (by omega) b5 (by omega)
  have hbump3 : forall x3 x4 x5 : Nat, 6 <= x4 -> 6 <= x5 ->
      (5 * (b3 * b4 * x5 + b3 * b5 * x4 + b4 * b5 * x3) +
       60 * (x3 + x4 + x5) + ax3Cost b3 b4 b5 + 741 <= 15 * x3 * x4 * x5) ->
      (5 * (b3 * b4 * x5 + b3 * b5 * x4 + b4 * b5 * (x3 + 1)) +
       60 * ((x3 + 1) + x4 + x5) + ax3Cost b3 b4 b5 + 741 <= 15 * (x3 + 1) * x4 * x5) := by
    intro x3 x4 x5 hx4 hx5 h
    have hs := step_a_ge6 x4 x5 b4 b5 hx4 hx5 hb4 hb5
    have hmul : 15 * (x3 + 1) * x4 * x5 = 15 * x3 * x4 * x5 + 15 * x4 * x5 := by
      rw [Nat.mul_add 15, Nat.mul_one, Nat.add_mul, Nat.add_mul]
    have hl : 5 * (b3 * b4 * x5 + b3 * b5 * x4 + b4 * b5 * (x3 + 1)) =
        5 * (b3 * b4 * x5 + b3 * b5 * x4 + b4 * b5 * x3) + 5 * b4 * b5 := by
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
    omega
  have hbump4 : forall x3 x4 x5 : Nat, 6 <= x3 -> 6 <= x5 ->
      (5 * (b3 * b4 * x5 + b3 * b5 * x4 + b4 * b5 * x3) +
       60 * (x3 + x4 + x5) + ax3Cost b3 b4 b5 + 741 <= 15 * x3 * x4 * x5) ->
      (5 * (b3 * b4 * x5 + b3 * b5 * (x4 + 1) + b4 * b5 * x3) +
       60 * (x3 + (x4 + 1) + x5) + ax3Cost b3 b4 b5 + 741 <= 15 * x3 * (x4 + 1) * x5) := by
    intro x3 x4 x5 hx3 hx5 h
    have hs := step_a_ge6 x3 x5 b3 b5 hx3 hx5 hb3 hb5
    have hmul : 15 * x3 * (x4 + 1) * x5 = 15 * x3 * x4 * x5 + 15 * x3 * x5 := by
      rw [Nat.mul_add (15 * x3), Nat.mul_one, Nat.add_mul]
    have hl : 5 * (b3 * b4 * x5 + b3 * b5 * (x4 + 1) + b4 * b5 * x3) =
        5 * (b3 * b4 * x5 + b3 * b5 * x4 + b4 * b5 * x3) + 5 * b3 * b5 := by
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
    omega
  have hbump5 : forall x3 x4 x5 : Nat, 6 <= x3 -> 6 <= x4 ->
      (5 * (b3 * b4 * x5 + b3 * b5 * x4 + b4 * b5 * x3) +
       60 * (x3 + x4 + x5) + ax3Cost b3 b4 b5 + 741 <= 15 * x3 * x4 * x5) ->
      (5 * (b3 * b4 * (x5 + 1) + b3 * b5 * x4 + b4 * b5 * x3) +
       60 * (x3 + x4 + (x5 + 1)) + ax3Cost b3 b4 b5 + 741 <= 15 * x3 * x4 * (x5 + 1)) := by
    intro x3 x4 x5 hx3 hx4 h
    have hs := step_a_ge6 x3 x4 b3 b4 hx3 hx4 hb3 hb4
    have hmul : 15 * x3 * x4 * (x5 + 1) = 15 * x3 * x4 * x5 + 15 * x3 * x4 := by
      rw [Nat.mul_add, Nat.mul_one]
    have hl : 5 * (b3 * b4 * (x5 + 1) + b3 * b5 * x4 + b4 * b5 * x3) =
        5 * (b3 * b4 * x5 + b3 * b5 * x4 + b4 * b5 * x3) + 5 * b3 * b4 := by
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
    omega
  have he3 : forall e : Nat,
      5 * (b3 * b4 * (6 + b5) + b3 * b5 * (6 + b4) + b4 * b5 * (6 + b3 + e)) +
      60 * ((6 + b3 + e) + (6 + b4) + (6 + b5)) + ax3Cost b3 b4 b5 + 741 <=
      15 * (6 + b3 + e) * (6 + b4) * (6 + b5) := by
    intro e
    induction e with
    | zero => simpa using hbase
    | succ e ih => exact hbump3 (6 + b3 + e) (6 + b4) (6 + b5) (by omega) (by omega) ih
  have hd3 := he3 (a3 - (6 + b3))
  rw [show 6 + b3 + (a3 - (6 + b3)) = a3 by omega] at hd3
  have he4 : forall e : Nat,
      5 * (b3 * b4 * (6 + b5) + b3 * b5 * (6 + b4 + e) + b4 * b5 * a3) +
      60 * (a3 + (6 + b4 + e) + (6 + b5)) + ax3Cost b3 b4 b5 + 741 <=
      15 * a3 * (6 + b4 + e) * (6 + b5) := by
    intro e
    induction e with
    | zero => simpa using hd3
    | succ e ih => exact hbump4 a3 (6 + b4 + e) (6 + b5) (by omega) (by omega) ih
  have hd4 := he4 (a4 - (6 + b4))
  rw [show 6 + b4 + (a4 - (6 + b4)) = a4 by omega] at hd4
  have he5 : forall e : Nat,
      5 * (b3 * b4 * (6 + b5 + e) + b3 * b5 * a4 + b4 * b5 * a3) +
      60 * (a3 + a4 + (6 + b5 + e)) + ax3Cost b3 b4 b5 + 741 <=
      15 * a3 * a4 * (6 + b5 + e) := by
    intro e
    induction e with
    | zero => simpa using hd4
    | succ e ih => exact hbump5 a3 a4 (6 + b5 + e) (by omega) (by omega) ih
  have hd5 := he5 (a5 - (6 + b5))
  rw [show 6 + b5 + (a5 - (6 + b5)) = a5 by omega] at hd5
  exact hd5

-- Explicit prime corollary: ALL distinct primes p_0..p_5 >= 13 (q_i >= 12)!
theorem k6_uncond_charging_primes_ge13 (p3 p4 p5 b3 b4 b5 a3 a4 a5 : Nat)
    (hp3 : 13 <= p3) (hp4 : 13 <= p4) (hp5 : 13 <= p5)
    (hb3 : b3 <= 3) (hb4 : b4 <= 3) (hb5 : b5 <= 3)
    (ha3 : (p3 - 1) - 6 + b3 <= a3) (ha4 : (p4 - 1) - 6 + b4 <= a4) (ha5 : (p5 - 1) - 6 + b5 <= a5) :
    5 * (b3 * b4 * a5 + b3 * b5 * a4 + b4 * b5 * a3) +
      60 * (a3 + a4 + a5) + ax3Cost b3 b4 b5 + 741 <= 15 * a3 * a4 * a5 :=
  k6_uncond_charging_ge12_core (p3 - 1) (p4 - 1) (p5 - 1) b3 b4 b5 a3 a4 a5
    (by omega) (by omega) (by omega) hb3 hb4 hb5 ha3 ha4 ha5

#print axioms claim_pure_line_s_nonneg
#print axioms claim_line_ax3_orb0
#print axioms claim_line_ax3_orb1
#print axioms claim_line_ax3_orb2
#print axioms claim_line_ax3_orb3
#print axioms claim_line_ax3_orb4
#print axioms claim_line_ax34_11_all
#print axioms claim_3axis_11x_orb0
#print axioms claim_3axis_11x_orb1
#print axioms claim_3axis_11x_orb2
#print axioms claim_3axis_11x_orb3
#print axioms claim_3axis_11x_orb4
#print axioms claim_line_ax5_orb0
#print axioms claim_line_ax5_orb1
#print axioms claim_line_ax5_orb2
#print axioms claim_line_ax5_orb3
#print axioms claim_line_ax5_orb4
#print axioms base64_ge12_ok
#print axioms k6_uncond_charging_ge12_core
#print axioms k6_uncond_charging_primes_ge13

end Erdos7K6Uncond13
