-- Equal-axis Bell(6) table arithmetic at Q = 6, 7, 8.
-- verify_k6_ge6_bell6.cpp minimizes over full partitions of six labels per
-- axis, allowing independent P3/P4 choices on different slices. The relaxed
-- lower bound need not be attained by any one configuration.
-- Applying these inequalities requires a reduction to these masks and full
-- partitions (including absent planes), and a bound for simultaneous line
-- hits. Mixed axis lengths and the Q = 4 regime are outside this sweep.
-- Author: @staccoverflow

namespace Erdos7K6Bridge7

def SCALE : Nat := 10000

structure BridgeRow where
  q           : Nat
  mask        : Nat
  orbit       : String
  lb3d        : Nat
  maxLineDrop : Nat
  lineUb      : Nat

def bridgeRows : List BridgeRow := [
  ⟨6,  3, "2pairs",      949130, 69332,  851984⟩,
  ⟨6,  9, "pair+tri",   1415517, 75002,  920024⟩,
  ⟨6,  7, "3pairs",      705354, 50037,  620444⟩,
  ⟨6, 11, "2pairs+tri",  924539, 57192,  706304⟩,
  ⟨6, 15, "all4",        678774, 39576,  494912⟩,
  ⟨7,  3, "2pairs",     1739304, 79332,  971984⟩,
  ⟨7,  9, "pair+tri",   2430986, 85002, 1040024⟩,
  ⟨7,  7, "3pairs",     1277234, 56703,  700436⟩,
  ⟨7, 11, "2pairs+tri", 1602266, 65192,  802304⟩,
  ⟨7, 15, "all4",       1180353, 44576,  554912⟩,
  ⟨8,  3, "2pairs",     2866044, 89332, 1091984⟩,
  ⟨8,  9, "pair+tri",   3823636, 95002, 1160024⟩,
  ⟨8,  7, "3pairs",     2085472, 63369,  780428⟩,
  ⟨8, 11, "2pairs+tri", 2536717, 73192,  898304⟩,
  ⟨8, 15, "all4",       1873428, 49576,  614912⟩
]

def orbits : List (Nat × String) :=
  [(3, "2pairs"), (9, "pair+tri"), (7, "3pairs"), (11, "2pairs+tri"), (15, "all4")]

-- Equality in canonical order catches missing, extra and repeated keys.
theorem bridge_keys :
    bridgeRows.map (fun r => (r.q, r.mask, r.orbit)) =
      [6, 7, 8].flatMap (fun q => orbits.map (fun o => (q, o))) := by decide

theorem single_line_formula :
    bridgeRows.all (fun r => decide (r.lineUb = 12 * r.maxLineDrop + 2 * SCALE)) = true := by
  decide

theorem all_bridge_rows_pass :
    bridgeRows.all (fun r => decide (r.lineUb <= r.lb3d)) = true := by decide

-- A named row attains the margin, and every row for this Q does at least as well.
def isMinMargin (q : Nat) (orbit : String) (m : Nat) : Bool :=
  bridgeRows.any (fun r => r.q == q && r.orbit == orbit && r.lineUb + m == r.lb3d) &&
  bridgeRows.all (fun r => r.q != q || decide (r.lineUb + m <= r.lb3d))

theorem q6_min_margin_3pairs : isMinMargin 6 "3pairs" 84910 = true := by decide

theorem q7_min_margin_3pairs : isMinMargin 7 "3pairs" 576798 = true := by decide

theorem q8_min_margin_all4 : isMinMargin 8 "all4" 1258516 = true := by decide

def universalUb (q : Nat) : Nat := 2 * (12 * q + 1) * SCALE

-- Signed subtraction is essential here. A shortfall leaves the comparison open.
def universalMargin (r : BridgeRow) : Int := (r.lb3d : Int) - universalUb r.q

theorem universal_shortfalls :
    (bridgeRows.filter (fun r => decide (universalMargin r < 0))).map
      (fun r => (r.q, r.orbit, universalMargin r)) =
      [(6, "2pairs", -510870), (6, "pair+tri", -44483), (6, "3pairs", -754646),
       (6, "2pairs+tri", -535461), (6, "all4", -781226), (7, "3pairs", -422766),
       (7, "2pairs+tri", -97734), (7, "all4", -519647), (8, "all4", -66572)] := by
  decide

-- The external partition reduction and the total loss bound (including
-- intersections) must both be supplied to apply a row to an actual sum.
theorem bridge_nonneg (r : BridgeRow) (hr : r ∈ bridgeRows) (planeSum loss : Int)
    (hplanes : (r.lb3d : Int) <= planeSum) (hlines : loss <= (r.lineUb : Int)) :
    0 <= planeSum - loss := by
  have h := List.all_eq_true.mp all_bridge_rows_pass r hr
  simp only [decide_eq_true_eq] at h
  omega

#print axioms bridge_keys
#print axioms single_line_formula
#print axioms all_bridge_rows_pass
#print axioms q6_min_margin_3pairs
#print axioms q7_min_margin_3pairs
#print axioms q8_min_margin_all4
#print axioms universal_shortfalls
#print axioms bridge_nonneg

end Erdos7K6Bridge7
