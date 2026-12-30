import Erdos7K6Bridge7
import Erdos7K6Uncond11

-- Reviewed statement locks. The two standalone proofs do not import this
-- module. In particular, a change of hypothesis can keep the same axiom set.
namespace Bell6Spec

theorem domains :
    Erdos7K6Bridge7.SCALE = 10000 ∧ Erdos7K6Uncond11.SCALE = 10000 ∧
    Erdos7K6Bridge7.orbits =
      [(3, "2pairs"), (9, "pair+tri"), (7, "3pairs"), (11, "2pairs+tri"), (15, "all4")] :=
  ⟨rfl, rfl, rfl⟩

open Erdos7K6Bridge7 in
theorem bridge_spec :
    bridgeRows.map (fun r => (r.q, r.mask, r.orbit)) =
      [6, 7, 8].flatMap (fun q => orbits.map (fun o => (q, o))) ∧
    bridgeRows.all (fun r => decide (r.lineUb = 12 * r.maxLineDrop + 20000)) = true ∧
    bridgeRows.all (fun r => decide (r.lineUb <= r.lb3d)) = true :=
  ⟨bridge_keys, single_line_formula, all_bridge_rows_pass⟩

open Erdos7K6Bridge7 in
theorem bridge_minima :
    isMinMargin 6 "3pairs" 84910 = true ∧ isMinMargin 7 "3pairs" 576798 = true ∧
    isMinMargin 8 "all4" 1258516 = true :=
  ⟨q6_min_margin_3pairs, q7_min_margin_3pairs, q8_min_margin_all4⟩

open Erdos7K6Bridge7 in
theorem minimum_test (q : Nat) (name : String) (m : Nat) :
    isMinMargin q name m =
      (bridgeRows.any (fun r => r.q == q && r.orbit == name && r.lineUb + m == r.lb3d) &&
       bridgeRows.all (fun r => r.q != q || decide (r.lineUb + m <= r.lb3d))) := rfl

open Erdos7K6Bridge7 in
theorem bridge_application :
    ∀ r ∈ bridgeRows, ∀ (s d : Int), (r.lb3d : Int) <= s → d <= (r.lineUb : Int) →
      0 <= s - d :=
  bridge_nonneg

open Erdos7K6Bridge7 in
theorem universal_test (r : BridgeRow) :
    universalMargin r = (r.lb3d : Int) - ((20000 * (12 * r.q + 1) : Nat) : Int) := by
  unfold universalMargin universalUb SCALE
  omega

open Erdos7K6Uncond11 in
theorem base_test (c : OrbitCert) :
    checkOrbitCert c = (decide (2180000 <= c.lb3d_q9) &&
      decide (80000 <= 9 * c.worstRow1D) && decide (80000 <= c.freeSlice_q9) &&
      decide (0 < c.worstBr)) := rfl

open Erdos7K6Uncond11 in
theorem base_spec :
    allCerts.map (fun c => (c.mask, c.name)) = Erdos7K6Bridge7.orbits ∧
    allCerts.all checkOrbitCert = true :=
  ⟨orbit_keys, all_five_orbits_ok⟩

open Erdos7K6Uncond11 in
theorem base_minimum :
    2180000 + 607999 = certAll4.lb3d_q9 ∧
    allCerts.any (fun c => c.name == "all4" && c.lb3d_q9 == certAll4.lb3d_q9) = true ∧
    allCerts.all (fun c => decide (certAll4.lb3d_q9 <= c.lb3d_q9)) = true :=
  k6_ge9_min_margin_all4

open Erdos7K6Uncond11 in
theorem affine_spec :
    ∀ (c : OrbitCert), checkOrbitCert c = true →
    ∀ (x y z : Nat), 9 <= x → 9 <= y → 9 <= z →
    2 * (4 * (x + y + z) + 1) * 10000 <=
      c.lb3d_q9 + (x - 9) * (9 * c.worstRow1D) + (y - 9) * (9 * c.worstRow1D) +
      (z - 9) * c.freeSlice_q9 :=
  k6_ge9_orbit_induction

open Erdos7K6Uncond11 in
theorem size_corollary :
    ∀ c ∈ allCerts, ∀ (p3 p4 p5 : Nat), 11 <= p3 → 11 <= p4 → 11 <= p5 →
    let x := p3 - 1
    let y := p4 - 1
    let z := p5 - 1
    2 * (4 * (x + y + z) + 1) * 10000 <=
      c.lb3d_q9 + (x - 9) * (9 * c.worstRow1D) + (y - 9) * (9 * c.worstRow1D) +
      (z - 9) * c.freeSlice_q9 :=
  k6_all_orbits_primes_ge11

open Erdos7K6Uncond11 in
theorem base_application :
    ∀ c ∈ allCerts, ∀ (x y z : Nat), 9 <= x → 9 <= y → 9 <= z →
    ∀ (s d : Int),
      ((c.lb3d_q9 + (x - 9) * (9 * c.worstRow1D) + (y - 9) * (9 * c.worstRow1D) +
        (z - 9) * c.freeSlice_q9 : Nat) : Int) <= s →
      d <= ((2 * (4 * (x + y + z) + 1) * 10000 : Nat) : Int) → 0 <= s - d :=
  ge9_nonneg

-- Render the compiled tables in canonical key order, including signed
-- differences and the independent product of the exact loop domains.
private def summary (scale keys : Nat) (bridge : Bool) : String :=
  let masks := 2 ^ 6
  let parts := 203
  let pairs := keys * masks * parts * parts
  let lines := if bridge then keys * masks * masks * (2 ^ 4 - 1) * parts else 0
  let rows := if bridge then 0 else keys * masks * parts
  s!"sweep scale={scale} partitions={parts} pairs={pairs} p5={keys * parts} lines={lines} rows={rows} OK\n"

open Erdos7K6Bridge7 in
def bridgeOutput : String :=
  let rows := bridgeRows.map fun r =>
    let margin := (r.lb3d : Int) - r.lineUb
    let verdict := if r.lineUb <= r.lb3d then "PASS" else "FAIL"
    let status := if universalMargin r < 0 then "UNRESOLVED" else "COVERED"
    s!"bridge {r.q} {r.mask} {r.orbit} {r.lb3d} {r.maxLineDrop} {r.lineUb} {margin} " ++
    s!"{universalUb r.q} {universalMargin r} {verdict} {status}\n"
  String.join rows ++ summary SCALE bridgeRows.length true

open Erdos7K6Uncond11 in
def baseOutput : String :=
  let ub := 2 * (12 * 9 + 1) * SCALE
  let rows := allCerts.map fun c =>
    let margin := (c.lb3d_q9 : Int) - ub
    let verdict := if checkOrbitCert c then "PASS" else "FAIL"
    s!"base 9 {c.mask} {c.name} {c.lb3d_q9} {ub} {margin} " ++
    s!"{c.freeSlice_q9} {c.worstRow1D} {c.worstBr} {verdict}\n"
  String.join rows ++ summary SCALE allCerts.length false

end Bell6Spec
