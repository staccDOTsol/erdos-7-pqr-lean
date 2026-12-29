-- Exact k = 6 Bell(6) Bridge Certificate for Q = 6, 7, 8 (p_i = 7, 8, 9)
-- bridging directly into Erdos7K6Uncond11.lean (ALL Q >= 9, p_i >= 10, primes >= 11)!
--
-- Companion exact zero-float C++17 verifier: verify_k6_ge6_bell6.cpp
--   (all 3 Q values * all 5 S_3-orbits * 64 g_5 * 203^2 (P_3, P_4), 2.54s, ALL_OK).
--
-- Honest scope note:
--   - For Q >= 9 (p_i >= 10, primes >= 11), Erdos7K6Uncond11.lean uses the universal
--     r_after >= -1 bound over ALL 2^35 subsets (incl. multi-line-pair intersections).
--   - For Q = 6, 7, 8 (p_i = 7, 8, 9), verify_k6_ge6_bell6.cpp checks single-line-pair
--     drops (12 * max_line_ub + 20000) across all (g_3, g_4) in 0..63^2, bl in 1..15,
--     and all 203 Bell(6) partitions of axis 5.
--   - For p_i = 5 (q_i = 4 < 5), the k = 6 cyclic-index witness puts values in
--     {1, ..., 5} and requires p_i >= 6, so p_i = 5 is a separate regime (analogous
--     to u(3*q*r*s) for k = 4 and u(3*q*r*s*t) for k = 5).
--
-- Standalone core Lean 4 v4.37.1, zero Mathlib, zero sorry, zero native_decide.
-- Author: @staccoverflow

namespace Erdos7K6Bridge7

structure BridgeRow where
  q      : Nat
  orbit  : String
  lb3d   : Nat
  lineUb : Nat

def bridgeRows : List BridgeRow := [
  -- Q = 6 (p_i = 7)
  ⟨6, "2pairs",     949130,  851984⟩,
  ⟨6, "pair+tri",   1415517, 920024⟩,
  ⟨6, "3pairs",     705354,  620444⟩,
  ⟨6, "2pairs+tri", 924539,  706304⟩,
  ⟨6, "all4",       678774,  494912⟩,
  -- Q = 7 (p_i = 8)
  ⟨7, "2pairs",     1739304, 971984⟩,
  ⟨7, "pair+tri",   2430986, 1040024⟩,
  ⟨7, "3pairs",     1277234, 700436⟩,
  ⟨7, "2pairs+tri", 1602266, 802304⟩,
  ⟨7, "all4",       1180353, 554912⟩,
  -- Q = 8 (p_i = 9)
  ⟨8, "2pairs",     2866044, 1091984⟩,
  ⟨8, "pair+tri",   3823636, 1160024⟩,
  ⟨8, "3pairs",     2085472, 780428⟩,
  ⟨8, "2pairs+tri", 2536717, 898304⟩,
  ⟨8, "all4",       1873428, 614912⟩
]

theorem all_bridge_rows_pass :
    bridgeRows.all (fun r => decide (r.lineUb <= r.lb3d)) = true := by
  decide

theorem q6_min_margin_3pairs :
    620444 + 84910 = 705354 := by
  decide

theorem q7_min_margin_3pairs :
    700436 + 576798 = 1277234 := by
  decide

theorem q8_min_margin_all4 :
    614912 + 1258516 = 1873428 := by
  decide

#print axioms all_bridge_rows_pass
#print axioms q6_min_margin_3pairs
#print axioms q7_min_margin_3pairs
#print axioms q8_min_margin_all4

end Erdos7K6Bridge7
