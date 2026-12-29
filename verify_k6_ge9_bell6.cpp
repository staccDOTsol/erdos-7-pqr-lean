// Exact zero-float int64_t verifier for Erdos Problem #7, k = 6, ALL p_i >= 10 (primes >= 11).
//
// Exploits the Bell(6) = 203 partition decomposition of the 6 coordinate planes on
// each axis {3, 4, 5} of a 3D conflict space P_e (e subset {0, 1, 2}), combined with
// the capped lower-bound ratio:
//   r(F) = min(1, (|F| - 1 - M2(F)) / C_3D(F))
// scaled down safely by floor(10000 * r(F)) (for negative r, rounds toward -inf!).
//
// Because r(F) <= 1 and every line-hit point satisfies r_after >= -1 (proved over
// all 2^35 subsets in Erdos7K6Uncond19.lean), every line point drops the 3D sum by
// AT MOST 2 = 20000 in 1/10000 units, giving total line+point drop <= 2*(4*(q3+q4+q5)+1).
//
// Checks ALL 5 S_3-orbits of F_0 * ALL 64 g_5 * ALL 203 * 203 (P_3, P_4) partitions
// (13,186,880 configurations) with zero floating point arithmetic.
//
// Author: @staccoverflow

#include <iostream>
#include <vector>
#include <string>
#include <cstdint>
#include <algorithm>

using namespace std;

static const int64_t SCALE = 10000;

// 22 flats: 0..3 = F0, 4..9 = F3, 10..15 = F4, 16..21 = F5
static const int flatMask[22] = {
    3, 5, 6, 7,
    9, 10, 12, 11, 13, 14,
    17, 18, 20, 19, 21, 22,
    33, 34, 36, 35, 37, 38
};

static uint32_t disj[22], c3d[22];
static vector<vector<int>> parts;

static void genParts(int i, vector<int>& grps) {
    if (i == 6) { parts.push_back(grps); return; }
    int b = 1 << i;
    grps.push_back(b);
    genParts(i + 1, grps);
    grps.pop_back();
    for (int k = 0; k < (int)grps.size(); ++k) {
        grps[k] |= b;
        genParts(i + 1, grps);
        grps[k] ^= b;
    }
}

// Exact integer floor(SCALE * min(1, s / C)) with zero floats!
static int64_t cap1_floor(uint32_t mask) {
    int m = __builtin_popcount(mask);
    int M2 = 0, C = 0;
    uint32_t t = mask;
    while (t) {
        int i = __builtin_ctz(t);
        t &= t - 1;
        M2 += __builtin_popcount(mask & disj[i]);
        C  += __builtin_popcount(mask & c3d[i]);
    }
    M2 /= 2; C /= 2;
    int64_t s = (int64_t)(m - 1 - M2);
    if (s >= C) return SCALE;
    if (s >= 0) return (s * SCALE) / C;
    // s < 0: exact floor division toward -infinity
    int64_t neg = -s;
    return -((neg * SCALE + C - 1) / C);
}

int main() {
    for (int i = 0; i < 22; ++i)
        for (int j = 0; j < 22; ++j)
            if (i != j) {
                if ((flatMask[i] & flatMask[j]) == 0) disj[i] |= (1u << j);
                else if (__builtin_popcount(flatMask[i] | flatMask[j]) == 3) c3d[i] |= (1u << j);
            }
    vector<int> tmp;
    genParts(0, tmp);
    int NP = (int)parts.size();
    if (NP != 203) { cerr << "BAD NP\n"; return 1; }

    vector<pair<uint32_t, string>> orbits = {
        {3, "2pairs"}, {9, "pair+tri"}, {7, "3pairs"}, {11, "2pairs+tri"}, {15, "all4"}
    };

    const int Q = 9; // p_i >= 10, ALL distinct primes p_0..p_5 >= 11!
    const int64_t LINE_UB = 2 * (12 * Q + 1) * SCALE;
    bool all_ok = true;

    cout << "Exact zero-float Bell(6) verification at Q = " << Q
         << " (p_i >= " << (Q + 1) << ", SCALE=" << SCALE << ", LINE_UB=" << LINE_UB << ")\n";

    for (auto [f0, name] : orbits) {
        int64_t minSlice[64];
        int64_t minRow1D[64]; // worst 1D slice (for q-monotonicity check!)
        int64_t worst_br = SCALE;

        for (int g5 = 0; g5 < 64; ++g5) {
            uint32_t base = f0 | (uint32_t(g5) << 16);
            int64_t br = cap1_floor(base);
            if (br < worst_br) worst_br = br;

            int64_t v1[64]; v1[0] = 0;
            for (int g = 1; g < 64; ++g)
                v1[g] = cap1_floor(base | (uint32_t(g) << 4)) - br;

            int64_t v2[64][64];
            for (int g3 = 1; g3 < 64; ++g3)
                for (int g4 = 1; g4 < 64; ++g4)
                    v2[g3][g4] = cap1_floor(base | (uint32_t(g3) << 4) | (uint32_t(g4) << 10)) - br;

            int64_t psum1[203];
            int plen[203];
            int64_t best1d = 1e18;
            for (int pi = 0; pi < NP; ++pi) {
                int64_t s = 0;
                for (int g : parts[pi]) s += v1[g];
                psum1[pi] = s;
                plen[pi] = (int)parts[pi].size();
                int64_t row = Q * br + s;
                if (row < best1d) best1d = row;
            }
            minRow1D[g5] = best1d;

            static int64_t G[64][203];
            for (int p4 = 0; p4 < NP; ++p4)
                for (int g3 = 1; g3 < 64; ++g3) {
                    int64_t s = 0;
                    for (int g4 : parts[p4]) s += v2[g3][g4];
                    G[g3][p4] = s;
                }

            int64_t best = 1e18;
            for (int p3 = 0; p3 < NP; ++p3) {
                int64_t s1_3 = psum1[p3];
                int l3 = plen[p3];
                for (int p4 = 0; p4 < NP; ++p4) {
                    int64_t s2 = 0;
                    for (int g3 : parts[p3]) s2 += G[g3][p4];
                    int64_t tot = (int64_t)Q * Q * br
                                + (int64_t)(Q - plen[p4]) * s1_3
                                + (int64_t)(Q - l3) * psum1[p4]
                                + s2;
                    if (tot < best) best = tot;
                }
            }
            minSlice[g5] = best;
        }

        // Check worst 3D sum lower bound over ALL 203 P_5 partitions
        int64_t best3d = 1e18;
        for (int p5 = 0; p5 < NP; ++p5) {
            int64_t tot = (int64_t)(Q - (int)parts[p5].size()) * minSlice[0];
            for (int g5 : parts[p5]) tot += minSlice[g5];
            if (tot < best3d) best3d = tot;
        }

        // Check q-monotonicity: increasing q_3 or q_4 by +1 adds minRow1D[g5] >= 0!
        // Increasing q_5 by +1 adds minSlice[0] >= 8 * SCALE (line drop adds 8 * SCALE per axis)!
        int64_t worst_row_g5 = *min_element(minRow1D, minRow1D + 64);
        int64_t free_slice_lb = minSlice[0];
        bool mono_ok = (free_slice_lb >= 8 * SCALE) && (worst_row_g5 >= 0);
        int64_t margin = best3d - LINE_UB;
        bool ok = (margin >= 0) && mono_ok;
        if (!ok) all_ok = false;

        cout << "  " << name
             << ": 3D_LB=" << best3d
             << " LINE_UB=" << LINE_UB
             << " MARGIN=" << margin
             << " free_slice=" << free_slice_lb
             << " worst_1d_row=" << worst_row_g5
             << " mono_ok=" << (mono_ok ? 1 : 0)
             << " status=" << (ok ? "PASS" : "FAIL") << "\n";
    }

    cout << (all_ok ? "ALL_OK\n" : "FAILED\n");
    return all_ok ? 0 : 1;
}
