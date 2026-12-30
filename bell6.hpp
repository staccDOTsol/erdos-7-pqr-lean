// Finite Bell(6) relaxation shared by the equal-axis k = 6 checks.
// Author: @staccoverflow
#pragma once

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <set>
#include <string_view>
#include <vector>

namespace bell6 {
using std::int64_t;
using std::uint32_t;

constexpr int64_t SCALE = 10000;
constexpr int NP = 203;
constexpr int64_t INF = std::numeric_limits<int64_t>::max();
struct Orbit { uint32_t mask; const char* name; };
constexpr Orbit orbits[] = {
    {3, "2pairs"}, {9, "pair+tri"}, {7, "3pairs"}, {11, "2pairs+tri"}, {15, "all4"}
};

inline void require(bool ok, const char* message) {
    if (!ok) {
        std::cerr << message << '\n';
        std::exit(EXIT_FAILURE);
    }
}

using Partition = std::vector<int>;
using Partitions = std::vector<Partition>;

// Insert each new label as a singleton or into exactly one existing block.
// Removing the last label recovers the unique parent of each partition.
inline void genParts(int i, Partition& groups, Partitions& parts) {
    if (i == 6) {
        parts.push_back(groups);
        return;
    }
    const int bit = 1 << i;
    groups.push_back(bit);
    genParts(i + 1, groups, parts);
    groups.pop_back();
    for (std::size_t k = 0; k < groups.size(); ++k) {
        groups[k] |= bit;
        genParts(i + 1, groups, parts);
        groups[k] ^= bit;
    }
}

inline Partitions checkedPartitions() {
    Partitions parts;
    Partition groups;
    genParts(0, groups, parts);
    require(parts.size() == NP, "expected 203 Bell(6) partitions");
    std::set<Partition> seen;
    for (auto blocks : parts) {
        int covered = 0;
        for (int g : blocks) {
            require(0 < g && g < 64 && (g & covered) == 0, "invalid Bell(6) block");
            covered |= g;
        }
        require(covered == 63, "incomplete Bell(6) partition");
        std::sort(blocks.begin(), blocks.end());
        require(seen.insert(blocks).second, "duplicate Bell(6) partition");
    }
    return parts;
}

struct Counts {
    int64_t pairs = 0, p5 = 0, lines = 0, drops = 0, rows = 0;

    int finish(bool ok, bool bridge) const {
        const int keys = bridge ? 15 : 5;
        require(pairs == keys * 64 * NP * NP && p5 == keys * NP &&
                lines == (bridge ? keys * 64 * 64 * 15 * NP : 0) &&
                drops == (bridge ? keys * 64 * 64 * 15 * 64 : 0) &&
                rows == (bridge ? 0 : keys * 64 * NP), "incomplete Bell(6) sweep");
        std::cout << "sweep scale=" << SCALE << " partitions=" << NP
                  << " pairs=" << pairs << " p5=" << p5
                  << " lines=" << lines << " rows=" << rows
                  << (ok ? " OK\n" : " FAIL\n");
        return ok && std::cout.flush() ? EXIT_SUCCESS : EXIT_FAILURE;
    }
};

struct Bounds {
    int64_t lb3d = INF, freeSlice = INF, worstRow = INF, worstBr = INF;
};

struct Tables {
    const Partitions parts = checkedPartitions();
    uint32_t disj[26] = {}, c3d[26] = {};

    Tables() {
        // Canonical F0 uses the first k pair bits, optionally plus the triple.
        std::set<uint32_t> seen;
        for (auto [f0, name] : orbits) {
            const bool tri = f0 & 8;
            const int k = __builtin_popcount(f0 & 7);
            require(f0 < 16 && (f0 & 7) == (1u << k) - 1 && k + tri >= 2 &&
                    seen.insert(f0).second, "invalid or duplicate F0 representative");
            const char* label = tri ? (k == 1 ? "pair+tri" : k == 2 ? "2pairs+tri" : "all4")
                                    : (k == 2 ? "2pairs" : "3pairs");
            require(std::string_view(name) == label, "incorrect F0 orbit label");
        }
        require(seen.size() == 5, "incomplete F0 orbit set");

        // 0..3 = F0, 4..9 = F3, 10..15 = F4, 16..21 = F5, 22..25 = line34.
        constexpr int flatMask[26] = {
            3, 5, 6, 7,
            9, 10, 12, 11, 13, 14,
            17, 18, 20, 19, 21, 22,
            33, 34, 36, 35, 37, 38,
            24, 25, 26, 28
        };
        for (int i = 0; i < 26; ++i) {
            for (int j = 0; j < 26; ++j) {
                if (i == j) continue;
                if ((flatMask[i] & flatMask[j]) == 0) disj[i] |= 1u << j;
                else if (__builtin_popcount(flatMask[i] | flatMask[j]) == 3) c3d[i] |= 1u << j;
            }
        }
    }

    // At most 325 unordered pairs. Even 9^3 scaled terms fit in int64_t.
    int64_t raw_floor(uint32_t mask) const {
        int m2 = 0, conflicts = 0;
        for (uint32_t t = mask; t; t &= t - 1) {
            const int i = __builtin_ctz(t);
            m2 += __builtin_popcount(mask & disj[i]);
            conflicts += __builtin_popcount(mask & c3d[i]);
        }
        const int c = conflicts / 2;
        require(c > 0, "zero conflict denominator");
        const int64_t n = (__builtin_popcount(mask) - 1 - m2 / 2) * SCALE;
        return n >= 0 ? n / c : -((-n + c - 1) / c);
    }

    int64_t cap1_floor(uint32_t mask) const {
        return std::min(SCALE, raw_floor(mask));
    }

    // Independent minima per g5 give a lower bound. They need not share
    // one feasible (P3, P4) across slices. No global optimality is inferred.
    Bounds relax(int q, uint32_t f0, Counts& counts) const {
        require(6 <= q && q <= 9 && f0 < 16, "out-of-domain Bell(6) key");
        Bounds result;
        int64_t minSlice[64];
        for (int g5 = 0; g5 < 64; ++g5) {
            const uint32_t base = f0 | (uint32_t(g5) << 16);
            const int64_t br = cap1_floor(base);
            result.worstBr = std::min(result.worstBr, br);

            // Score differences from the point with both g3 and g4 empty.
            int64_t v1[64], v2[64][64];
            for (int g = 1; g < 64; ++g) {
                v1[g] = cap1_floor(base | (uint32_t(g) << 4)) - br;
                require(v1[g] == cap1_floor(base | (uint32_t(g) << 10)) - br,
                        "axis 3/4 score mismatch");
                for (int g4 = 1; g4 < 64; ++g4)
                    v2[g][g4] = cap1_floor(base | (uint32_t(g) << 4) | (uint32_t(g4) << 10)) - br;
            }

            int64_t psum1[NP], cross[64][NP];
            int unused[NP];
            for (int p = 0; p < NP; ++p) {
                unused[p] = q - int(parts[p].size());
                psum1[p] = 0;
                for (int g : parts[p]) psum1[p] += v1[g];
                if (q == 9) {
                    result.worstRow = std::min(result.worstRow, q * br + psum1[p]);
                    ++counts.rows;
                }
                for (int g3 = 1; g3 < 64; ++g3) {
                    int64_t s = 0;
                    for (int g4 : parts[p]) s += v2[g3][g4];
                    cross[g3][p] = s;
                }
            }

            int64_t best = INF;
            for (int p3 = 0; p3 < NP; ++p3) {
                for (int p4 = 0; p4 < NP; ++p4) {
                    int64_t total = q * q * br + unused[p4] * psum1[p3] + unused[p3] * psum1[p4];
                    for (int g3 : parts[p3]) total += cross[g3][p4];
                    best = std::min(best, total);
                    ++counts.pairs;
                }
            }
            require(best != INF, "empty partition pair search");
            minSlice[g5] = best;
        }

        result.freeSlice = minSlice[0];
        for (const auto& p5 : parts) {
            int64_t total = (q - int(p5.size())) * minSlice[0];
            for (int g5 : p5) total += minSlice[g5];
            result.lb3d = std::min(result.lb3d, total);
            ++counts.p5;
        }
        require(result.lb3d != INF && (q != 9 || result.worstRow != INF),
                "incomplete Bell(6) minima");
        return result;
    }
};

} // namespace bell6
