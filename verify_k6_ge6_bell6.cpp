// Equal q3 = q4 = q5 = Q in {6,7,8}. PASS checks the nonnegative
// single-family margin in Erdos7K6Bridge7.lean. COVERED/UNRESOLVED
// reports the separate universal-drop comparison. Neither establishes
// the partition reduction, simultaneous line effects or mixed-Q bounds.
// Author: @staccoverflow

#include "bell6.hpp"

using namespace bell6;

constexpr bool nonnegative(int64_t margin) { return margin >= 0; }
static_assert(nonnegative(0) && !nonnegative(-1));

// Vary one nonempty group of the four line34 flats, then sum its drops
// along axis 5. This loop never superposes other line families.
static int64_t maxLineDrop(const Tables& tables, int q, uint32_t f0, Counts& counts) {
    int64_t best = 0;
    for (int g3 = 0; g3 < 64; ++g3) {
        for (int g4 = 0; g4 < 64; ++g4) {
            const uint32_t b34 = f0 | (uint32_t(g3) << 4) | (uint32_t(g4) << 10);
            for (int bl = 1; bl < 16; ++bl) {
                const uint32_t ml = uint32_t(bl) << 22;
                int64_t drop[64];
                for (int g5 = 0; g5 < 64; ++g5) {
                    const uint32_t b = b34 | (uint32_t(g5) << 16);
                    drop[g5] = std::max<int64_t>(0, tables.cap1_floor(b) - tables.raw_floor(b | ml));
                    ++counts.drops;
                }
                for (const auto& p5 : tables.parts) {
                    int64_t s = (q - int(p5.size())) * drop[0];
                    for (int g5 : p5) s += drop[g5];
                    best = std::max(best, s);
                    ++counts.lines;
                }
            }
        }
    }
    return best;
}

int main(int argc, char**) {
    require(argc == 1, "no arguments supported");
    const Tables tables;
    Counts counts;
    bool all_ok = true;
    for (int q : {6, 7, 8}) {
        const int64_t universal = 2 * (12 * q + 1) * SCALE;
        for (auto [f0, name] : orbits) {
            const auto b = tables.relax(q, f0, counts);
            const int64_t drop = maxLineDrop(tables, q, f0, counts);
            const int64_t lineUb = 12 * drop + 2 * SCALE;
            const int64_t margin = b.lb3d - lineUb;
            const int64_t universalMargin = b.lb3d - universal;
            if (!nonnegative(margin)) all_ok = false;

            std::cout << "bridge " << q << ' ' << f0 << ' ' << name << ' '
                      << b.lb3d << ' ' << drop << ' ' << lineUb << ' ' << margin << ' '
                      << universal << ' ' << universalMargin
                      << (nonnegative(margin) ? " PASS" : " FAIL")
                      << (nonnegative(universalMargin) ? " COVERED\n" : " UNRESOLVED\n");
        }
    }
    return counts.finish(all_ok, true);
}
