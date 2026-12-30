// Equal q3 = q4 = q5 = 9. Check the five relaxed bounds and affine
// coefficients for Erdos7K6Uncond11.lean. Applying these to arbitrary
// configurations requires the partition, overlap and extension arguments.
// Author: @staccoverflow

#include "bell6.hpp"

using namespace bell6;

constexpr int Q = 9;
constexpr int64_t LINE_UB = 2 * (12 * Q + 1) * SCALE;

constexpr bool passes(const Bounds& b) {
    return b.lb3d >= LINE_UB && Q * b.worstRow >= 8 * SCALE &&
           b.freeSlice >= 8 * SCALE && b.worstBr > 0;
}

// Lock the exact integer boundaries, including the first passing row.
// The five real rows all clear the thresholds and would also pass weaker tests.
static_assert(passes({2180000, 80000, 8889, 1}));
static_assert(!passes({2179999, 80000, 8889, 1}));
static_assert(!passes({2180000, 79999, 8889, 1}));
static_assert(!passes({2180000, 80000, 8888, 1}));
static_assert(!passes({2180000, 80000, 8889, 0}));

int main(int argc, char**) {
    require(argc == 1, "no arguments supported");
    const Tables tables;
    Counts counts;
    bool all_ok = true;
    for (auto [f0, name] : orbits) {
        const auto b = tables.relax(Q, f0, counts);
        const int64_t margin = b.lb3d - LINE_UB;
        const bool ok = passes(b);
        if (!ok) all_ok = false;

        std::cout << "base " << Q << ' ' << f0 << ' ' << name << ' '
                  << b.lb3d << ' ' << LINE_UB << ' ' << margin << ' '
                  << b.freeSlice << ' ' << b.worstRow << ' ' << b.worstBr
                  << (ok ? " PASS\n" : " FAIL\n");
    }
    return counts.finish(all_ok, false);
}
