// Independent CRT enumeration. Intersect the periodic residue lists before testing primality.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using I = std::int64_t;
constexpr I left_period = 4849845;  // 3*5*7*11*13*17*19
constexpr I right_period = 765049;  // 23*29*31*37

I offset(int i) { return I(2*i+1)*(2*i+1); }

bool admissible(I n, I m) {
    for (int i = 0; i < 18; ++i)
        if (std::gcd(2*n + offset(i), m) != 1) return false;
    return true;
}

bool prime(I v) {
    if (v < 2 || v % 2 == 0) return v == 2;
    for (I f = 3; f*f <= v; f += 2)
        if (v % f == 0) return false;
    return true;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const I limit = std::stoll(argv[1]);
    if (limit < 1000 || limit > 1000000000000LL) return 2;
    I inverse = 1;
    while ((inverse*left_period) % right_period != 1) ++inverse;
    std::vector<I> left, right;
    for (I r = 0; r < left_period; ++r)
        if (admissible(r,left_period)) left.push_back(r);
    for (I r = 0; r < right_period; ++r)
        if (admissible(r,right_period)) right.push_back((r*inverse) % right_period);
    std::sort(right.begin(), right.end());
    const auto size = right.size();
    for (std::size_t i = 0; i < size; ++i) right.push_back(right[i]+right_period);
    // Each lookup simultaneously screens all 18 terms against two prime divisors.
    std::vector<int> moduli{41*43,47*53,59*61,67*71,73*79,83*89,97*101,103*107,109*113,
                             127*131,137*139,149*151,157*163,167*173,179*181,191*193,197*199};
    std::vector<std::vector<bool>> tables;
    for (const int m : moduli) {
        tables.emplace_back(m,false);
        for (int r = 0; r < m; ++r) tables.back()[r] = admissible(r,m);
    }
    auto inspect = [&](I n) {
        for (int i = 0; i < 18; ++i)
            if (!prime(2*n+offset(i))) return;
        std::cout << n << ' ' << (prime(2*n+offset(18)) ? "at least 19" : "exactly 18") << '\n';
    };
    for (I n = 1; n <= 1000; ++n) inspect(n);
    I combinations = 0;
    for (const I r : left) {
        if (r > limit) continue;
        const I shift = (r*inverse) % right_period;
        const I max_j = (limit-r) / left_period;
        // The periods' product exceeds the maximum supported limit.
        auto cur = std::lower_bound(right.begin(),right.end(),shift);
        while (cur != right.end() && *cur <= shift + max_j) {
            I n = r + left_period * (*cur++ - shift);
            if (n <= 1000) continue;
            ++combinations;
            bool ok = true;
            for (std::size_t i = 0; i < moduli.size(); ++i)
                if (!tables[i][n % moduli[i]]) { ok=false; break; }
            if (ok) inspect(n);
        }
    }
    std::cout << "Checked indices 1 through " << limit << "; " << combinations
              << " above 1000 passed the two CRT periods.\n";
}
