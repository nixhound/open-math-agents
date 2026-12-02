// Exhaustively find the indices where A354499 begins with at least 18 primes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Int = std::int64_t;
constexpr int length = 18;

int square(int k) { return (2*k+1)*(2*k+1); }

struct Filter {
    int p;
    std::vector<bool> allowed;

    explicit Filter(int prime) : p(prime), allowed(prime, true) {
        for (int r = 0; r < p; ++r)
            for (int k = 0; k < length; ++k)
                if ((2*r + square(k)) % p == 0) allowed[r] = false;
    }
};

std::vector<int> primes_through_root(Int maximum) {
    int root = 1;
    while (Int(root)*root < maximum) ++root;
    std::vector<bool> prime(root+1, true);
    std::vector<int> primes;
    for (int p = 2; p <= root; ++p) {
        if (!prime[p]) continue;
        primes.push_back(p);
        for (Int v = Int(p)*p; v <= root; v += p) prime[v] = false;
    }
    return primes;
}

bool is_prime(Int v, const std::vector<int>& primes) {
    if (v < 2) return false;
    for (int p : primes) {
        if (Int(p)*p > v) break;
        if (v % p == 0) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const Int limit = std::stoll(argv[1]);
    if (limit < 1000 || limit > 1000000000000LL) return 2;
    const auto primes = primes_through_root(2*limit + square(length));
    std::vector<Filter> filters;
    for (int p : primes)
        if (p > 2 && p <= 997) filters.emplace_back(p);
    auto inspect = [&](Int n) {
        for (int k = 0; k < length; ++k)
            if (!is_prime(2*n + square(k), primes)) return;
        std::cout << n << ' ' << (is_prime(2*n + square(length), primes) ? "at least 19" : "exactly 18") << '\n';
    };
    // Small prime terms may equal a sieve divisor: handle this prefix independently.
    for (int n = 1; n <= 1000; ++n) inspect(n);
    std::vector<int> residues{0};
    int period = 1;
    for (const auto& f : filters) {
        if (f.p > 19) break;
        std::vector<int> next;
        for (int j = 0; j < f.p; ++j)
            for (int r : residues) {
                const int v = j*period + r;
                if (f.allowed[v % f.p]) next.push_back(v);
            }
        residues.swap(next);
        period *= f.p;
    }
    constexpr int second = 23*29*31*37;
    std::vector<bool> keep(second, true);
    for (const auto& f : filters)
        if (f.p >= 23 && f.p <= 37)
            for (int r = 0; r < second; ++r)
                if (!f.allowed[r % f.p]) keep[r] = false;
    Int trial_candidates = 0;
    for (Int base = 0; base <= limit; base += period)
        for (int r : residues) {
            Int n = base+r;
            if (n <= 1000 || n > limit || !keep[n % second]) continue;
            bool viable = true;
            for (const auto& f : filters)
                if (f.p > 37 && !f.allowed[n % f.p]) { viable = false; break; }
            if (viable) { ++trial_candidates; inspect(n); }
        }
    std::cout << "Checked indices 1 through " << limit << "; " << trial_candidates
              << " above 1000 required final trial division.\n";
}
