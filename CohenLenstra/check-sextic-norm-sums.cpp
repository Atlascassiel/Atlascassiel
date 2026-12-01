// Exact census for the slope-three four-cubic family up to an absolute discriminant.
// Build with: c++ -std=c++17 -O3 check-sextic-norm-sums.cpp -o check-sextic-norm-sums
// Running with no argument uses the published absolute-discriminant cutoff.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using i64 = std::int64_t;
using u64 = std::uint64_t;
constexpr u64 max_cutoff = 1'000'000'000'000'000ULL;

u64 integer_sqrt(u64 value) {
    u64 root = static_cast<u64>(std::sqrt(static_cast<long double>(value)));
    while ((root + 1) * (root + 1) <= value) ++root;
    while (root * root > value) --root;
    return root;
}

std::vector<int> primes_through(int bound) {
    std::vector<bool> composite(bound + 1);
    std::vector<int> primes;
    for (int p = 2; p <= bound; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (i64 n = i64(p) * p; n <= bound; n += p) composite[n] = true;
    }
    return primes;
}

int power_mod(int base, int exponent, int prime) {
    i64 product = 1, factor = base;
    while (exponent) {
        if (exponent & 1) product = product * factor % prime;
        factor = factor * factor % prime;
        exponent /= 2;
    }
    return static_cast<int>(product);
}

// Tonelli-Shanks for an odd prime. Return -1 when the residue is a nonsquare.
int root_mod(int residue, int p) {
    if (!residue) return 0;
    if (p % 4 == 3) {
        int r = power_mod(residue, (p + 1) / 4, p);
        return i64(r) * r % p == residue ? r : -1;
    }
    if (power_mod(residue, (p - 1) / 2, p) != 1) return -1;
    int odd = p - 1, m = 0;
    while (!(odd & 1)) { odd /= 2; ++m; }
    int z = 2;
    while (power_mod(z, (p - 1) / 2, p) == 1) ++z;
    int c = power_mod(z, odd, p);
    int r = power_mod(residue, (odd + 1) / 2, p);
    int t = power_mod(residue, odd, p);
    while (t != 1) {
        int i = 0, v = t;
        while (v != 1 && i < m) { v = i64(v) * v % p; ++i; }
        if (i == m) throw std::logic_error("invalid square-root state");
        int b = power_mod(c, 1 << (m - i - 1), p);
        r = i64(r) * b % p;
        c = i64(b) * b % p;
        t = i64(t) * c % p;
        m = i;
    }
    if (i64(r) * r % p != residue) throw std::logic_error("invalid square root");
    return r;
}

bool squarefree(u64 d, const std::vector<int>& primes) {
    for (int p : primes) {
        u64 square = u64(p) * p;
        if (square > d) break;
        if (d % square == 0) return false;
    }
    return true;
}

struct NormSum { u64 sum = 0; int active = 0; int candidates = 0; };

NormSum norm_sum(u64 d, const std::vector<int>& primes) {
    if (d % 8 != 5 || d % 3 != 1) throw std::invalid_argument("wrong mirror discriminant");
    int count = static_cast<int>((integer_sqrt(d - 1) + 1) / 2);
    std::vector<u64> rest(count);
    std::vector<unsigned> weight(count, 1);
    for (int i = 0; i < count; ++i) {
        u64 b = 2ULL * i + 1;
        rest[i] = (d - b * b) / 4;
    }
    const u64 limit = integer_sqrt((d - 1) / 4);
    for (int p : primes) {
        if (u64(p) > limit) break;
        if (p == 2) continue;  // Every norm argument is odd.
        int r = root_mod(static_cast<int>(d % p), p);
        if (r < 0) continue;
        auto divide_class = [&](int root) {
            int first = (root % 2 ? root - 1 : root + p - 1) / 2;
            for (int i = first; i < count; i += p) {
                if (weight[i] == 0) continue;
                unsigned exponent = 0;
                do { rest[i] /= p; ++exponent; } while (rest[i] % p == 0);
                if (p % 3 == 1) weight[i] *= exponent + 1;
                if (p % 3 == 2 && exponent % 2) weight[i] = 0;
            }
        };
        divide_class(r);
        if (r) divide_class(p - r);
    }
    NormSum result{0, 0, count};
    for (int i = 0; i < count; ++i) {
        if (!weight[i]) continue;
        // Any remaining factor is one prime above the square-root bound.
        if (rest[i] != 1) {
            if (rest[i] % 3 == 2) continue;
            if (rest[i] % 3 == 1) weight[i] *= 2;
        }
        result.sum += weight[i];
        ++result.active;
    }
    return result;
}

struct Parameters { int s, v, multiplicity; };

int main(int argc, char** argv) {
    try {
        if (argc > 2) throw std::invalid_argument("pass one positive cutoff at most");
        std::string input = argc == 2 ? argv[1] : std::to_string(max_cutoff);
        if (input.empty() || input.find_first_not_of("0123456789") != std::string::npos)
            throw std::invalid_argument("expected decimal digits");
        u64 cutoff = std::stoull(input);
        if (!cutoff || cutoff > max_cutoff) throw std::out_of_range("cutoff must lie in [1, 10^15]");
        auto primes = primes_through(static_cast<int>(integer_sqrt(cutoff / 3)));
        std::map<u64, Parameters> fields;
        for (int v = 3; ; v += 6) {
            i64 v3 = i64(v) * v * v;
            if (u64(3 * 64 * v3 * v3) > cutoff) break; // F(t,1)>64 throughout the sector.
            if (v % 5 == 0) continue;
            for (int s = v; 5 * s <= 12 * v; s += 2) {
                if (s % 3 == 0 || (s + v) % 5 || std::gcd(s, v) != 1) continue;
                i64 a = i64(s) * s * s - 28 * v3;
                i64 d = a * a - 108 * v3 * v3;
                if (d <= 0 || u64(d) > cutoff / 3 || !squarefree(d, primes)) continue;
                auto pos = fields.emplace(u64(d), Parameters{s, v, 0}).first;
                ++pos->second.multiplicity;
            }
        }
        std::cout << "absD\ts\tv\tmultiplicity\tS\tS_mod_27\tactive_norms\todd_traces\n";
        for (const auto& [d, parameters] : fields) {
            auto result = norm_sum(d, primes);
            if (!result.sum || result.sum % 9) throw std::logic_error("forced factor nine missing");
            std::cout << 3*d << '\t' << parameters.s << '\t' << parameters.v << '\t'
                      << parameters.multiplicity << '\t' << result.sum << '\t' << result.sum % 27
                      << '\t' << result.active << '\t' << result.candidates << '\n';
        }
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
