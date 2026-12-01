// Independent divisor-sum pass over the certified fundamental discriminants.
// Build with c++ -O3 -std=c++17 check-shape-mirror-sums.cpp -o mirror-sums
// Usage: mirror-sums scale ternary_precision odd_exponent... < absolute-discriminants.txt
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;
constexpr int max_powers = 16;
using Weights = std::array<int, max_powers>;
constexpr Integer maximum_discriminant = 1'000'000'000'000'000LL;

int square_root(Integer n) {
    int r = static_cast<int>(std::sqrt(static_cast<long double>(n)));
    while (Integer(r + 1) * (r + 1) <= n) ++r;
    while (Integer(r) * r > n) --r;
    return r;
}

std::vector<int> make_primes(int bound) {
    std::vector<bool> composite(bound + 1);
    std::vector<int> primes;
    for (int n = 3; n <= bound; n += 2) {
        if (composite[n]) continue;
        primes.push_back(n);
        for (Integer j = Integer(n) * n; j <= bound; j += 2 * n) composite[j] = true;
    }
    return primes;
}

int modular_power(Integer x, int n, int p) {
    Integer result = 1;
    while (n) {
        if (n & 1) result = result * x % p;
        x = x * x % p;
        n /= 2;
    }
    return static_cast<int>(result);
}

// Cipolla's algorithm, using pairs for F_p[sqrt(w)].
int residue_root(int d, int p) {
    if (d == 0) return 0;
    if (p % 4 == 3) {
        int x = modular_power(d, (p + 1) / 4, p);
        return Integer(x) * x % p == d ? x : -1;
    }
    if (modular_power(d, (p - 1) / 2, p) != 1) return -1;
    Integer a = 0, w = 0;
    for (;; ++a) {
        w = (a * a - d + p) % p;
        if (modular_power(w, (p - 1) / 2, p) == p - 1) break;
    }
    Integer x = 1, y = 0, u = a, v = 1;
    for (int power = (p + 1) / 2; power; power /= 2) {
        if (power & 1) {
            Integer real = (x * u + (y * v % p) * w) % p;
            y = (x * v + y * u) % p;
            x = real;
        }
        Integer real = (u * u + (v * v % p) * w) % p;
        v = 2 * u * v % p;
        u = real;
    }
    if (y || x * x % p != d) throw std::logic_error("quadratic residue check failed");
    return static_cast<int>(x);
}

struct PrimeRoot { int prime, first, second; };

std::vector<int> sum_field(Integer d, const std::vector<int>& primes,
                           int modulus, const std::vector<int>& powers) {
    const int traces = (square_root(d - 1) + 1) / 2;
    const int bound = square_root((d - 1) / 4);
    const int columns = static_cast<int>(powers.size());
    std::vector<PrimeRoot> roots;
    for (int prime : primes) {
        if (prime > bound) break;
        int root = residue_root(static_cast<int>(d % prime), prime);
        if (root < 0) continue;
        auto index = [prime](int x) { return (x % 2 ? x - 1 : x + prime - 1) / 2; };
        roots.push_back({prime, index(root), root ? index(prime - root) : -1});
    }
    std::vector<int> result(columns, 0);
    constexpr int block = 524288;
    for (int start = 0; start < traces; start += block) {
        int size = std::min(block, traces - start);
        std::vector<Integer> residual(size);
        std::vector<int> weights(size * columns, 1);
        for (int j = 0; j < size; ++j) {
            Integer b = 2LL * (start + j) + 1;
            residual[j] = (d - b * b) / 4;
        }
        for (const auto& hit : roots) {
            int p = hit.prime, offset = start % p;
            Weights base{};
            for (int k = 0; k < columns; ++k) base[k] = modular_power(p % modulus, powers[k], modulus);
            auto accumulate = [&](int initial) {
                if (initial < 0) return;
                int first = (initial - offset + p) % p;
                for (int j = first; j < size; j += p) {
                    int multiplicity = 0;
                    do { residual[j] /= p; ++multiplicity; } while (residual[j] % p == 0);
                    for (int k = 0; k < columns; ++k) {
                        Integer geometric = 1 + base[k];
                        for (int e = 1; e < multiplicity; ++e)
                            geometric = (1 + base[k] * geometric) % modulus;
                        int& weight = weights[j * columns + k];
                        weight = static_cast<int>(weight * geometric % modulus);
                    }
                }
            };
            accumulate(hit.first);
            accumulate(hit.second);
        }
        for (int j = 0; j < size; ++j) {
            const int residue = static_cast<int>(residual[j] % modulus);
            for (int k = 0; k < columns; ++k) {
                Integer factor = residual[j] == 1 ? 1 : 1 + modular_power(residue, powers[k], modulus);
                result[k] = static_cast<int>((result[k] + weights[j * columns + k] * factor) % modulus);
            }
        }
    }
    return result;
}

int read_option(const char* option, int minimum, int maximum) {
    std::string s(option);
    if (s.empty() || s.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("expected a decimal integer");
    int value = std::stoi(s);
    if (value < minimum || value > maximum) throw std::invalid_argument("option outside bounds");
    return value;
}

int main(int argc, char** argv) {
    try {
        if (argc < 4 || argc - 3 > max_powers)
            throw std::invalid_argument("use: mirror-sums scale ternary_precision odd_exponent...");
        int scale = read_option(argv[1], 1, 27), precision = read_option(argv[2], 1, 14);
        if (scale % 2 == 0) throw std::invalid_argument("scale must be odd");
        int modulus = 1;
        for (int j = 0; j < precision; ++j) modulus *= 3;
        std::vector<int> powers;
        for (int j = 3; j < argc; ++j) {
            int exponent = read_option(argv[j], 1, 31);
            if (exponent % 2 == 0 || (!powers.empty() && exponent <= powers.back()))
                throw std::invalid_argument("supply distinct increasing odd exponents");
            powers.push_back(exponent);
        }
        Integer absolute, largest = 0;
        std::vector<Integer> fields;
        while (std::cin >> absolute) {
            if (absolute <= 0 || absolute > maximum_discriminant || absolute % 72 != 39)
                throw std::invalid_argument("expected |D|=3d with d=13 mod 24, in the census range");
            fields.push_back(absolute);
            largest = std::max(largest, absolute);
        }
        if (!std::cin.eof() || fields.empty()) throw std::invalid_argument("invalid input list");
        auto primes = make_primes(square_root(largest * scale * scale / 12));
        std::cout << "absD";
        for (int j : powers) std::cout << "\tM" << j << "_at_" << scale * scale << "d_mod_" << modulus;
        std::cout << '\n';
        for (Integer n : fields) {
            auto sums = sum_field(n / 3 * scale * scale, primes, modulus, powers);
            std::cout << n;
            for (int x : sums) std::cout << '\t' << x;
            std::cout << '\n' << std::flush;
        }
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
