// Upper bound for a negative odd fundamental discriminant using primitive ideals.
// Input: one absolute discriminant per line. Output: discriminant and integer bound.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using i64 = std::int64_t;
using u128 = unsigned __int128;
using i128 = __int128;

u128 positive_integer(const std::string& s) {
    u128 n = 0;
    if (s.empty() || s.size() > 28) throw std::invalid_argument("expected at most 28 digits");
    for (char c : s) {
        if (c < '0' || c > '9') throw std::invalid_argument("expected a positive integer");
        n = 10*n + (c-'0');
    }
    if (!n) throw std::invalid_argument("zero discriminant");
    return n;
}

u64 isqrt(u128 n) {
    u64 lo = 0, hi = 1;
    while (u128(hi)*hi <= n) hi *= 2;
    while (hi-lo > 1) {
        u64 mid = lo + (hi-lo)/2;
        if (u128(mid)*mid <= n) lo = mid;
        else hi = mid;
    }
    return lo;
}

int power_bit_length(u64 base, int exponent) {
    std::vector<u64> limbs(1,1);
    for (int i=0; i<exponent; ++i) {
        u64 carry=0;
        for (u64& word : limbs) {
            u128 product=u128(word)*base+carry;
            word=u64(product);
            carry=u64(product>>64);
        }
        if (carry) limbs.push_back(carry);
    }
    return 64*int(limbs.size())-__builtin_clzll(limbs.back());
}

// Last integer N with N^scale < 2^(k+1). After scale buckets N doubles
// and may gain one. The bit length test uses exact integer arithmetic.
std::vector<u64> endpoints(int scale, u64 maximum) {
    std::vector<u64> ends(scale, 1);
    for (int k = scale; ends.back() < maximum; ++k) {
        u64 lower = 2*ends[k-scale];
        ends.push_back(lower + (power_bit_length(lower+1,scale) <= k+1));
    }
    return ends;
}

std::vector<int> prime_list(int limit) {
    std::vector<bool> composite(limit+1);
    for (int p = 2; i64(p)*p <= limit; ++p) {
        if (!composite[p])
            for (int j = p*p; j <= limit; j += p) composite[j] = true;
    }
    std::vector<int> primes;
    for (int p = 2; p <= limit; ++p) if (!composite[p]) primes.push_back(p);
    return primes;
}

// The cumulative number of possible primes dominates pi(x) at every bucket.
// Beyond the exact sieve use Dusart (6.6) and log(2) > 6931/10000.
std::vector<i64> possible_primes(const std::vector<u64>& ends, int scale,
                                 int exact_limit, const std::vector<int>& primes) {
    std::vector<i64> counts(ends.size());
    u64 previous = 0;
    for (std::size_t k = 0; k < ends.size(); ++k) {
        u64 x = ends[k], cumulative;
        if (x <= u64(exact_limit)) {
            cumulative = std::upper_bound(primes.begin(), primes.end(), int(x)) - primes.begin();
        } else {
            // Here the bucket contains an integer, hence x >= 2^(k/scale).
            if (k == 0 || ends[k-1] == x) throw std::logic_error("empty high bucket");
            if (6931*k <= 11000*u64(scale))
                throw std::logic_error("invalid logarithm bound");
            u64 denominator = 6931*k - 11000*u64(scale);
            cumulative = u64(u128(10000)*scale*x / denominator);
        }
        cumulative = std::max(previous, cumulative);
        counts[k] = i64(cumulative-previous);
        previous = cumulative;
    }
    return counts;
}

int quadratic_symbol(unsigned a, unsigned p) {
    int sign = 1;
    while (a) {
        int twos = __builtin_ctz(a);
        a >>= twos;
        if ((twos & 1) && (p%8 == 3 || p%8 == 5)) sign = -sign;
        if (a%4 == 3 && p%4 == 3) sign = -sign;
        unsigned r = p % a;
        p = a;
        a = r;
    }
    return p == 1 ? sign : 0;
}

struct KnownPrime { unsigned p; int bucket; };

i64 upper_bound_for(u128 A, int L, const std::vector<KnownPrime>& known,
                    const std::vector<i64>& possible) {
    std::vector<i64> split(possible.begin(), possible.begin()+L+1), ramified(L+1);
    for (auto [p,k] : known) {
        if (k > L) break;
        int chi;
        if (p == 2) chi = (A%8 == 7) ? 1 : -1; // D=-A is odd and D=1 mod 4.
        else chi = quadratic_symbol((p-unsigned(A%p))%p, p);
        if (chi != 1) --split[k];
        if (!chi) ++ramified[k];
    }
    constexpr i64 limit = i64(1) << 55;
    std::vector<i64> derivative(L+1), f(L+1);
    for (int k = 1; k <= L; ++k) {
        if (split[k] < 0) throw std::logic_error("negative prime multiplicity");
        for (int j=k, e=1; j<=L; j+=k, ++e) {
            i64 contribution = (e%2) ? 2*split[k]+ramified[k] : -ramified[k];
            i128 next=i128(derivative[j])+i128(k)*contribution;
            if (next < -limit || next > limit) throw std::overflow_error("log derivative");
            derivative[j]=i64(next);
        }
    }
    // L < 16000 and both factors in every product have magnitude <= 2^55.
    // Thus each exact dot product has magnitude below 2^124.
    f[0] = 1;
    i128 total = 1;
    for (int n = 1; n <= L; ++n) {
        i128 numerator = 0;
        for (int j = 1; j <= n; ++j) numerator += i128(derivative[j])*f[n-j];
        if (numerator < 0 || numerator % n || numerator/n > limit)
            throw std::overflow_error("coefficient recurrence");
        f[n] = i64(numerator/n);
        total += f[n];
    }
    if (total > std::numeric_limits<i64>::max()) throw std::overflow_error("upper bound");
    return i64(total);
}

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::invalid_argument("pass logarithm scale and splitting-prime cutoff");
        int scale=std::stoi(argv[1]), cutoff=std::stoi(argv[2]);
        if (scale<2 || scale>256 || cutoff<2 || cutoff>5000000)
            throw std::invalid_argument("unsupported scale or prime cutoff");
        std::vector<std::string> inputs;
        std::vector<u128> discriminants;
        std::vector<u64> norm_bounds;
        for (std::string s; std::cin >> s;) {
            u128 A=positive_integer(s);
            if (A<=4 || A%4!=3) throw std::invalid_argument("expected odd discriminant D=-A<-4");
            inputs.push_back(s);
            discriminants.push_back(A);
            norm_bounds.push_back(isqrt(A/3));
        }
        if (inputs.empty()) return 0;
        auto ends=endpoints(scale,*std::max_element(norm_bounds.begin(),norm_bounds.end()));
        if (ends.size()>16000) throw std::overflow_error("bucket dimension");
        int exact_limit=std::max(100000,cutoff);
        auto primes=prime_list(exact_limit);
        auto possible=possible_primes(ends,scale,exact_limit,primes);
        std::vector<KnownPrime> known;
        for (int p : primes) {
            if (p>cutoff || u64(p)>ends.back()) break;
            int k=int(std::lower_bound(ends.begin(),ends.end(),u64(p))-ends.begin());
            known.push_back({unsigned(p),k});
        }
        for (std::size_t i=0; i<inputs.size(); ++i) {
            int L=int(std::lower_bound(ends.begin(),ends.end(),norm_bounds[i])-ends.begin());
            std::cout << inputs[i] << '\t' << upper_bound_for(discriminants[i],L,known,possible) << '\n';
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
