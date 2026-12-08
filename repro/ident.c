// Check 2(T-p) == (a-b)^2 + (p-2)*m for ALL 2-colourings of Z_p, T counted from the definition
// (d^k as integer power reduced mod p, d=0 gives p cells), m = agreeing cyclic edges, a = #ones.
// usage: ident p part nparts
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv) {
    int p = atoi(argv[1]); int part = argc > 2 ? atoi(argv[2]) : 0, np = argc > 3 ? atoi(argv[3]) : 1;
    int k = (p - 1) / 2; uint64_t full = (1ULL << p) - 1; int s2[64];
    for (int d = 0; d < p; d++) { long e = 1; if (d == 0) e = 0; else for (int i = 0; i < k; i++) e = (e * d) % p; s2[d] = (int)e; }
    uint64_t total = 1ULL << p, lo = total / np * part, hi = (part == np - 1) ? total : total / np * (part + 1);
    uint64_t bad = 0, n = 0;
    for (uint64_t m0 = lo; m0 < hi; m0++) {
        uint64_t m = m0; int T = 0;
        for (int d = 0; d < p; d++) {
            int s = d, t = s2[d];
            uint64_t B = s ? (((m >> s) | (m << (p - s))) & full) : m;
            uint64_t C = t ? (((m >> t) | (m << (p - t))) & full) : m;
            T += p - __builtin_popcountll(((m ^ B) | (m ^ C)) & full);
        }
        uint64_t sh1 = ((m >> 1) | (m << (p - 1))) & full;
        int edges = p - __builtin_popcountll((m ^ sh1) & full);
        int a = __builtin_popcountll(m), b = p - a;
        long lhs = 2L * (T - p), rhs = (long)(a - b) * (a - b) + (long)(p - 2) * edges;
        if (lhs != rhs) bad++;
        n++;
    }
    printf("p=%d part=%d/%d colourings=%llu identity_violations=%llu\n", p, part, np, (unsigned long long)n, (unsigned long long)bad);
    return 0;
}
