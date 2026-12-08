// Exhaustive minimum of T over ALL 2-colourings of Z_p (bitmask), p = 3 mod 4, k=(p-1)/2.
// usage: exh p part nparts   (colourings with c(0)=0; minimizer count is doubled for the colour swap)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv) {
    int p = atoi(argv[1]);
    int part = argc > 2 ? atoi(argv[2]) : 0, nparts = argc > 3 ? atoi(argv[3]) : 1;
    int k = (p - 1) / 2;
    uint64_t full = (p == 64) ? ~0ULL : ((1ULL << p) - 1);
    int sh1[64], sh2[64];
    for (int d = 0; d < p; d++) {
        long e = 1;
        if (d == 0) e = 0; else { for (int i = 0; i < k; i++) e = (e * d) % p; }
        sh1[d] = d % p; sh2[d] = (int)e;
    }
    // bit x of rot(m,s) = bit (x+s mod p) of m
    uint64_t total = 1ULL << (p - 1);              // c(0)=0 -> top bit... use bit0 = 0: masks even
    uint64_t lo = total / nparts * part, hi = (part == nparts - 1) ? total : total / nparts * (part + 1);
    int best = 1 << 30; uint64_t cnt = 0;
    for (uint64_t h = lo; h < hi; h++) {
        uint64_t m = h << 1;                         // bit 0 (colour of residue 0) = 0
        int T = 0;
        for (int d = 0; d < p; d++) {
            int s = sh1[d], t = sh2[d];
            uint64_t B = s ? (((m >> s) | (m << (p - s))) & full) : m;
            uint64_t C = t ? (((m >> t) | (m << (p - t))) & full) : m;
            uint64_t bad = (m ^ B) | (m ^ C);
            T += p - __builtin_popcountll(bad & full);
        }
        if (T < best) { best = T; cnt = 1; } else if (T == best) cnt++;
    }
    printf("p=%d part=%d/%d min=%d count_with_c0=0=%llu\n", p, part, nparts, best, (unsigned long long)cnt);
    return 0;
}
