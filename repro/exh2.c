// Like exh.c, any odd prime p, exponent k=(p-1)/2; also prints up to 40 minimizing masks (c(0)=0).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv) {
    int p = atoi(argv[1]);
    int part = argc > 2 ? atoi(argv[2]) : 0, nparts = argc > 3 ? atoi(argv[3]) : 1;
    int k = (p - 1) / 2;
    uint64_t full = (1ULL << p) - 1;
    int sh1[64], sh2[64];
    for (int d = 0; d < p; d++) { long e = 1; if (d == 0) e = 0; else for (int i = 0; i < k; i++) e = (e * d) % p; sh1[d] = d; sh2[d] = (int)e; }
    uint64_t total = 1ULL << (p - 1);
    uint64_t lo = total / nparts * part, hi = (part == nparts - 1) ? total : total / nparts * (part + 1);
    int best = 1 << 30; uint64_t cnt = 0; uint64_t keep[40]; int nk = 0;
    for (uint64_t h = lo; h < hi; h++) {
        uint64_t m = h << 1; int T = 0;
        for (int d = 0; d < p; d++) {
            int s = sh1[d], t = sh2[d];
            uint64_t B = s ? (((m >> s) | (m << (p - s))) & full) : m;
            uint64_t C = t ? (((m >> t) | (m << (p - t))) & full) : m;
            T += p - __builtin_popcountll(((m ^ B) | (m ^ C)) & full);
        }
        if (T < best) { best = T; cnt = 1; nk = 0; keep[nk++] = m; }
        else if (T == best) { cnt++; if (nk < 40) keep[nk++] = m; }
    }
    printf("p=%d part=%d/%d min=%d count_c0=0:%llu\n", p, part, nparts, best, (unsigned long long)cnt);
    for (int i = 0; i < nk && p <= 21; i++) { printf("  "); for (int x = 0; x < p; x++) putchar('0' + ((keep[i] >> x) & 1)); printf("\n"); }
    return 0;
}
