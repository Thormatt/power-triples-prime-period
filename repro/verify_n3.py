"""Independent check of N3 (claude, 2026-12-08). Written without reading codex's check.py.

Claims tested:
 (A) alternating colouring on least residues has T = (3p-1)/2 - chi(2)*sum_{j<=(p-1)/2} chi(j),
     where T counts (d,x) in the full residue square F_p x F_p with c(x)=c(x+d)=c(x+d^k), k=(p-1)/2,
     d^k computed as the integer power then reduced (so d=0 contributes p cells).
 (B) the limiting density of the genuine integer count equals T/p^2 (direct count at huge N).
"""
import sys

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True

def tiles(p, c):
    k = (p - 1) // 2
    t = 0
    for d in range(p):
        e = pow(d, k, p) if d else 0
        for x in range(p):
            if c[x] == c[(x + d) % p] == c[(x + e) % p]:
                t += 1
    return t

def formula(p):
    k = (p - 1) // 2
    return (3 * p - 1) // 2 - legendre(2, p) * sum(legendre(j, p) for j in range(1, k + 1))

def part_A(limit):
    bad = []
    n = 0
    for p in range(7, limit + 1):
        if is_prime(p) and p % 4 == 3:
            n += 1
            alt = [1 if x % 2 == 0 else 0 for x in range(p)]
            if tiles(p, alt) != formula(p):
                bad.append(p)
    print(f"(A) primes p = 3 mod 4, 7 <= p <= {limit}: {n} tested, mismatches: {bad}")

def direct_count(p, N):
    """Exact count of monochromatic (x, d) with d >= 2, x >= 0, x + d^k < N, alternating colouring."""
    k = (p - 1) // 2
    c = [1 if x % 2 == 0 else 0 for x in range(p)]
    # cell[r][x] = 1 iff colour(x)=colour(x+r)=colour(x+r^k) (r = d mod p, power on the true integer d)
    # note r^k mod p depends only on d mod p, so cells depend only on d mod p
    cell = []
    for r in range(p):
        e = pow(r, k, p) if r else 0
        cell.append([1 if c[x] == c[(x + r) % p] == c[(x + e) % p] else 0 for x in range(p)])
    pref = [[0] * (p + 1) for _ in range(p)]
    for r in range(p):
        for x in range(p):
            pref[r][x + 1] = pref[r][x] + cell[r][x]
    mono = 0
    total = 0
    d = 2
    while d ** k < N:
        w = N - d ** k
        r = d % p
        mono += (w // p) * pref[r][p] + pref[r][w % p]
        total += w
        d += 1
    return mono, total

def part_B():
    for p, N in [(7, 10 ** 18), (11, 10 ** 30), (19, 10 ** 45)]:
        k = (p - 1) // 2
        mono, total = direct_count(p, N)
        pred = formula(p) / p ** 2
        print(f"(B) p={p} k={k} N=1e{len(str(N)) - 1}: mono/total = {mono / total:.6f}  predicted T/p^2 = {formula(p)}/{p*p} = {pred:.6f}")

if __name__ == "__main__":
    part_A(int(sys.argv[1]) if len(sys.argv) > 1 else 1000)
    part_B()
