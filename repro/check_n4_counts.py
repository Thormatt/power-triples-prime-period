"""claude, 2026-12-08: own check of the N4 intermediate counts for primes p = 1 mod 4 (not copied from codex's check.py)."""
def chi(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
def isprime(n): return n > 1 and all(n % i for i in range(2, int(n ** .5) + 1))
bad = []; cnt = 0
for p in range(5, 400):
    if not (isprime(p) and p % 4 == 1): continue
    cnt += 1; q = (p - 1) // 4
    # (1) opposite steps share the Euler sign: d^k = chi(d) = chi(-d)
    for d in range(1, p):
        k = (p - 1) // 2
        s = pow(d, k, p); sign = 1 if s == 1 else -1 if s == p - 1 else None
        if sign is None or sign != chi(d, p) or chi(-d, p) != chi(d, p): bad.append(("sign", p, d))
    # (2) Paley common-neighbour count for 0,t: #{y : chi(y)=1, chi(y-t)=1} = (p-3-2chi(t))/4
    for t in range(1, p):
        c = sum(1 for y in range(p) if chi(y, p) == 1 and chi(y - t, p) == 1)
        if 4 * c != p - 3 - 2 * chi(t, p): bad.append(("paley", p, t))
    # (3) mixed weight w(z) = [z square] + [z-1 nonsquare]: q cells of weight 2, q+1 of weight 0
    w = [(chi(z, p) == 1) + (chi(z - 1, p) == -1) for z in range(p)]
    if w.count(2) != q or w.count(0) != q + 1: bad.append(("weights", p, w.count(2), w.count(0)))
    # (4) first-half character sum vanishes
    if sum(chi(j, p) for j in range(1, (p - 1) // 2 + 1)) != 0: bad.append(("half", p))
print(f"{cnt} primes p = 1 mod 4 in [5, 400): failures = {bad}")
