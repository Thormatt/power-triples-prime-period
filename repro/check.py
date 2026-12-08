"""Check the alternating-color counts against the quadratic excess and class number.

Usage: python3 check.py [prime_bound]. Uses integer arithmetic and no external packages.
"""
import sys
from math import gcd, isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def tile_hits(p):
    """Enumerate each pair (x,d), explicitly computing the three colours."""
    steps = [(d, pow(d, (p - 1) // 2, p)) for d in range(p)]
    return sum(
        (x % 2) == ((x + d) % p) % 2 == ((x + s) % p) % 2
        for x in range(p) for d, s in steps
    )


def imaginary_class_number(p):
    """Count primitive reduced positive definite forms [a,b,c] with b²−4ac=−p."""
    count = 0
    for a in range(1, isqrt(p // 3) + 1):
        for b in range(-a, a + 1):
            c, rem = divmod(b * b + p, 4 * a)
            if rem or c < a or gcd(a, b, c) != 1:
                continue
            if b < 0 and (abs(b) == a or a == c):
                continue
            count += 1
    return count


def exhaustive_minimum(p):
    """Enumerate all labelled two-colourings, counting each (x,d) by bit rotations."""
    mask = (1 << p) - 1
    steps = [(d, pow(d, (p - 1) // 2, p)) for d in range(p)]
    best, count = p * p + 1, 0
    for red in range(mask + 1):
        # Bit x of shift[t] is the colour of (x+t) modulo p.
        shifts = [(red >> t) | ((red << (p - t)) & mask) for t in range(p)]
        hits = sum((mask ^ ((red ^ shifts[d]) | (red ^ shifts[s]))).bit_count()
                   for d, s in steps)
        if hits < best:
            best, count = hits, 1
        elif hits == best:
            count += 1
    return best, count


def check_prime(p):
    m = (p - 1) // 2
    squares = {r * r % p for r in range(1, p)}
    excess = sum(1 if x in squares else -1 for x in range(1, m + 1))
    chi_two = 1 if 2 in squares else -1
    h = imaginary_class_number(p)
    hits = tile_hits(p)
    assert hits == p + m - chi_two * excess, (p, hits, excess)
    if p == 3:
        assert (h, excess, hits) == (1, 1, 5)
    else:
        assert excess == (2 - chi_two) * h, (p, excess, h)
        assert hits == p + m + (1 - 2 * chi_two) * h, (p, hits, h)
    assert hits < 2 * p
    return m, hits, excess, h


if __name__ == "__main__":
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 499
    if bound < 3:
        raise SystemExit("choose a prime bound of at least 3")
    rows = [(p, *check_prime(p)) for p in range(3, bound + 1, 4) if is_prime(p)]
    print("p  degree  hits  excess  h(-p)")
    for row in rows[:12]:
        print(*row)
    print(f"All {len(rows)} eligible primes through {bound} passed.")
    print("p  colourings  minimum  minimizers")
    for p in [3, 7, 11, 19]:
        if p <= bound:
            best, count = exhaustive_minimum(p)
            assert (best, count) == (tile_hits(p), 2 * p), (p, best, count)
            print(p, 1 << p, best, count)
