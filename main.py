import os
from math import gcd, isqrt


def _small_primes():
    sieve = bytearray(b"\x01") * 1000
    sieve[0:2] = b"\x00\x00"
    for i in range(2, 32):
        if sieve[i]:
            sieve[i * i:1000:i] = b"\x00" * len(range(i * i, 1000, i))
    return [i for i in range(2, 1000) if sieve[i]]


PRIMES = _small_primes()
PRIMORIAL = 1
for _p in PRIMES:
    PRIMORIAL *= _p

# Deterministic for every n < 2^64 (Jaeschke / Sorenson-Webster set).
BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
BASES_32 = (2, 7, 61)


def is_prime(n):
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in BASES_32 if n < 4294967296 else BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    c = 1
    while True:
        y = 2
        r = 1
        q = 1
        g = 1
        ys = y
        x = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                m = r - k
                if m > 64:
                    m = 64
                for _ in range(m):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                k += 64
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
        if g != n:
            return g
        c += 1


def factor_rest(n, out):
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if m <= 1000000:
            out.append(m)
            continue
        r = isqrt(m)
        if r * r == m:
            stack.append(r)
            stack.append(r)
            continue
        if is_prime(m):
            out.append(m)
            continue
        d = rho(m)
        stack.append(d)
        stack.append(m // d)


CACHE = {}


def solve_one(x):
    hit = CACHE.get(x)
    if hit is not None:
        return hit
    out = []
    n = x
    g = gcd(n, PRIMORIAL)
    if g > 1:
        for p in PRIMES:
            if p * p > g:
                break
            if g % p == 0:
                while n % p == 0:
                    n //= p
                    out.append(p)
                g //= p
                if g == 1:
                    break
        if g > 1:
            while n % g == 0:
                n //= g
                out.append(g)
    if n > 1:
        factor_rest(n, out)
        out.sort()
    line = " ".join(map(str, out))
    CACHE[x] = line
    return line


def main():
    name = os.listdir("/input")[0]
    with open("/input/" + name, "rb") as fh:
        nums = list(map(int, fh.read().split()))
    count = nums[0]
    lines = [solve_one(x) for x in nums[1:1 + count]]
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open("/output/" + out_name, "w") as fh:
        fh.write("\n".join(lines))
        fh.write("\n")


main()
