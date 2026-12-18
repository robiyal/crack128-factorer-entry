
import os
from math import gcd, isqrt, log


def _sieve(limit):
    flags = bytearray(b"\x01") * limit
    flags[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if flags[i]:
            step = i
            start = i * i
            flags[start:limit:step] = b"\x00" * ((limit - 1 - start) // step + 1)
    return [i for i in range(limit) if flags[i]]


PRIMES = _sieve(8192)
SMALL = [p for p in PRIMES if p < 50]

CHUNKS = []
_prod = 1
_group = []
for _p in PRIMES:
    if _p < 50:
        continue
    if _prod.bit_length() + _p.bit_length() > 2048:
        CHUNKS.append((_prod, _group, _group[0]))
        _prod = 1
        _group = []
    _prod *= _p
    _group.append(_p)
if _group:
    CHUNKS.append((_prod, _group, _group[0]))
del _prod, _group, _p


def strip(x, out):
    for p in SMALL:
        while x % p == 0:
            out.append(p)
            x //= p
        if x == 1:
            return 1
    if x < 2500:
        out.append(x)
        return 1
    for prod, group, lo in CHUNKS:
        if lo * lo > x:
            out.append(x)
            return 1
        if gcd(x, prod) > 1:
            for p in group:
                while x % p == 0:
                    out.append(p)
                    x //= p
                if x == 1:
                    return 1
            if x < 2500:
                out.append(x)
                return 1
    return x



def _mr_strong(n, a, d, s):
    x = pow(a, d, n)
    if x == 1 or x == n - 1:
        return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False


def _jacobi(a, n):
    a %= n
    result = 1
    while a:
        while a % 2 == 0:
            a //= 2
            r = n % 8
            if r == 3 or r == 5:
                result = -result
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def _lucas_strong(n):
    d_param = 5
    while True:
        j = _jacobi(d_param, n)
        if j == -1:
            break
        if j == 0:
            return abs(d_param) == n
        d_param = -(d_param + 2) if d_param > 0 else -(d_param - 2)
    p_param = 1
    q_param = (1 - d_param) // 4
    d = n + 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    u, v, qk = 1, p_param, q_param
    inv2 = (n + 1) // 2
    for bit in bin(d)[3:]:
        u = u * v % n
        v = (v * v - 2 * qk) % n
        qk = qk * qk % n
        if bit == "1":
            u, v = (p_param * u + v) * inv2 % n, (d_param * u + p_param * v) * inv2 % n
            qk = qk * q_param % n
    if u == 0 or v == 0:
        return True
    for _ in range(s - 1):
        v = (v * v - 2 * qk) % n
        qk = qk * qk % n
        if v == 0:
            return True
    return False


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    if n < 4294967296:
        for a in (2, 7, 61):
            if a % n and not _mr_strong(n, a, d, s):
                return False
        return True
    if not _mr_strong(n, 2, d, s):
        return False
    return _lucas_strong(n)



def fermat(n, steps):
    a = isqrt(n)
    if a * a == n:
        return a
    a += 1
    for _ in range(steps):
        b2 = a * a - n
        b = isqrt(b2)
        if b * b == b2:
            return a - b
        a += 1
    return None


def brent_single(n, cap=None, c=1):
    y, m = 2, 64
    g = r = q = 1
    evals = 0
    while g == 1:
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        evals += r
        k = 0
        while k < r and g == 1:
            ys = y
            take = m if m < r - k else r - k
            for _ in range(take):
                y = (y * y + c) % n
                q = q * (x - y) % n
            evals += take
            g = gcd(q, n)
            k += take
        r *= 2
        if cap is not None and evals > cap:
            return None
    if g == n:
        while True:
            ys = (ys * ys + c) % n
            g = gcd(x - ys, n)
            if g > 1:
                break
    if g == n:
        return brent_single(n, c=c + 2)
    return g



def packed_brent(ns):
    found = {}
    ns = list(ns)
    if not ns:
        return found
    big = 1
    for n in ns:
        big *= n
    y = 2 % big
    x = y
    q = 1
    r = 1
    while ns:
        x = y
        for _ in range(r):
            y = (y * y + 1) % big
        k = 0
        while k < r and ns:
            ys = y
            take = 64 if 64 < r - k else r - k
            for _ in range(take):
                y = (y * y + 1) % big
                q = q * (x - y) % big
            k += take
            if gcd(q, big) > 1:
                keep = []
                for n in ns:
                    g = gcd(q, n)
                    if g == 1:
                        keep.append(n)
                    elif g < n:
                        found[n] = g
                    else:
                        yy = ys % n
                        xx = x % n
                        while True:
                            yy = (yy * yy + 1) % n
                            g = gcd(xx - yy, n)
                            if g > 1:
                                break
                        found[n] = g if g < n else brent_single(n)
                ns = keep
                if ns:
                    big = 1
                    for n in ns:
                        big *= n
                    x %= big
                    y %= big
                    q %= big
        r *= 2
    return found


def balanced_groups(items, width=4):
    n = len(items)
    if n == 0:
        return []
    groups = (n + width - 1) // width
    base, extra = divmod(n, groups)
    out = []
    at = 0
    for i in range(groups):
        size = base + (1 if i < extra else 0)
        out.append(items[at:at + size])
        at += size
    return out



def _sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if p == 2:
        return a
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        return r if r * r % p == a else None
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


_KS_TERMS = [(p, log(p) / (p - 1)) for p in PRIMES if 2 < p <= 47]


def _multiplier(n):
    best_k, best_score = 1, None
    for k in (1, 2, 3, 5, 6, 7, 10):
        kn = k * n
        score = -0.5 * log(k)
        if kn % 8 == 1:
            score += log(2) / 2
        for p, term in _KS_TERMS:
            if pow(kn, (p - 1) // 2, p) != p - 1:
                score += term
        if best_score is None or score > best_score:
            best_k, best_score = k, score
    return best_k


_TABLES = {}


def _add_table(v):
    tab = _TABLES.get(v)
    if tab is None:
        tab = bytes(255 if i + v > 255 else i + v for i in range(256))
        _TABLES[v] = tab
    return tab


def _extract(qv, base):
    rest = qv
    mask = 0
    exps = []
    if rest < 0:
        mask |= 1
        exps.append((0, 1))
        rest = -rest
    for ci, p in enumerate(base, 1):
        if p * p > rest:
            break
        if rest % p == 0:
            e = 0
            while rest % p == 0:
                rest //= p
                e += 1
            exps.append((ci, e))
            if e % 2:
                mask |= 1 << ci
            if rest == 1:
                break
    if rest > 1:
        try:
            ci = base.index(rest) + 1
        except ValueError:
            pass
        else:
            exps.append((ci, 1))
            mask |= 1 << ci
    return mask, exps


def _qs_once(n, bound, interval, slack):
    k = _multiplier(n)
    kn = k * n
    s = isqrt(kn)
    if s * s == kn:
        g = gcd(s, n)
        return g if 1 < g < n else None
    base = []
    roots = []
    for p in PRIMES:
        if p > bound:
            break
        r = _sqrt_mod(kn, p)
        if r is not None:
            base.append(p)
            roots.append(r)
    cols = len(base) + 1  # column 0 is the sign
    width = 2 * interval + 1
    sieve = bytearray(width)
    scale = 6.0
    for p, r in zip(base, roots):
        v = int(log(p) * scale + 0.5)
        if v == 0:
            v = 1
        tab = _add_table(v)
        starts = {(r - s) % p, (-r - s) % p}
        for a in starts:
            first = a + interval
            start = first % p
            sieve[start:width:p] = sieve[start:width:p].translate(tab)
    lp_bound = 2000000
    import re
    from math import exp
    need = cols + 14
    relations = []          # (x, mask, [(col, exp), ...], large prime)
    partials = {}           # large prime -> (x, qv)
    checked = set()
    sieve_bytes = bytes(sieve)
    primorial = 1
    for p in base:
        primorial *= p
    for slack in (slack, slack + 1.5, slack + 3.0):
        edge = log(2.0 * s * interval) - log(lp_bound) - slack
        thresh = int(edge * scale)
        if thresh < 1:
            thresh = 1
        if thresh > 254:
            continue
        pattern = re.compile(b"[\\x%02x-\\xff]" % thresh)
        limit = [lp_bound * exp(slack + v / scale) for v in range(256)]
        for match in pattern.finditer(sieve_bytes):
            i = match.start()
            if i in checked:
                continue
            x = i - interval
            t = s + x
            qv = t * t - kn
            if qv == 0 or -1 < qv < 2:
                continue
            if abs(qv) > limit[sieve[i]]:
                continue
            checked.add(i)
            rest = abs(qv)
            g = gcd(rest, primorial)
            while g > 1:
                rest //= g
                if rest == 1:
                    break
                g = gcd(rest, primorial)
            if rest == 1:
                mask, exps = _extract(qv, base)
                relations.append((x, mask, exps, 1))
            elif rest <= lp_bound and (rest <= bound * bound
                                       or is_prime(rest)):
                prev = partials.get(rest)
                if prev is None:
                    partials[rest] = (x, qv)
                else:
                    px, pqv = prev
                    pmask, pexps = _extract(pqv, base)
                    mask, exps = _extract(qv, base)
                    merged = dict(pexps)
                    for ci, e in exps:
                        merged[ci] = merged.get(ci, 0) + e
                    relations.append(
                        ((px, x), pmask ^ mask, sorted(merged.items()), rest))
            if len(relations) >= need:
                break
        if len(relations) >= need:
            break
    if len(relations) <= cols:
        return None
    pivots = {}
    for idx, (x, mask, exps, lp) in enumerate(relations):
        combo = 1 << idx
        m = mask
        while m:
            bit = m.bit_length() - 1
            if bit in pivots:
                pm, pc = pivots[bit]
                m ^= pm
                combo ^= pc
            else:
                pivots[bit] = (m, combo)
                break
        else:
            factor = _dependency_factor(n, kn, s, base, relations, combo)
            if factor is not None:
                return factor
    return None


def _dependency_factor(n, kn, s, base, relations, combo):
    lhs = 1
    rhs = 1
    totals = {}
    idx = 0
    while combo:
        if combo & 1:
            x, mask, exps, lp = relations[idx]
            rhs = rhs * lp % kn
            if isinstance(x, tuple):
                lhs = lhs * (s + x[0]) % kn * (s + x[1]) % kn
            else:
                lhs = lhs * (s + x) % kn
            for ci, e in exps:
                totals[ci] = totals.get(ci, 0) + e
        combo >>= 1
        idx += 1
    for ci, e in totals.items():
        if ci == 0:
            continue
        if e % 2:
            return None
        rhs = rhs * pow(base[ci - 1], e // 2, kn) % kn
    for cand in (lhs - rhs, lhs + rhs):
        g = gcd(cand, n)
        if 1 < g < n:
            return g
    return None


def qs_factor(n):
    bits = n.bit_length()
    if bits <= 54:
        bound, interval = 450, 30000
    elif bits <= 57:
        bound, interval = 600, 45000
    else:
        bound, interval = 750, 65000
    g = _qs_once(n, bound, interval, slack=-6.0)
    if g is not None:
        return g
    return _qs_once(n, 1200, 150000, slack=-4.5)



def solve_residues(residues):
    answers = {r: [] for r in residues}
    stack = [(r, answers[r]) for r in residues]
    pool = []  # (m, target list) waiting for packed Brent
    while stack or pool:
        while stack:
            m, target = stack.pop()
            if m == 1:
                continue
            root = isqrt(m)
            if root * root == m:
                stack.append((root, target))
                stack.append((root, target))
                continue
            if is_prime(m):
                target.append(m)
                continue
            if m.bit_length() > 54:
                g = fermat(m, 32)
                if g is None:
                    g = brent_single(m, cap=2000)
                if g is None:
                    g = qs_factor(m)
                if g is not None and 1 < g < m:
                    stack.append((g, target))
                    stack.append((m // g, target))
                    continue
            pool.append((m, target))
        if pool:
            pool.sort(key=lambda item: -item[0])
            unique = []
            seen = set()
            for m, target in pool:
                if m not in seen:
                    seen.add(m)
                    unique.append(m)
            splits = {}
            for group in balanced_groups(unique):
                splits.update(packed_brent(group))
            for m, target in pool:
                g = splits[m]
                stack.append((g, target))
                stack.append((m // g, target))
            pool = []
    for r in answers:
        answers[r].sort()
    return answers


def factor_all(xs):
    per_x = []
    residues = []
    seen = set()
    cache = {}
    for x in xs:
        if x in cache:
            per_x.append(cache[x])
            continue
        facs = []
        r = strip(x, facs)
        entry = [facs, r]
        cache[x] = entry
        per_x.append(entry)
        if r > 1 and r not in seen:
            seen.add(r)
            residues.append(r)
    solved = solve_residues(residues) if residues else {}
    lines = []
    for facs, r in per_x:
        full = facs + solved[r] if r > 1 else facs
        full = sorted(full)
        lines.append(" ".join(map(str, full)))
    return lines


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    names = []
    try:
        names = [name for name in os.listdir(in_dir) if name.endswith(".in")]
    except OSError:
        names = []
    if names:
        name = sorted(names)[0]
        with open(os.path.join(in_dir, name), "rb") as fh:
            data = fh.read()
        nums = list(map(int, data.split()))
        xs = nums[1:1 + nums[0]] if nums else []
        lines = factor_all(xs)
        os.makedirs(out_dir, exist_ok=True)
        out_name = name[:-3] + ".out"
        with open(os.path.join(out_dir, out_name), "w") as fh:
            fh.write("\n".join(lines) + ("\n" if lines else ""))
    else:
        import sys
        nums = list(map(int, sys.stdin.read().split()))
        xs = nums[1:1 + nums[0]] if nums else []
        sys.stdout.write("\n".join(factor_all(xs)) + "\n")


if __name__ == "__main__":
    main()
