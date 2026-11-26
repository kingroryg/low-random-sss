#!/usr/bin/env python3
"""
Reproducible Verification & Audit Script for:
  "Low-Randomness Constructions for Physical-Probing-Resilient Shamir Secret Sharing"

Independently verifies every concrete parameter table entry, algebraic threshold,
finite-field example, exhaustive code distance, and small-field experiment reported
in the paper. Uses only the Python standard library.

Run: python3 verify_paper.py
"""

import itertools
import math
import random


# =============================================================================
# 1. Concrete Parameter Bounds (Table 2 & Figure 1)
# =============================================================================
def venkitesh_max_n(p: int, d: int, delta_bits: int) -> int:
    """Venkitesh (ITC 2026, Thm. 1.1 & 4.5): |Bad| <= n + n*(d*p)^n out of p^d - 1."""
    for n in range(1, 500):
        fail = (n + n * (d * p) ** n) / (p ** d - 1)
        if fail > 2.0 ** (-delta_bits):
            return max(0, n - 1)
    return 500


def venkitesh_recounted_max_n(p: int, d: int, delta_bits: int) -> int:
    """Venkitesh orbit recounted with projective S1^n classes: |Bad| <= n + n*(|S1|^n - 1)/(p-1)."""
    S1 = (p - 1) * d + 1
    q = p ** d
    D = 1 << delta_bits
    return max([0] + [n for n in range(1, 500) if D * (n * (p - 1) + n * (S1 ** n - 1)) <= (p - 1) * (q - 1)])


def shift_max_n(p: int, d: int, delta_bits: int) -> int:
    """Theorem 3.1 (Single-Seed Additive Shift): fail <= (|S1|^n - 1) / ((p-1)*(p^d - n))."""
    S1 = (p - 1) * d + 1
    for n in range(1, 500):
        fail = (S1 ** n - 1) / ((p - 1) * (p ** d - n))
        if fail > 2.0 ** (-delta_bits):
            return max(0, n - 1)
    return 500


def two_seed_max_n(p: int, d: int, delta_bits: int) -> int:
    """Theorem 4.1 (Two-Seed Rational Pole, k >= 3):
       fail <= rho_p(n)*(|S1|^n - 1)/((p-1)*(p^d - n)^2) + 2^(n-1)/(p^d - n).
    """
    S1 = (p - 1) * d + 1
    for n in range(3, 500):
        rho = (n - 2) if p == 2 else (2 * n - 4)
        fail1 = rho * (S1 ** n - 1) / ((p - 1) * (p ** d - n) ** 2)
        fail2 = (2 ** (n - 1)) / (p ** d - n)
        if fail1 + fail2 > 2.0 ** (-delta_bits):
            return max(0, n - 1) if n > 3 else 0
    return 500


def audit_parameter_tables():
    print("=" * 78)
    print("1. CONCRETE PARAMETER TABLES (Simultaneous 1-Coordinate Physical Leakage)")
    print("=" * 78)
    fields = [(2, 64), (2, 128), (2, 256), (3, 64), (3, 128)]
    for delta_bits in (64, 40, 10):
        print(f"\n--- Target setup failure probability delta <= 2^(-{delta_bits}) ---")
        print(f"{'Field':<10} {'Venk(Pub)':>10} {'Venk(Rec)':>10} {'Shift(1s)':>10} {'2-Seed':>8} {'Gain':>7} {'Bits':>6} {'vs Full':>9}")
        D = 1 << delta_bits
        for p, d in fields:
            nv = venkitesh_max_n(p, d, delta_bits)
            nvr = venkitesh_recounted_max_n(p, d, delta_bits)
            n1 = shift_max_n(p, d, delta_bits)
            n2 = two_seed_max_n(p, d, delta_bits)
            # Verify unconditional sampling on F_q / F_q^2 yields identical n1 and n2
            S1 = (p - 1) * d + 1
            q = p ** d
            n1_uncond = max([0] + [n for n in range(1, 100) if D * (n * (p - 1) + (S1 ** n - 1)) <= (p - 1) * q])
            n2_uncond = max([0] + [n for n in range(3, 100) if D * (((n - 2) if p == 2 else (2 * n - 4)) * (S1 ** n - 1) + (p - 1) * q * ((1 << (n - 1)) + 2 * n)) <= (p - 1) * q ** 2])
            assert n1 == n1_uncond and n2 == n2_uncond, f"Sampling convention mismatch at GF({p}^{d}), delta=2^-{delta_bits}"
            bits_2s = int(round(2 * d * math.log2(p)))
            gain = f"{n2/n1:.2f}x" if n1 > 0 and n2 > 0 else "---"
            sav = f"{n2/2.0:.1f}x" if n2 > 0 else "---"
            print(f"GF({p}^{d:<3}) {nv:>10} {nvr:>10} {n1:>10} {n2:>8} {gain:>7} {bits_2s:>6} {sav:>9}")

    # Verify Corollary 4.5 fixed multi-block example: GF(2^128), n=26, delta <= 2^-64
    q128, n26, D64 = 1 << 128, 26, 1 << 64
    M_fixed_64 = max(M for M in range(1, 260) if D64 * ((n26 - 2) * ((1 << M) - 1) + (q128 - n26) * (1 << (n26 - 1))) <= (q128 - n26) ** 2)
    assert M_fixed_64 == 187
    print(f"\n  Fixed multi-block check (GF(2^128), n=26, delta<=2^-64): max M = {M_fixed_64} leaked bits.")


# =============================================================================
# 2. GF(2^d) Arithmetic Helpers
# =============================================================================
IRRED_2 = {
    4: 0b10011,       # z^4 + z + 1
    5: 0b100101,      # z^5 + z^2 + 1
    6: 0b1000011,     # z^6 + z + 1
    8: 0b100011011,   # z^8 + z^4 + z^3 + z + 1 (AES)
}
PRIMITIVE_8 = 0b100011101  # z^8 + z^4 + z^3 + z^2 + 1 (z = 2 is primitive)


def gf2_mul(a: int, b: int, mod: int, d: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << d):
            a ^= mod
        b >>= 1
    return res


def gf2_pow(a: int, e: int, mod: int, d: int) -> int:
    res = 1
    while e:
        if e & 1:
            res = gf2_mul(res, a, mod, d)
        a = gf2_mul(a, a, mod, d)
        e >>= 1
    return res


def gf2_inv(a: int, mod: int, d: int) -> int:
    assert a != 0
    return gf2_pow(a, (1 << d) - 2, mod, d)


def gf2_trace(a: int, mod: int, d: int) -> int:
    t = 0
    cur = a
    for _ in range(d):
        t ^= cur
        cur = gf2_mul(cur, cur, mod, d)
    assert t in (0, 1)
    return t


def gf2_dual_power_basis(mod: int, d: int):
    """Return trace-dual basis of {1, z, ..., z^(d-1)} in GF(2^d)."""
    rows = []
    for i in range(d):
        row = 0
        for j in range(d):
            if gf2_trace(gf2_mul(1 << i, 1 << j, mod, d), mod, d):
                row |= (1 << j)
        rows.append(row)
    aug = [(rows[i], 1 << i) for i in range(d)]
    for col in range(d):
        piv = next(r for r in range(col, d) if (aug[r][0] >> col) & 1)
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(d):
            if r != col and ((aug[r][0] >> col) & 1):
                aug[r] = (aug[r][0] ^ aug[col][0], aug[r][1] ^ aug[col][1])
    inv_rows = [aug[i][1] for i in range(d)]
    dual = []
    for i in range(d):
        elem = 0
        for j in range(d):
            if (inv_rows[j] >> i) & 1:
                elem |= (1 << j)
        dual.append(elem)
    for i in range(d):
        for j in range(d):
            assert gf2_trace(gf2_mul(1 << i, dual[j], mod, d), mod, d) == (1 if i == j else 0)
    return dual


# =============================================================================
# 3. Exhaustive Verification of Tower Multiplication Code over GF(2^20)
# =============================================================================
def audit_tower_mds():
    print("\n" + "=" * 78)
    print("2. EXHAUSTIVE TOWER MULTIPLICATION CODE AUDIT: K=GF(16), L=K[T]/(T^5 - 2)")
    print("   Field representation: GF(16) = F_2[z]/(z^4 + z + 1), z <-> 2")
    print("=" * 78)
    mod4 = IRRED_2[4]
    MUL = [[gf2_mul(a, b, mod4, 4) for b in range(16)] for a in range(16)]
    zeta = 2

    # Verify T^5 - 2 is irreducible over GF(16):
    # By Capelli's criterion (m=5 prime), T^5 - zeta is irreducible iff zeta is not a 5th power in GF(16).
    fifth_powers = {gf2_pow(a, 5, mod4, 4) for a in range(1, 16)}
    assert zeta not in fifth_powers, "T^5 - zeta is reducible!"
    print(f"  Irreducibility check: 5th powers in GF(16)* = {sorted(fifth_powers)}; zeta={zeta} not a 5th power -> T^5 - 2 irreducible.")

    def exact_distances(x):
        """Exhaustive enumeration over ALL (16^5 - 1)/15 = 69,905 projective u in GF(16)^5 \\ {0}."""
        M = [[0] * 5 for _ in range(5)]
        for j in range(5):
            for k in range(5):
                idx = j + k
                val = x[k]
                if idx >= 5:
                    idx -= 5
                    val = MUL[val][zeta]
                M[idx][j] ^= val
        d_min = 11
        d_cup = 6
        checked = 0
        min_example = None
        for p in range(5):
            for rest in itertools.product(range(16), repeat=4 - p):
                checked += 1
                u = [0] * p + [1] + list(rest)
                wu = 1 + sum(1 for v in rest if v)
                wv = 0
                wcup = wu
                v_vec = [0] * 5
                for i in range(5):
                    row = M[i]
                    acc = 0
                    for j in range(p, 5):
                        uj = u[j]
                        if uj:
                            acc ^= MUL[row[j]][uj]
                    v_vec[i] = acc
                    if acc:
                        wv += 1
                        if u[i] == 0:
                            wcup += 1
                if wu + wv < d_min:
                    d_min = wu + wv
                    min_example = (u, v_vec, wu, wv)
                if wcup < d_cup:
                    d_cup = wcup
        assert checked == (16 ** 5 - 1) // 15 == 69905
        return d_min, d_cup, checked, min_example

    x_mds = [1, 14, 4, 8, 4]
    dm, dc, checked, ex = exact_distances(x_mds)
    print(f"  Verified MDS element x(theta) = 1 + 14*theta + 4*theta^2 + 8*theta^3 + 4*theta^4:")
    print(f"    Checked all {checked:,} projective nonzero u in GF(16)^5:")
    print(f"    Exact d_min(C(x)) = {dm} (Singleton bound m+1 = 6 -> MDS!)")
    print(f"    Exact d_cup(C(x)) = {dc} (guarantees Theorem 6.1 for n < {dc}, i.e., n = 2)")
    print(f"    Minimum-weight witness: u={ex[0]} (wt={ex[2]}), x*u={ex[1]} (wt={ex[3]}), sum={ex[2]+ex[3]}")
    assert dm == 6 and dc == 3

    # Also verify sparse x1 = theta with anchors (0, 1, z=2) at k=2 vs k=3
    def mulL(u, v):
        out = [0] * 5
        for i in range(5):
            if u[i] == 0:
                continue
            for j in range(5):
                if v[j] == 0:
                    continue
                p0 = MUL[u[i]][v[j]]
                idx = i + j
                if idx >= 5:
                    idx -= 5
                    p0 = MUL[p0][zeta]
                out[idx] ^= p0
        return tuple(out)
    def addL(u, v): return tuple(a ^ b for a, b in zip(u, v))
    alphas_sp = [(0, 1, 0, 0, 0), (1, 1, 0, 0, 0), (2, 1, 0, 0, 0)]
    insec_counts = {}
    for k_sp in (2, 3):
        insec = 0
        for b in itertools.product(range(5), repeat=3):
            found = False
            for m in itertools.product(range(16), repeat=3):
                if m == (0, 0, 0):
                    continue
                cs = [tuple(m[i] if r == b[i] else 0 for r in range(5)) for i in range(3)]
                c0 = addL(addL(cs[0], cs[1]), cs[2])
                if c0 == (0, 0, 0, 0, 0):
                    continue
                c1 = addL(addL(mulL(cs[0], alphas_sp[0]), mulL(cs[1], alphas_sp[1])), mulL(cs[2], alphas_sp[2]))
                if c1 != (0, 0, 0, 0, 0):
                    continue
                if k_sp == 3:
                    a2 = [mulL(a, a) for a in alphas_sp]
                    c2 = addL(addL(mulL(cs[0], a2[0]), mulL(cs[1], a2[1])), mulL(cs[2], a2[2]))
                    if c2 != (0, 0, 0, 0, 0):
                        continue
                found = True
                break
            if found:
                insec += 1
        insec_counts[k_sp] = insec
    assert insec_counts == {2: 5, 3: 0}
    print(f"  Sparse x1=theta check (anchors=(0,1,z), 125 block patterns): insecure={insec_counts[2]}/125 at k=2, {insec_counts[3]}/125 at k=3.")


# =============================================================================
# 4. Zero-Randomness BCH & Affine Hyperplane Verification (Section 5)
# =============================================================================
def cyclotomic_bch_degree(k: int, q_sub: int, ext_deg: int) -> int:
    mod_n = q_sub ** ext_deg - 1
    seen = set()
    for j in range(1, k):
        cur = j % mod_n
        while cur not in seen:
            seen.add(cur)
            cur = (cur * q_sub) % mod_n
    return len(seen)


def audit_bch_and_hyperplane():
    print("\n" + "=" * 78)
    print("3. ZERO-RANDOMNESS BCH EXACT THRESHOLD & AFFINE HYPERPLANE CONSTRUCTION")
    print("=" * 78)
    # 3a. Concrete BCH values over GF(2^128)
    n_1bit = cyclotomic_bch_degree(10, 2, 128)
    n_byte = cyclotomic_bch_degree(10, 256, 16)
    print(f"  GF(2^128), k=10: fixed 1-bit deg(g) = {n_1bit}; fixed 8-bit (K=GF(2^8)) deg_K(g) = {n_byte}")
    assert n_1bit == 640 and n_byte == 144

    # 3b. Exact phase transition over GF(2^8) = F_2[z]/(z^8 + z^4 + z^3 + z^2 + 1), primitive omega = z = 2
    d, mod, omega = 8, PRIMITIVE_8, 2
    assert gf2_pow(omega, 255, mod, d) == 1
    for div in (3, 5, 17):
        assert gf2_pow(omega, 255 // div, mod, d) != 1

    def bch_fixed_1bit_secure(alphas, k):
        # Exact dichotomy check: no lambda in F_2^n with sum lambda_i != 0 and sum lambda_i alpha_i^j = 0 (1<=j<=k-1)
        # Equivalent to: vector (1, 0, ..., 0) is NOT in the span of rows? Better: check if e_0 in Im(A) subseteq Im(B)
        # Dual formulation: row space of M = [(1, alpha_i, ..., alpha_i^{k-1})] vs without row 0.
        # Exact check: there exists lambda in F_2^n with M_hom * lambda = 0 and sum(lambda) = 1
        # <=> (1, 0, ..., 0) is NOT in the row space of M_hom? Wait: sum(lambda) = 1 & M_hom*lambda = 0 has NO solution
        # iff the all-ones vector 1_n lies in the row space of M_hom!
        # Let's check directly via Gaussian elimination on the (k-1)*d rows over F_2 (each row is an n-bit mask)!
        n = len(alphas)
        rows = []
        for j in range(1, k):
            for bit in range(d):
                row_mask = 0
                for i, a in enumerate(alphas):
                    if (gf2_pow(a, j, mod, d) >> bit) & 1:
                        row_mask |= (1 << i)
                if row_mask:
                    rows.append(row_mask)
        basis = []
        for r in rows:
            for b in basis:
                r = min(r, r ^ b)
            if r:
                basis.append(r)
        ones = (1 << n) - 1
        rem = ones
        for b in basis:
            rem = min(rem, rem ^ b)
        return rem == 0  # 1_n in rowspace(M_hom) <=> no lambda with M_hom*lambda=0 and 1.lambda=1

    print("  Exact BCH phase transition over GF(2^8) (mod z^8+z^4+z^3+z^2+1, omega=z):")
    for k in range(2, 9):
        dg = cyclotomic_bch_degree(k, 2, d)
        ok_at = bch_fixed_1bit_secure([gf2_pow(omega, i, mod, d) for i in range(dg)], k)
        ok_plus1 = bch_fixed_1bit_secure([gf2_pow(omega, i, mod, d) for i in range(dg + 1)], k)
        assert ok_at and not ok_plus1
        print(f"    k={k}: deg(g)={dg:2d} -> n={dg:2d}: SECURE, n={dg+1:2d}: INSECURE")

    # 3c. Verify affine hyperplane construction L(alpha_i) = 1 achieving n = 2^(d-1) for fixed 1-bit probe!
    d6, mod6 = 6, IRRED_2[6]
    # L(alpha) = bit 0 of alpha (a nonzero F_2-linear functional on GF(2^6))
    hyperplane_pts = [a for a in range(1, 1 << d6) if (a & 1) == 1]
    assert len(hyperplane_pts) == 2 ** (d6 - 1) == 32
    # Check directly for k = 2: row 0 of M_hom is bit 0 of alpha_i, which is literally all-1s!
    rows_hp = []
    for bit in range(d6):
        rm = 0
        for i, a in enumerate(hyperplane_pts):
            if (a >> bit) & 1:
                rm |= (1 << i)
        if rm:
            rows_hp.append(rm)
    assert ((1 << len(hyperplane_pts)) - 1) in rows_hp
    print(f"  Affine hyperplane check over GF(2^{d6}), k=2, fixed 1-bit: n = 2^{d6-1} = {len(hyperplane_pts)} > 2d = {2*d6}: PERFECTLY SECURE!")


# =============================================================================
# 5. Small-Field Tightness & Empirical Audit (Section 6.2 & Figure 4)
# =============================================================================
def is_perfect_1bit_lrss(alphas, S1, k, mod, d) -> bool:
    if 0 in alphas or len(set(alphas)) < len(alphas):
        return False
    n = len(alphas)
    half = n // 2

    def build_table(idxs):
        tbl = {}
        choices = []
        for i in idxs:
            a = alphas[i]
            pows = [gf2_pow(a, j, mod, d) for j in range(1, k)]
            opts = []
            for c in S1:
                if c == 0:
                    opts.append((0,) * k)
                else:
                    opts.append((c,) + tuple(gf2_mul(c, pj, mod, d) for pj in pows))
            choices.append(opts)
        for combo in itertools.product(*choices):
            s0 = 0
            key = [0] * (k - 1)
            for item in combo:
                s0 ^= item[0]
                for j in range(k - 1):
                    key[j] ^= item[j + 1]
            kt = tuple(key)
            if kt not in tbl:
                tbl[kt] = {s0}
            elif len(tbl[kt]) < 2:
                tbl[kt].add(s0)
        return tbl

    tA = build_table(list(range(half)))
    tB = build_table(list(range(half, n)))
    for kt, s0A in tA.items():
        if kt in tB:
            s0B = tB[kt]
            for a0 in s0A:
                for b0 in s0B:
                    if (a0 ^ b0) != 0:
                        return False
    return True


def audit_small_field_experiments():
    print("\n" + "=" * 78)
    print("4. SMALL-FIELD TIGHTNESS & EMPIRICAL AUDIT (Exact Seeds, Moduli, gamma_i)")
    print("=" * 78)

    # 4a. Root-count histograms (GF(2^5) n=4, GF(3^3) n=5) - exact seed=42
    d5, mod5 = 5, IRRED_2[5]
    inv2 = [0] + [gf2_inv(a, mod5, d5) for a in range(1, 32)]
    gammas5 = [1, 2, 3, 4]
    rng = random.Random(42)
    counts_25 = []
    valid_counts_25 = []
    while len(counts_25) < 1000:
        c = [rng.randrange(32) for _ in range(4)]
        C0 = c[0] ^ c[1] ^ c[2] ^ c[3]
        if C0 == 0 or all(ci in (0, C0) for ci in c):
            continue
        C0i = inv2[C0]
        roots = 0
        valid_pairs = 0
        for x2 in range(32):
            if x2 in gammas5:
                continue
            invs = [inv2[x2 ^ gi] for gi in gammas5]
            s1 = s2 = 0
            for ci, iv in zip(c, invs):
                if ci == 0:
                    continue
                s1 ^= gf2_mul(ci, iv, mod5, d5)
                s2 ^= gf2_mul(ci, gf2_mul(iv, iv, mod5, d5), mod5, d5)
            x1 = gf2_mul(s1, C0i, mod5, d5)
            if (gf2_mul(C0, gf2_mul(x1, x1, mod5, d5), mod5, d5) ^ s2) == 0:
                roots += 1
                if x1 not in invs:
                    valid_pairs += 1
        counts_25.append(roots)
        valid_counts_25.append(valid_pairs)
    max_25 = max(counts_25)
    frac_25_tight = 100.0 * counts_25.count(2) / len(counts_25)
    frac_25_valid = 100.0 * valid_counts_25.count(2) / len(valid_counts_25)
    assert max_25 == 2 and valid_counts_25.count(2) == 212
    print(f"  [GF(2^5), mod z^5+z^2+1, n=4, gamma={gammas5}, 1000 non-const tuples, seed=42]:")
    print(f"    algebraic roots: max={max_25} (bound rho_2(4)=2), 2-root={frac_25_tight:.1f}%, hist={ {r: counts_25.count(r) for r in range(3)} }")
    print(f"    valid setup pairs: 2-pair={frac_25_valid:.1f}%, hist={ {r: valid_counts_25.count(r) for r in range(3)} }")

    # Constant support check c = (1, 1, 1, 0)
    c_const = [1, 1, 1, 0]
    roots_const = 0
    valid_const = 0
    for x2 in range(32):
        if x2 in gammas5:
            continue
        invs = [inv2[x2 ^ gi] for gi in gammas5]
        s1 = s2 = 0
        for ci, iv in zip(c_const, invs):
            if ci:
                s1 ^= iv
                s2 ^= gf2_mul(iv, iv, mod5, d5)
        if (gf2_mul(s1, s1, mod5, d5) ^ s2) == 0:
            roots_const += 1
            if s1 not in invs:
                valid_const += 1
    assert roots_const == 28 and valid_const == 27
    print(f"    constant-support c={c_const}: {roots_const}/28 algebraic solutions, {valid_const}/28 valid setup pairs")

    # GF(3^3) = F_3[z]/(z^3 + 2z + 1), n=5
    def f3_add(a, b): return tuple((x + y) % 3 for x, y in zip(a, b))
    def f3_sub(a, b): return tuple((x - y) % 3 for x, y in zip(a, b))
    def f3_mul(a, b):
        t = [0] * 5
        for i in range(3):
            for j in range(3):
                t[i + j] = (t[i + j] + a[i] * b[j]) % 3
        for deg in (4, 3):
            cv = t[deg]
            if cv:
                s = deg - 3
                t[s + 1] = (t[s + 1] + cv) % 3
                t[s] = (t[s] + 2 * cv) % 3
        return tuple(t[:3])
    def f3_pow(a, e):
        r = (1, 0, 0)
        while e:
            if e & 1:
                r = f3_mul(r, a)
            a = f3_mul(a, a)
            e >>= 1
        return r

    elems3 = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
    z3 = (0, 0, 0)
    inv3 = {e: f3_pow(e, 25) for e in elems3 if e != z3}
    gammas3 = elems3[1:6]  # [(0,0,1), (0,0,2), (0,1,0), (0,1,1), (0,1,2)]
    counts_33 = []
    while len(counts_33) < 1000:
        c = [rng.choice(elems3) for _ in range(5)]
        C0 = z3
        for ci in c:
            C0 = f3_add(C0, ci)
        if C0 == z3 or all(ci in (z3, C0) for ci in c):
            continue
        C0i = inv3[C0]
        roots = 0
        for x2 in elems3:
            if x2 in gammas3:
                continue
            s1 = s2 = z3
            for ci, gi in zip(c, gammas3):
                if ci == z3:
                    continue
                iv = inv3[f3_sub(x2, gi)]
                s1 = f3_add(s1, f3_mul(ci, iv))
                s2 = f3_add(s2, f3_mul(ci, f3_mul(iv, iv)))
            if f3_sub(s2, f3_mul(C0i, f3_mul(s1, s1))) == z3:
                roots += 1
        counts_33.append(roots)
    max_33 = max(counts_33)
    assert max_33 <= 6
    print(f"  [GF(3^3), mod z^3+2z+1, n=5, gamma={gammas3}, 1000 non-const tuples, seed=42]:")
    print(f"    max roots = {max_33} (bound rho_3(5)=6), histogram={ {r: counts_33.count(r) for r in range(max_33 + 1)} }")

    # 4b. GF(2^8) exact exhaustive additive-shift rates vs sampled random & 2-seed
    d8, mod8 = 8, IRRED_2[8]  # AES polynomial
    S1_8 = [0] + gf2_dual_power_basis(mod8, d8)
    gammas8 = [1, 2, 3, 4, 5]
    print(f"  [GF(2^8), AES mod z^8+z^4+z^3+z+1, power basis, gamma={gammas8}]:")
    rng8 = random.Random(42)
    for k, n in [(2, 2), (2, 3), (3, 3), (3, 4), (3, 5)]:
        # Exhaustive additive shift over all 256 - n valid x0
        ok_s = tot_s = 0
        for x0 in range(256):
            alphas = [g ^ x0 for g in gammas8[:n]]
            if 0 in alphas:
                continue
            tot_s += 1
            if is_perfect_1bit_lrss(alphas, S1_8, k, mod8, d8):
                ok_s += 1
        # Sampled full-random (1,000 trials, seed=42)
        ok_r = 0
        trials_mc = 1000
        for _ in range(trials_mc):
            alphas = rng8.sample(range(1, 256), n)
            if is_perfect_1bit_lrss(alphas, S1_8, k, mod8, d8):
                ok_r += 1
        # Sampled two-seed pole (1,000 valid pairs, k=3, n>=4)
        two_str = ""
        if k == 3 and n >= 4:
            ok_2s = 0
            valid_x2_pool = [x for x in range(256) if x not in gammas8[:n]]
            for _ in range(trials_mc):
                x2 = rng8.choice(valid_x2_pool)
                invs = [gf2_inv(x2 ^ g, mod8, d8) for g in gammas8[:n]]
                while True:
                    x1 = rng8.randrange(256)
                    if x1 not in invs:
                        break
                alphas = [x1 ^ iv for iv in invs]
                if is_perfect_1bit_lrss(alphas, S1_8, k, mod8, d8):
                    ok_2s += 1
            two_str = f", 2-seed(1000mc)={ok_2s}/{trials_mc} ({100*ok_2s/trials_mc:.1f}%)"
        print(f"    (k={k}, n={n}): shift(exact)={ok_s}/{tot_s} ({100*ok_s/tot_s:.1f}%), rand(1000mc)={ok_r}/{trials_mc} ({100*ok_r/trials_mc:.1f}%){two_str}")

    # 4c. Collusion Dichotomy (GF(2^5), k=3, n=3, gamma=[1,2,3], all t in {0,1})
    dual5 = gf2_dual_power_basis(mod5, d5)
    gammas_c = [1, 2, 3]
    good_coll = 0
    tot_coll = 0
    for x0 in range(32):
        alphas = [g ^ x0 for g in gammas_c]
        if 0 in alphas:
            continue
        tot_coll += 1
        ok = True
        for t in (0, 1):
            for T in itertools.combinations(range(3), t):
                Tset = set(T)
                rem = [i for i in range(3) if i not in Tset]
                w = {}
                for i in rem:
                    prod = 1
                    for u in Tset:
                        prod = gf2_mul(prod, alphas[i] ^ alphas[u], mod5, d5)
                    w[i] = prod
                for r_tup in itertools.product(range(d5), repeat=len(rem)):
                    for bits in range(1, 1 << len(rem)):
                        c0 = 0
                        sums = [0] * (3 - 1 - t)
                        for idx, i in enumerate(rem):
                            if (bits >> idx) & 1:
                                cw = gf2_mul(dual5[r_tup[idx]], w[i], mod5, d5)
                                c0 ^= cw
                                ap = alphas[i]
                                for j in range(3 - 1 - t):
                                    sums[j] ^= gf2_mul(cw, ap, mod5, d5)
                                    ap = gf2_mul(ap, alphas[i], mod5, d5)
                        if c0 != 0 and all(s == 0 for s in sums):
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            good_coll += 1
    assert tot_coll == 29 and good_coll == 11
    print(f"  [Collusion audit GF(2^5), k=3, n=3, gamma={gammas_c}, all t in {{0,1}}]: {good_coll}/{tot_coll} valid shifts simultaneously secure.")

    # 4d. Verify Venkitesh Mobius orbit equivalence (Remark 4.3) over GF(2^8) (primitive a = 2 mod PRIMITIVE_8)
    a = 2
    am1 = a ^ 1  # a - 1 in char 2
    verified_orbits = 0
    for x in range(1, 256):
        t = 1 ^ gf2_mul(am1, gf2_inv(x, PRIMITIVE_8, 8), PRIMITIVE_8, 8)
        if t == 0:
            continue
        gammas_v = [gf2_pow(a, j, PRIMITIVE_8, 8) for j in range(10)]
        if t in gammas_v:
            continue
        scale = gf2_inv(gf2_mul(am1, t, PRIMITIVE_8, 8), PRIMITIVE_8, 8)
        cur = x
        for j in range(10):
            lhs = gf2_mul(scale, cur, PRIMITIVE_8, 8)
            rhs = gf2_inv(t, PRIMITIVE_8, 8) ^ gf2_inv(t ^ gammas_v[j], PRIMITIVE_8, 8)
            assert lhs == rhs, f"Orbit slice mismatch at x={x}, j={j}"
            if j < 9:
                # Next iterate Phi(cur) = a*cur / (cur + 1)
                cur = gf2_mul(gf2_mul(a, cur, PRIMITIVE_8, 8), gf2_inv(cur ^ 1, PRIMITIVE_8, 8), PRIMITIVE_8, 8)
        verified_orbits += 1
    assert verified_orbits == 245
    print(f"  [Orbit slice audit GF(2^8), Remark 4.3]: verified exact equivalence across all {verified_orbits} admissible orbit starts (j=0..9).")


if __name__ == "__main__":
    audit_parameter_tables()
    audit_tower_mds()
    audit_bch_and_hyperplane()
    audit_small_field_experiments()
    print("\nALL AUDITS PASSED WITH ZERO DISCREPANCIES.")
