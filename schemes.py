#!/usr/bin/env python3
"""
Reference Python 3 implementation of the low-randomness Shamir secret-sharing
constructions from:

  "Low-Randomness Constructions for Physical-Probing-Resilient
   Shamir Secret Sharing" (Sarthak Munshi)

Implements:
  - Algorithm 1: Single-Seed Additive-Shift Setup      (setup_additive_shift)
  - Algorithm 2: Two-Seed Rational-Pole Setup          (setup_two_seed_pole)
  - Algorithm 3: Zero-Randomness Setups
      (a) Affine Hyperplane                            (setup_affine_hyperplane)
      (b) BCH Primitive-Power Prefix                   (setup_bch_primitive_prefix)
      (c) Subfield-Tower MDS over F_{16}[T]/(T^5 - 2)  (setup_tower_mds_f2_20)
  - Algorithm 4: Unmodified Standard Shamir Share & Reconstruct
      (shamir_share, shamir_reconstruct)

NOTE: This is an educational / reference specification matching the exact
distributions and hypotheses analyzed in the paper. Production deployments
should implement finite-field arithmetic in constant time.
"""

from __future__ import annotations

import secrets
from typing import Callable, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# Binary extension field GF(2^d) = F_2[z] / (mod_poly)
# ---------------------------------------------------------------------------

class GF2Ext:
    """Binary extension field F_{2^d} with elements encoded as d-bit integers."""

    def __init__(self, d: int, mod_poly: int):
        assert d >= 2
        assert mod_poly >> d == 1, "mod_poly must be monic of degree d"
        self.d = d
        self.mod_poly = mod_poly
        self.mask = (1 << d) - 1
        self.q = 1 << d
        self._trace_vec = self._precompute_trace_bits()

    def _precompute_trace_bits(self) -> List[int]:
        """Precompute Tr(z^r) in {0, 1} for r = 0, ..., d - 1."""
        bits = []
        for r in range(self.d):
            cur = 1 << r
            acc = cur
            for _ in range(self.d - 1):
                cur = self.mul(cur, cur)
                acc ^= cur
            assert acc in (0, 1), "Field trace must land in F_2"
            bits.append(acc)
        return bits

    def add(self, a: int, b: int) -> int:
        return a ^ b

    def sub(self, a: int, b: int) -> int:
        return a ^ b

    def neg(self, a: int) -> int:
        return a

    def mul(self, a: int, b: int) -> int:
        res = 0
        x, y = a, b
        d, mod = self.d, self.mod_poly
        while y:
            if y & 1:
                res ^= x
            y >>= 1
            x <<= 1
            if x >> d:
                x ^= mod
        return res

    def pow(self, a: int, exp: int) -> int:
        res = 1
        base = a
        e = exp
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a: int) -> int:
        """Multiplicative inverse via binary polynomial extended Euclidean algorithm."""
        if a == 0:
            raise ZeroDivisionError("Cannot invert 0 in GF(2^d)")
        u, v = a, self.mod_poly
        g1, g2 = 1, 0
        while u != 1:
            j = u.bit_length() - v.bit_length()
            if j < 0:
                u, v = v, u
                g1, g2 = g2, g1
                j = -j
            u ^= v << j
            g1 ^= g2 << j
        return g1

    def trace(self, a: int) -> int:
        """Absolute trace Tr_{F_{2^d}/F_2}(a) in {0, 1}."""
        acc = 0
        x = a
        r = 0
        while x:
            if x & 1:
                acc ^= self._trace_vec[r]
            x >>= 1
            r += 1
        return acc

    def rand_elem(self, randbits: Callable[[int], int] = secrets.randbits) -> int:
        """Sample a uniformly random element of F_{2^d}."""
        return randbits(self.d)


# Standard irreducible polynomials:
#   F_{2^128}: z^128 + z^7 + z^2 + z + 1 (AES-GCM / NIST)
GF2_128 = GF2Ext(128, (1 << 128) | (1 << 7) | (1 << 2) | (1 << 1) | 1)
#   F_{2^256}: z^256 + z^10 + z^5 + z^2 + 1
GF2_256 = GF2Ext(256, (1 << 256) | (1 << 10) | (1 << 5) | (1 << 2) | 1)
#   F_{2^8}:   z^8 + z^4 + z^3 + z^2 + 1 (primitive root omega = z = 2)
GF2_8_PRIM = GF2Ext(8, (1 << 8) | (1 << 4) | (1 << 3) | (1 << 2) | 1)


# ---------------------------------------------------------------------------
# Algorithm 1: Single-Seed Additive-Shift Setup (Theorems 3.1 & 3.4)
# ---------------------------------------------------------------------------

def setup_additive_shift(
    field: GF2Ext,
    anchors: Sequence[int],
    randbits: Callable[[int], int] = secrets.randbits,
) -> List[int]:
    """
    Generate evaluation points alpha_i = gamma_i + x_0 from arbitrary distinct
    anchors gamma_1, ..., gamma_n using 1 uniform field-element seed x_0.
    """
    if len(set(anchors)) != len(anchors):
        raise ValueError("Anchors must be pairwise distinct")
    forbidden = {field.neg(g) for g in anchors}
    while True:
        x0 = field.rand_elem(randbits)
        if x0 not in forbidden:
            break
    return [field.add(g, x0) for g in anchors]


# ---------------------------------------------------------------------------
# Algorithm 2: Two-Seed Rational-Pole Setup (Construction 4.1 & Theorem 4.4)
# ---------------------------------------------------------------------------

def setup_two_seed_pole(
    field: GF2Ext,
    anchors: Sequence[int],
    randbits: Callable[[int], int] = secrets.randbits,
) -> List[int]:
    """
    Generate evaluation points alpha_i = x_1 + (x_2 - gamma_i)^{-1} from
    arbitrary distinct anchors gamma_1, ..., gamma_n using a uniformly sampled
    valid pair (x_1, x_2) (threshold k >= 3).
    """
    if len(set(anchors)) != len(anchors):
        raise ValueError("Anchors must be pairwise distinct")
    anchor_set = set(anchors)
    while True:
        x2 = field.rand_elem(randbits)
        if x2 not in anchor_set:
            break
    poles = [field.inv(field.sub(x2, g)) for g in anchors]
    forbidden_x1 = {field.neg(u) for u in poles}
    while True:
        x1 = field.rand_elem(randbits)
        if x1 not in forbidden_x1:
            break
    return [field.add(x1, u) for u in poles]


# ---------------------------------------------------------------------------
# Algorithm 3: Zero-Randomness Setups (Propositions 5.1, Thm 5.2, Thm 6.1)
# ---------------------------------------------------------------------------

def setup_affine_hyperplane(
    field: GF2Ext,
    n: int,
    b_star: int,
) -> List[int]:
    """
    Deterministic setup for a fixed 1-bit probe V_i = F_2 * b_star
    (Proposition 5.1): returns n distinct non-zero alpha_i on the affine
    hyperplane {x in F_{2^d} : Tr(b_star * x) = 1}. Supports up to 2^{d-1}
    parties deterministically for every threshold k >= 2.
    """
    if b_star == 0:
        raise ValueError("b_star must be non-zero")
    if n > (1 << (field.d - 1)):
        raise ValueError("n exceeds hyperplane size 2^{d-1}")

    # Find one basis vector e_pivot with Tr(b_star * e_pivot) = 1,
    # and d - 1 basis vectors spanning the kernel ker(x -> Tr(b_star * x)).
    pivot = None
    for r in range(field.d):
        e_r = 1 << r
        if field.trace(field.mul(b_star, e_r)) == 1:
            pivot = e_r
            break
    assert pivot is not None

    kernel_basis = []
    for r in range(field.d):
        e_r = 1 << r
        if e_r == pivot:
            continue
        if field.trace(field.mul(b_star, e_r)) == 1:
            kernel_basis.append(e_r ^ pivot)
        else:
            kernel_basis.append(e_r)

    alphas = []
    for idx in range(n):
        val = pivot
        t = idx
        pos = 0
        while t:
            if t & 1:
                val ^= kernel_basis[pos]
            t >>= 1
            pos += 1
        alphas.append(val)
    return alphas


def setup_bch_primitive_prefix(
    field: GF2Ext,
    omega: int,
    n: int,
) -> List[int]:
    """
    Deterministic prefix of consecutive powers of a primitive element omega:
    alpha_i = omega^{i-1} for i = 1, ..., n (Theorem 5.2).
    """
    alphas = []
    cur = 1
    for _ in range(n):
        alphas.append(cur)
        cur = field.mul(cur, omega)
    return alphas


def setup_tower_mds_f2_20(
    anchors_f16: Sequence[int],
) -> List[Tuple[int, int, int, int, int]]:
    """
    Deterministic subfield-tower setup over L = F_{16}[T]/(T^5 - 2) (size 2^20)
    with K = F_{16} = F_2[z]/(z^4 + z + 1) (Theorem 6.1, Section 6).

    Uses the exhaustively verified MDS multiplier
      x_1(theta) = 1 + 14*theta + 4*theta^2 + 8*theta^3 + 4*theta^4
    (minimum distance d_min = 6, union-support distance d_cup = 3),
    certifying n = 2 parties against all universal 4-bit K-symbol probes.
    Each returned evaluation point is a 5-tuple of F_{16} coefficients.
    """
    if len(set(anchors_f16)) != len(anchors_f16):
        raise ValueError("Anchors in F_{16} must be distinct")
    if any(not (0 <= g < 16) for g in anchors_f16):
        raise ValueError("Anchors must lie in K = F_{16} (integers 0..15)")
    x1 = (1, 14, 4, 8, 4)
    return [(g ^ x1[0], x1[1], x1[2], x1[3], x1[4]) for g in anchors_f16]


# ---------------------------------------------------------------------------
# Algorithm 4: Unmodified Standard Shamir Share & Reconstruct (v_i = 1)
# ---------------------------------------------------------------------------

def shamir_share(
    field: GF2Ext,
    alphas: Sequence[int],
    k: int,
    secret: int,
    randbits: Callable[[int], int] = secrets.randbits,
) -> List[int]:
    """
    Standard Shamir (k, n) sharing over F_{2^d}:
      f(X) = secret + f_1 X + ... + f_{k-1} X^{k-1},  y_i = f(alpha_i).
    """
    if not (2 <= k <= len(alphas)):
        raise ValueError("Require 2 <= k <= n")
    coeffs = [secret] + [field.rand_elem(randbits) for _ in range(k - 1)]
    shares = []
    for a in alphas:
        # Horner's method
        val = 0
        for c in reversed(coeffs):
            val = field.add(field.mul(val, a), c)
        shares.append(val)
    return shares


def shamir_reconstruct(
    field: GF2Ext,
    subset_alphas: Sequence[int],
    subset_shares: Sequence[int],
) -> int:
    """Lagrange interpolation at X = 0 from any k shares."""
    k = len(subset_alphas)
    if k != len(subset_shares) or k < 2:
        raise ValueError("Need at least 2 matching (alpha, share) pairs")
    secret = 0
    for i in range(k):
        num = 1
        den = 1
        ai = subset_alphas[i]
        for j in range(k):
            if i == j:
                continue
            aj = subset_alphas[j]
            # At X = 0: numerator *= (0 - aj) = aj (in char 2), denom *= (ai - aj)
            num = field.mul(num, field.neg(aj))
            den = field.mul(den, field.sub(ai, aj))
        lam_i = field.mul(num, field.inv(den))
        secret = field.add(secret, field.mul(subset_shares[i], lam_i))
    return secret


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------

def _run_self_tests() -> None:
    import random

    rng = random.Random(42)
    det_randbits = rng.getrandbits

    # 1. Verify GF(2^128) and GF(2^256) arithmetic & inverses
    for label, fld in [("GF(2^128)", GF2_128), ("GF(2^256)", GF2_256)]:
        for _ in range(20):
            a = fld.rand_elem(det_randbits)
            if a != 0:
                assert fld.mul(a, fld.inv(a)) == 1, f"{label} inverse failed"
        # Verify Frobenius identity a^(2^d) == a on a non-trivial element
        z = 2
        cur = z
        for _ in range(fld.d):
            cur = fld.mul(cur, cur)
        assert cur == z, f"{label} polynomial failed Frobenius check"

    # 2. Algorithm 1: Single-Seed Additive Shift over GF(2^128), n=9, k=3
    anchors_9 = list(range(1, 10))
    alphas_shift = setup_additive_shift(GF2_128, anchors_9, det_randbits)
    assert len(set(alphas_shift)) == 9 and 0 not in alphas_shift
    secret = GF2_128.rand_elem(det_randbits)
    shares = shamir_share(GF2_128, alphas_shift, k=3, secret=secret, randbits=det_randbits)
    assert shamir_reconstruct(GF2_128, alphas_shift[:3], shares[:3]) == secret
    assert shamir_reconstruct(GF2_128, alphas_shift[-3:], shares[-3:]) == secret

    # 3. Algorithm 2: Two-Seed Rational Pole over GF(2^128), n=26, k=3
    anchors_26 = list(range(1, 27))
    alphas_pole = setup_two_seed_pole(GF2_128, anchors_26, det_randbits)
    assert len(set(alphas_pole)) == 26 and 0 not in alphas_pole
    secret2 = GF2_128.rand_elem(det_randbits)
    shares2 = shamir_share(GF2_128, alphas_pole, k=3, secret=secret2, randbits=det_randbits)
    assert shamir_reconstruct(GF2_128, [alphas_pole[0], alphas_pole[12], alphas_pole[25]],
                              [shares2[0], shares2[12], shares2[25]]) == secret2

    # 4. Algorithm 3(a): Affine Hyperplane over GF(2^128), n=64, fixed b_star=1
    b_star = 1
    alphas_hyp = setup_affine_hyperplane(GF2_128, n=64, b_star=b_star)
    assert len(set(alphas_hyp)) == 64 and 0 not in alphas_hyp
    assert all(GF2_128.trace(GF2_128.mul(b_star, a)) == 1 for a in alphas_hyp)
    shares3 = shamir_share(GF2_128, alphas_hyp, k=2, secret=secret, randbits=det_randbits)
    assert shamir_reconstruct(GF2_128, alphas_hyp[10:12], shares3[10:12]) == secret

    # 5. Algorithm 3(b): BCH Primitive Prefix over GF(2^8), n=8 (k=2)
    alphas_bch = setup_bch_primitive_prefix(GF2_8_PRIM, omega=2, n=8)
    assert len(set(alphas_bch)) == 8 and 0 not in alphas_bch
    shares4 = shamir_share(GF2_8_PRIM, alphas_bch, k=2, secret=0xAB, randbits=det_randbits)
    assert shamir_reconstruct(GF2_8_PRIM, [alphas_bch[2], alphas_bch[7]],
                              [shares4[2], shares4[7]]) == 0xAB

    # 6. Algorithm 3(c): Tower MDS over F_{16}[T]/(T^5 - 2)
    alphas_tower = setup_tower_mds_f2_20([0, 1])
    assert len(alphas_tower) == 2 and alphas_tower[0] != alphas_tower[1]

    print("ALL REFERENCE SCHEME TESTS PASSED.")


if __name__ == "__main__":
    _run_self_tests()
