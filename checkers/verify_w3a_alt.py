#!/usr/bin/env python3
"""
Second independent zero-dependency exact verifier for cert/w3a_spec.json.
Shares NO code with checkers/verify_w3a.py and uses distinct algorithms:
  - Level-2 sync: exhaustive 64-case (S, F) forced-blocker DP.
  - Level-3 companion blocker: Boolean reachability matrix powers R^14, R^15.
  - Module polynomials: verified algebraic score decomposition
      lo = -1872 + 5616*s + 2247*delta,  hi = 6 - 9*s.
  - Macro counting: positive-only decomposition (accepted blocker-free
      occupancy polynomial trace + >=1 companion-blocker block trace),
      avoiding subtraction of rounded quantities and negative sentinels.
  - Spectral isolation: base-10 scale S = 10^48, f = 223/100, price grid 10^40.
"""
import hashlib
import json
import math
import sys
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Alternative verifier refuses Python optimized mode (-O / PYTHONOPTIMIZE)")

getcontext().prec = 90

SPEC_SHA256 = "474ea16dac2c7f47cf8c2fd0509686bc424685630cecdeb3993280f17890757b"
TARGET_GRID = 2229671139787
GRID = 10**12
MOD = 10**9 + 7

# Lu (arXiv:2611.30110v1), Table 2 printed 12-decimal floors.
TABLE2 = {
    144: (Fraction(313436531305, 10**12), Fraction(328092514121, 10**12)),
    182: (Fraction(313436531305, 10**12), Fraction(328035264355, 10**12)),
    183: (Fraction(313436531305, 10**12), Fraction(328032524173, 10**12)),
    252: (Fraction(313436531305, 10**12), Fraction(327984670844, 10**12)),
    641: (Fraction(313436531305, 10**12), Fraction(327904358794, 10**12)),
}


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def strict_int(x, label: str) -> int:
    if type(x) is not int:
        raise TypeError(f"{label} must be int, got {type(x).__name__}")
    return x


def witness_bits(a: int, b: int, c: int, mask_full: int) -> int:
    return ((a & b & ~c) | (a & ~b & c) | (~a & b & c)) & mask_full


def mat_mul_bool(A, B):
    out = [0] * 8
    for i in range(8):
        row = A[i]
        acc = 0
        for j in range(8):
            if (row >> j) & 1:
                acc |= B[j]
        out[i] = acc
    return out


def mat_pow_bool(A, e: int):
    res = [1 << i for i in range(8)]
    base = list(A)
    while e > 0:
        if e & 1:
            res = mat_mul_bool(res, base)
        base = mat_mul_bool(base, base)
        e >>= 1
    return res


def main():
    spec_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / "cert" / "w3a_spec.json"
    raw = spec_path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    print(f"=== ALTERNATIVE INDEPENDENT VERIFICATION OF {spec_path.name} ===", flush=True)
    print(f"  SHA-256: {digest}", flush=True)
    must(digest == SPEC_SHA256, f"SHA-256 mismatch: {digest}")

    spec = json.loads(raw.decode("utf-8"))
    inn = spec["inner"]
    must(strict_int(spec["states"], "states") == 2 and strict_int(spec["root"], "root") == 0, "bad outer states/root")
    must(spec["rule"] == "occupancy_with_start_ties", "bad rule")
    J = strict_int(spec["length"], "length")
    must(J == 32, f"expected J=32, got {J}")

    must(strict_int(inn["states"], "inner.states") == 2 and strict_int(inn["root"], "inner.root") == 0, "bad inner states/root")
    L = strict_int(inn["length"], "inner.length")
    W = strict_int(inn["atom_width"], "atom_width")
    SC = strict_int(inn["atom_scalar_mask"], "atom_scalar_mask")
    must(L == 31 and W == 6 and SC == 32, "unexpected inner geometry")
    FULL = (1 << W) - 1

    atoms = []
    for i, a in enumerate(inn["atoms"]):
        must(isinstance(a, list) and len(a) == 4, f"bad atom {i}")
        atoms.append(tuple(strict_int(v, f"atom[{i}]") for v in a))
    NA = len(atoms)
    must(len({a[2] for a in atoms}) == NA, "atom masks not unique")

    BLK = {strict_int(x, "blocking") for x in inn["blocking"]}
    LO = [strict_int(x, "lower") for x in inn["scores"]["lower"]]
    HI = [strict_int(x, "upper") for x in inn["scores"]["upper"]]
    LO0 = [strict_int(x, "lower_start") for x in inn["scores"]["lower_start"]]
    HI0 = [strict_int(x, "upper_start") for x in inn["scores"]["upper_start"]]
    (P1T0, P1B0), (P1T1, P1B1) = [(strict_int(t, "p1t"), strict_int(b, "p1b")) for t, b in inn["ports"]]
    (M0, T0, B0), (M1, T1, B1) = [(strict_int(m, "m"), strict_int(t, "t"), strict_int(b, "b")) for m, t, b in spec["ports"]]
    CLS = tuple(strict_int(x, "blocker_class") for x in spec["blocker_class"])
    must((P1T0, P1B0, P1T1, P1B1) == (0, 0, 15, 0), "unexpected inner ports")
    must((M0, T0, B0, M1, T1, B1) == (0, 23, 0, 2, 23, 0), "unexpected macro ports")

    # Verify algebraic score decomposition atom-by-atom
    deltas = []
    for i, (s, d, m, ty) in enumerate(atoms):
        num = LO[i] + 1872 - 5616 * s
        must(num % 2247 == 0, f"lower score decomposition failed at atom {i}")
        deltas.append(num // 2247)
        must(HI[i] == 6 - 9 * s, f"upper score decomposition failed at atom {i}")

    # --- 1. Exhaustive 64-case (S, F) Level-2 synchronization ---
    by_src = defaultdict(set)
    n_compat = 0
    for i, j, k in product(range(NA), repeat=3):
        a, b, c = atoms[i], atoms[j], atoms[k]
        if witness_bits(a[2], b[2], c[2], FULL):
            continue
        n_compat += 1
        by_src[(a[0], b[0], c[0])].add((
            (a[1], b[1], c[1]),
            not (i == j == k),
            (a[3] in BLK, b[3] in BLK, c[3] in BLK),
            (LO[i], LO[j], LO[k]),
            (HI[i], HI[j], HI[k]),
        ))

    excluded_classes = 0
    for S in product((0, 1), repeat=3):
        for F in product((False, True), repeat=3):
            need = 3 - sum(F)
            init_lo = sum(LO0[S[p]] for p in range(3) if not F[p])
            init_hi = sum(HI0[S[p]] for p in range(3) if not F[p])
            dp = {(S, False, (False, False, False)): (init_lo, init_hi)}
            for _ in range(L):
                nxt = {}
                for (cur, mk, got), (ml, mh) in dp.items():
                    for d3, une, blk3, lo3, hi3 in by_src.get(cur, ()):
                        if any(blk3[p] and not F[p] for p in range(3)):
                            continue
                        g2 = (got[0] or (F[0] and blk3[0]), got[1] or (F[1] and blk3[1]), got[2] or (F[2] and blk3[2]))
                        key = (d3, mk or une, g2)
                        vl = ml + sum(lo3[p] for p in range(3) if not F[p])
                        vh = mh + sum(hi3[p] for p in range(3) if not F[p])
                        if key in nxt:
                            ol, oh = nxt[key]
                            nxt[key] = (vl if vl > ol else ol, vh if vh > oh else oh)
                        else:
                            nxt[key] = (vl, vh)
                dp = nxt
            end = dp.get((S, True, F))
            if end is None:
                continue
            must(need > 0, f"L2 FAIL: all-blocked unequal triple at start {S}")
            ml, mh = end
            must(ml < need or mh < need, f"L2 FAIL: start {S} F {F} ml={ml} mh={mh} need={need}")
            excluded_classes += 1
    print(f"  [ALT-L2] 64-case (S,F) DP PASS: {n_compat} compatible triples, {excluded_classes} mixed classes excluded", flush=True)

    # --- 2. Matrix-power Level-3 companion-blocker exclusion (R^14, R^15) ---
    R_plain = [0] * 8
    for a, b, c in product(atoms, repeat=3):
        if witness_bits(a[2], b[2], c[2], FULL):
            continue
        sv = (a[0] << 2) | (b[0] << 1) | c[0]
        dv = (a[1] << 2) | (b[1] << 1) | c[1]
        R_plain[sv] |= 1 << dv
    R14 = mat_pow_bool(R_plain, P1T1 - P1T0 - 1)       # 14 steps: t=1..14
    R15 = mat_pow_bool(R_plain, L - P1T1 - 1)          # 15 steps: t=16..30

    def relaxed_transitions(want_typ: int, want_bit: int):
        out = {1: [], 2: []}
        seen_t = set()
        for a, b, c in product(atoms, repeat=3):
            if witness_bits(a[2], b[2], c[2], FULL) & ~1:
                continue
            sv = (a[0] << 2) | (b[0] << 1) | c[0]
            dv = (a[1] << 2) | (b[1] << 1) | c[1]
            bits = (a[2] & 1, b[2] & 1, c[2] & 1)
            ps = bits[0] + bits[1] + bits[2]
            if ps not in (1, 2):
                continue
            hm = (
                (4 if (a[3] == want_typ and bits[0] == want_bit) else 0)
                | (2 if (b[3] == want_typ and bits[1] == want_bit) else 0)
                | (1 if (c[3] == want_typ and bits[2] == want_bit) else 0)
            )
            key = (ps, sv, dv, hm)
            if key not in seen_t:
                seen_t.add(key)
                out[ps].append((sv, dv, hm))
        return out

    T_p0 = relaxed_transitions(CLS[0], CLS[1])
    T_p1 = relaxed_transitions(CLS[2], CLS[3])
    # Persistent sum s in {1, 2}: p0 has raw bit sum = s, p1 has raw bit sum = 3 - s (since c2 = 1 - bit)
    for s_val in (1, 2):
        joined = 0
        bad_hits = 0
        for sv0, dv0, hm0 in T_p0[s_val]:
            for sv1, dv1, hm1 in T_p1[3 - s_val]:
                if ((R14[dv0] >> sv1) & 1) and ((R15[dv1] >> sv0) & 1):
                    joined += 1
                    if hm0 & hm1:
                        bad_hits += 1
        must(bad_hits == 0, f"ALT-L3 blocker_class FAIL at persistent sum {s_val}: {bad_hits} hits")
        print(f"  [ALT-L3] R^14/R^15 join sum={s_val}: {joined} joinable pairs, 0 hitting blocker_class", flush=True)

    # --- 3. Algebraic-score module polynomials ---
    # Track state (cur_s, b2, c2, cls_ok, n1, dsum, blk) -> dict{k7: (scalar_weighted_sum, raw_walk_count)}
    # For pin in (-1, 0, 1): -1 = unpinned, 0/1 = pinned bit0 at T0=23.
    print("  [ALT-DP] Computing algebraic-score module polynomials...", flush=True)
    mod_norm = {}
    mod_cls = {}
    raw_norm = {}
    raw_cls = {}
    tot_admitted_unpinned = 0
    tot_cls_unpinned = 0
    for pin in (-1, 0, 1):
        n7_mod = 153 if pin < 0 else 152
        poly_all = [[defaultdict(int) for _ in range(2)] for _ in range(2)]
        poly_cl = [[defaultdict(int) for _ in range(2)] for _ in range(2)]
        cnt_all = [[0, 0], [0, 0]]
        cnt_cl = [[0, 0], [0, 0]]
        for st in (0, 1):
            dp = {(st, 0, 0, 0, 0, 0, False): {0: (1, 1)}}
            for t in range(L):
                nxt = defaultdict(lambda: defaultdict(lambda: [0, 0]))
                erase_b0 = (t == P1T0) or (t == P1T1) or (pin >= 0 and t == T0)
                rem7_mask = 30 if erase_b0 else 31  # bits 1..4 vs bits 0..4
                for (cu, b2, c2, cl, n1, ds, bl), kdict in dp.items():
                    for idx, (s, d, m, ty) in enumerate(atoms):
                        if s != cu:
                            continue
                        bit0 = m & 1
                        if pin >= 0 and t == T0 and bit0 != pin:
                            continue
                        nb = bit0 if t == P1T0 else b2
                        nc = (1 - bit0) if t == P1T1 else c2
                        if t == P1T0:
                            ncl = 1 if (ty == CLS[0] and bit0 == CLS[1]) else 0
                        elif t == P1T1:
                            ncl = 1 if (cl and ty == CLS[2] and bit0 == CLS[3]) else 0
                        else:
                            ncl = cl
                        nbl = bl or (ty in BLK)
                        nn1 = 0 if nbl else (n1 + s)
                        nds = 0 if nbl else (ds + deltas[idx])
                        dk7 = bin(m & rem7_mask).count("1")
                        sc_mult = 1 if (m & 32) else 2
                        dst = nxt[(d, nb, nc, ncl, nn1, nds, nbl)]
                        for k7, (sw, rc) in kdict.items():
                            cell = dst[k7 + dk7]
                            cell[0] += sw * sc_mult
                            cell[1] += rc
                dp = {k: {kk: (vv[0], vv[1]) for kk, vv in v.items()} for k, v in nxt.items()}
            for (cu, b2, c2, cl, n1, ds, bl), kdict in dp.items():
                if cu != st:
                    continue
                lo_v = -1872 * L + 5616 * n1 + 2247 * ds + LO0[st]
                hi_v = 6 * L - 9 * n1 + HI0[st]
                if not (bl or (lo_v > 0 and hi_v > 0)):
                    continue
                for k7, (sw, rc) in kdict.items():
                    must(0 <= k7 <= n7_mod, "k7 range error")
                    poly_all[b2][c2][k7] += sw
                    cnt_all[b2][c2] += rc
                    if cl:
                        poly_cl[b2][c2][k7] += sw
                        cnt_cl[b2][c2] += rc
        if pin == -1:
            tot_admitted_unpinned = sum(cnt_all[b][c] for b in (0, 1) for c in (0, 1))
            tot_cls_unpinned = sum(cnt_cl[b][c] for b in (0, 1) for c in (0, 1))
        poly_no = [[defaultdict(int) for _ in range(2)] for _ in range(2)]
        cnt_no = [[cnt_all[b][c] - cnt_cl[b][c] for c in (0, 1)] for b in (0, 1)]
        for b2 in (0, 1):
            for c2 in (0, 1):
                must(cnt_no[b2][c2] >= 0, "negative raw remainder")
                for k7, v in poly_all[b2][c2].items():
                    rem = v - poly_cl[b2][c2].get(k7, 0)
                    must(rem >= 0, "negative remainder in normal poly")
                    if rem:
                        poly_no[b2][c2][k7] = rem
        n7_plain = L * (W - bin(SC).count("1")) - sum(1 for _, b in ((P1T0, P1B0), (P1T1, P1B1)) if not ((SC >> b) & 1))
        n1_plain = L * bin(SC).count("1") - sum(1 for _, b in ((P1T0, P1B0), (P1T1, P1B1)) if ((SC >> b) & 1))
        n7_pin = n7_plain - (0 if ((SC >> B0) & 1) else 1)
        n1_pin = n1_plain - (1 if ((SC >> B0) & 1) else 0)
        dim_plain = 7 * n7_plain + n1_plain
        dim_pin = 7 * n7_pin + n1_pin
        mod_norm[pin] = (n7_plain if pin < 0 else n7_pin, dim_plain if pin < 0 else dim_pin, poly_no)
        mod_cls[pin] = (n7_plain if pin < 0 else n7_pin, dim_plain if pin < 0 else dim_pin, poly_cl)
        raw_norm[pin] = cnt_no
        raw_cls[pin] = cnt_cl

    print(f"  [ALT-DP] Admitted modules: {tot_admitted_unpinned}", flush=True)
    print(f"  [ALT-DP] Companion-blocker modules: {tot_cls_unpinned}", flush=True)
    must(tot_admitted_unpinned == 203118286312432177125046715189632905, "admitted module count mismatch")
    must(tot_cls_unpinned == 410795799706858365269318560164150, "companion-blocker module count mismatch")

    # --- 4. Positive-only macro counter (accepted blocker-free + >=1 blocker_class) ---
    def macro_positive(ev_n, ev_b, modulus=None):
        K = [[0, 0], [0, 0]]
        for B in (0, 1):
            for C in (0, 1):
                pins = {M0: B, M1: 1 - C}
                # Part A: blocker-free walks with 11 <= k <= 21
                P_poly = {0: [[1, 0], [0, 1]]}
                for r in range(J):
                    A_r = ev_n[pins.get(r, -1)]
                    nxt = {}
                    for k, M in P_poly.items():
                        for src_bit, dk in ((0, 0), (1, 1)):
                            cell = nxt.get(k + dk)
                            if cell is None:
                                cell = [[0, 0], [0, 0]]
                                nxt[k + dk] = cell
                            for st in (0, 1):
                                v = M[st][src_bit]
                                if v:
                                    c0 = cell[st][0] + v * A_r[src_bit][0]
                                    c1 = cell[st][1] + v * A_r[src_bit][1]
                                    if modulus is not None:
                                        c0 %= modulus
                                        c1 %= modulus
                                    cell[st][0] = c0
                                    cell[st][1] = c1
                    P_poly = nxt
                part_occ = sum(M[0][0] + M[1][1] for k, M in P_poly.items() if 11 <= k <= 21)

                # Part B: walks with >= 1 blocker_class module
                P0 = [[1, 0], [0, 1]]
                P1 = [[0, 0], [0, 0]]
                for r in range(J):
                    N_r = ev_n[pins.get(r, -1)]
                    B_r = ev_b[pins.get(r, -1)]
                    A_r = [[N_r[i][j] + B_r[i][j] for j in (0, 1)] for i in (0, 1)]
                    nP0 = [[P0[i][0] * N_r[0][j] + P0[i][1] * N_r[1][j] for j in (0, 1)] for i in (0, 1)]
                    nP1 = [
                        [
                            P0[i][0] * B_r[0][j] + P0[i][1] * B_r[1][j] + P1[i][0] * A_r[0][j] + P1[i][1] * A_r[1][j]
                            for j in (0, 1)
                        ]
                        for i in (0, 1)
                    ]
                    if modulus is not None:
                        nP0 = [[x % modulus for x in row] for row in nP0]
                        nP1 = [[x % modulus for x in row] for row in nP1]
                    P0, P1 = nP0, nP1
                part_bc = P1[0][0] + P1[1][1]
                tot = part_occ + part_bc
                K[B][C] = (tot % modulus) if modulus is not None else tot
        return K

    unweighted_mod = macro_positive(
        {p: [[x % MOD for x in row] for row in mat] for p, mat in raw_norm.items()},
        {p: [[x % MOD for x in row] for row in mat] for p, mat in raw_cls.items()},
        modulus=MOD,
    )
    print(f"  [ALT-DP] Unweighted macro cardinality matrix mod 10^9+7: {unweighted_mod}", flush=True)
    must(unweighted_mod == [[386404775, 434050122], [616025615, 386404775]], f"unweighted mod checksum mismatch: {unweighted_mod}")

    S10 = 10**48
    P10 = 10**40
    FN, FD = 223, 100
    D_TOT = (J - 2) * mod_norm[-1][1] + 2 * mod_norm[0][1]
    T_TILT = Fraction(1000001, 1000000)

    def eval_scaled_10(X_fr: Fraction, O_fr: Fraction, up: bool):
        if up:
            xi = -((-X_fr.numerator * P10) // X_fr.denominator)
            oi = -((-O_fr.numerator * P10) // O_fr.denominator)
        else:
            xi = (X_fr.numerator * P10) // X_fr.denominator
            oi = (O_fr.numerator * P10) // O_fr.denominator
        ev_n = {}
        ev_b = {}
        for pin in (-1, 0, 1):
            n7, dim, pn = mod_norm[pin]
            _, _, pb = mod_cls[pin]
            xp = [1] * (n7 + 1)
            op = [1] * (n7 + 1)
            for i in range(1, n7 + 1):
                xp[i] = xp[i - 1] * xi
                op[i] = op[i - 1] * oi
            mult = S10 * (FD**dim)
            den = (P10**n7) * (FN**dim)
            mn = [[0, 0], [0, 0]]
            mb = [[0, 0], [0, 0]]
            for b in (0, 1):
                for c in (0, 1):
                    sn = sum(v * xp[k] * op[n7 - k] for k, v in pn[b][c].items()) * mult
                    sb = sum(v * xp[k] * op[n7 - k] for k, v in pb[b][c].items()) * mult
                    mn[b][c] = (sn + den - 1) // den if up else sn // den
                    mb[b][c] = (sb + den - 1) // den if up else sb // den
            ev_n[pin] = mn
            ev_b[pin] = mb
        return macro_positive(ev_n, ev_b)

    def prices_table2(z_fr: Fraction):
        def td(f: Fraction) -> Decimal:
            return Decimal(f.numerator) / Decimal(f.denominator)
        bd = td(z_fr) / 3
        def Hd(b, u):
            e, B = td(TABLE2[b][0]), td(TABLE2[b][1])
            a = bd * e * u
            return (a + (a * a + 4 * bd * bd * e * B).sqrt()) / 2
        sd = (Hd(252, Decimal(251) / 22).ln() / 251).exp()
        Dd = 12 + 44 * sd
        vd = (Hd(641, Decimal(640) / Dd).ln() / 640).exp()
        Nd = 48 + 2 * Dd * vd
        xd = (4 + 4 * td(z_fr)) / Nd
        yd = Decimal(1) / 16
        U0d = bd * td(TABLE2[183][0]) * (3 * xd + 180 * yd)
        R0d = bd * td(TABLE2[183][1]) / U0d
        l1 = Hd(144, 137 * xd + 6 * yd).ln()
        l2 = 3 * U0d.ln() + Hd(182, 3 * R0d + 178 * yd).ln()
        det = 137 * 718 - 54
        pd = ((718 * l1 - 6 * l2) / det).exp()
        qd = ((137 * l2 - 9 * l1) / det).exp()
        sc = 10**32
        s_, v_, p_, q_ = [Fraction(int(v * (1 - Decimal("1e-25")) * sc), sc) for v in (sd, vd, pd, qd)]
        must(s_ > 0 and v_ > 0 and p_ > 0 and q_ > 0, "non-positive price witness")
        beta = z_fr / 3
        D_ = 12 + 44 * s_
        N_ = 48 + 2 * D_ * v_
        x_ = (4 + 4 * z_fr) / N_
        y_ = Fraction(1, 16)
        U0 = beta * TABLE2[183][0] * (3 * x_ + 180 * y_)
        R0 = beta * TABLE2[183][1] / U0
        for b, u, h in [
            (252, Fraction(251, 22), s_**251),
            (641, Fraction(640) / D_, v_**640),
            (144, 137 * x_ + 6 * y_, p_**137 * q_**6),
            (182, 3 * R0 + 178 * y_, p_**9 * q_**718 / U0**3),
        ]:
            e, B = TABLE2[b]
            must(h > 0 and h * (h - beta * e * u) < beta * beta * e * B, f"A.1 fail b={b}")
        return N_ * p_, 128 * q_

    def pf(M):
        a, b, c, d = M[0][0], M[0][1], M[1][0], M[1][1]
        return (a + d + math.isqrt((a - d) ** 2 + 4 * b * c)) // 2

    DEN_S = S10**J
    unit = (GRID * FN) ** D_TOT
    fd_den = DEN_S * (FD**D_TOT)

    z = Fraction(2)
    for rd in range(12):
        Xf, Yf = prices_table2(z)
        M0_lo = eval_scaled_10(Xf, 64 + Yf, up=False)
        must(min(M0_lo[0][0], M0_lo[0][1], M0_lo[1][0], M0_lo[1][1]) > 0, "M0_lo not positive")
        Jlo = pf(M0_lo)
        tails = []
        for ex, ey in ((-718, 9), (6, -137)):
            Mt = eval_scaled_10(Xf * (T_TILT**ex), 64 + Yf * (T_TILT**ey), up=True)
            ua, ub, uc, ud = Mt[0][0], Mt[0][1], Mt[1][0], Mt[1][1]
            must(Jlo > max(ua, ud) and (Jlo - ua) * (Jlo - ud) > ub * uc, f"tilt fail {(ex, ey)}")
            tails.append(float(Fraction(pf(Mt) + 1, Jlo)))
        guess = int(Decimal(GRID) * Decimal(FN) / Decimal(FD) * ((Decimal(Jlo).ln() - Decimal(DEN_S).ln()) / D_TOT).exp())
        while (guess**D_TOT) * fd_den >= Jlo * unit:
            guess -= 1
        while ((guess + 1) ** D_TOT) * fd_den < Jlo * unit:
            guess += 1
        print(f"  [ALT-BOOT rd {rd}] {float(z):.12f} -> {guess/GRID:.12f} (tails={[round(x,6) for x in tails]})", flush=True)
        if Fraction(guess, GRID) <= z:
            break
        z = Fraction(guess, GRID)

    blo = int(z * GRID)
    must(blo >= TARGET_GRID, f"Target not reached: {blo} < {TARGET_GRID}")
    print(f"\nALT PASS Lambda > {blo // GRID}.{blo % GRID:012d} from z=2 (S=10^48, f=223/100, D={D_TOT})", flush=True)


if __name__ == "__main__":
    main()
