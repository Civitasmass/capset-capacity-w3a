#!/usr/bin/env python3
"""
Primary standalone exact verifier for the 3-level nested cyclic-port
cap-set lower bound:  Lambda > 2.229671139787  from z = 2.

Requirements: Python 3.9+ standard library only, no network, no external data.
Grouped-node acceptance bounds are imported from Lu (arXiv:2611.30110v1,
Lemma 5.1, Table 2, and Appendix C); substituting the five printed pairs of
12-decimal Table 2 floors is justified by Lemma 4.1 in PROOF.md.
"""
import argparse
import copy
import hashlib
import json
import math
from collections import defaultdict, deque
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Certificate verification refuses Python optimized mode (-O / PYTHONOPTIMIZE)")

getcontext().prec = 100

EXPECTED_SPEC_SHA256 = "474ea16dac2c7f47cf8c2fd0509686bc424685630cecdeb3993280f17890757b"
HEADLINE_TARGET_GRID = 2229671139787  # 2.229671139787

# Five printed pairs of 12-decimal lower bounds from Table 2 of Lu (arXiv:2611.30110v1, p. 11):
# floor(10^12 * eta_b) and floor(10^12 * B_b) for b in {144, 182, 183, 252, 641}.
LU_TABLE2_FLOORS = {
    144: (Fraction(313436531305, 10**12), Fraction(328092514121, 10**12)),
    182: (Fraction(313436531305, 10**12), Fraction(328035264355, 10**12)),
    183: (Fraction(313436531305, 10**12), Fraction(328032524173, 10**12)),
    252: (Fraction(313436531305, 10**12), Fraction(327984670844, 10**12)),
    641: (Fraction(313436531305, 10**12), Fraction(327904358794, 10**12)),
}

GRID = 10**12
S_BITS = 200
S_INT = 1 << S_BITS
P_BITS = 140
P_INT = 1 << P_BITS
F_NORM = Fraction(222967, 100000)


class VerificationError(ValueError):
    """Raised when any schema, synchronization, price, or spectral obligation fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def require_int(val, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"{name} must be a strict int (not {type(val).__name__}): {val!r}")
    return val


def require_exact_rational(val, name: str) -> Fraction:
    """Accept only Fraction or strict int (converted to Fraction); reject float/bool/etc."""
    if isinstance(val, Fraction):
        return val
    if type(val) is int:
        return Fraction(val)
    raise TypeError(f"{name} must be Fraction or strict int (not {type(val).__name__}): {val!r}")


def _no_duplicate_keys(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise VerificationError(f"Duplicate JSON object key: {k!r}")
        obj[k] = v
    return obj


def load_json_strict(text: str) -> dict:
    return json.loads(text, object_pairs_hook=_no_duplicate_keys)


def popcount(x: int) -> int:
    return bin(x).count("1")


def two_ones_mask(a: int, b: int, c: int) -> int:
    """Bitmask of coordinates where exactly two of (a, b, c) equal 1."""
    return (a & b & ~c) | (a & ~b & c) | (~a & b & c)


def occ_accepted(root_bit: int, k: int, L3: int) -> bool:
    return (3 * k > L3 or (3 * k == L3 and root_bit == 0)) and (
        3 * k < 2 * L3 or (3 * k == 2 * L3 and root_bit == 1)
    )


def validate_node_rates(nr: dict) -> dict:
    """Validate rate dict: exact rationals bounded above by Lu's printed Table 2 floors."""
    require(isinstance(nr, dict), "node_rates must be a dict")
    require(set(nr.keys()) == set(LU_TABLE2_FLOORS.keys()), "node_rates must have exact keys {144,182,183,252,641}")
    out = {}
    for b, pair in nr.items():
        require(isinstance(pair, tuple) and len(pair) == 2, f"node_rates[{b}] must be a 2-tuple")
        eta = require_exact_rational(pair[0], f"node_rates[{b}][0]")
        B = require_exact_rational(pair[1], f"node_rates[{b}][1]")
        max_eta, max_B = LU_TABLE2_FLOORS[b]
        require(0 < eta <= max_eta, f"node_rates[{b}] eta={eta} must lie in (0, Table2 floor {max_eta}]")
        require(0 < B <= max_B, f"node_rates[{b}] B={B} must lie in (0, Table2 floor {max_B}]")
        out[b] = (eta, B)
    return out


def validate_spec_schema(spec: dict) -> dict:
    """Strict type & structural validation; rejects floats, booleans, and unknown keys."""
    require(isinstance(spec, dict), "Top-level spec must be a JSON object")
    allowed_top = {"states", "root", "inner", "length", "ports", "rule", "blocker_class"}
    extra_top = set(spec.keys()) - allowed_top
    require(not extra_top, f"Unexpected top-level keys: {sorted(extra_top)}")
    for req_k in ("states", "root", "inner", "length", "ports", "rule"):
        require(req_k in spec, f"Missing required top-level key: {req_k}")

    require(require_int(spec["states"], "states") == 2, "states must equal 2")
    require(require_int(spec["root"], "root") == 0, "root must equal 0")
    require(spec["rule"] == "occupancy_with_start_ties", "rule must be 'occupancy_with_start_ties'")
    L3 = require_int(spec["length"], "length")
    require(L3 >= 1, "Macro length must be >= 1")

    inner = spec["inner"]
    require(isinstance(inner, dict), "inner must be a JSON object")
    allowed_inner = {
        "states", "root", "length", "atom_width", "atom_scalar_mask",
        "atoms", "blocking", "ports", "scores",
    }
    extra_inner = set(inner.keys()) - allowed_inner
    require(not extra_inner, f"Unexpected inner keys: {sorted(extra_inner)}")
    for req_k in allowed_inner:
        require(req_k in inner, f"Missing required inner key: {req_k}")

    require(require_int(inner["states"], "inner.states") == 2, "inner.states must equal 2")
    require(require_int(inner["root"], "inner.root") == 0, "inner.root must equal 0")
    L2 = require_int(inner["length"], "inner.length")
    W = require_int(inner["atom_width"], "inner.atom_width")
    sc_mask = require_int(inner["atom_scalar_mask"], "inner.atom_scalar_mask")
    require(L2 >= 2, "inner.length must be >= 2")
    require(W >= 1, "inner.atom_width must be >= 1")
    require(0 <= sc_mask < (1 << W), "inner.atom_scalar_mask out of range")

    raw_atoms = inner["atoms"]
    require(isinstance(raw_atoms, list) and len(raw_atoms) > 0, "inner.atoms must be a non-empty list")
    atoms = []
    seen_w = set()
    valid_typs = set()
    for idx, entry in enumerate(raw_atoms):
        require(isinstance(entry, list) and len(entry) == 4, f"atom[{idx}] must be a 4-list")
        s = require_int(entry[0], f"atom[{idx}].s")
        d = require_int(entry[1], f"atom[{idx}].d")
        w = require_int(entry[2], f"atom[{idx}].w")
        typ = require_int(entry[3], f"atom[{idx}].typ")
        require(s in (0, 1) and d in (0, 1), f"atom[{idx}] states must be in {{0,1}}")
        require(0 <= w < (1 << W), f"atom[{idx}] mask out of range")
        require(w not in seen_w, f"duplicate atom mask {w}")
        seen_w.add(w)
        valid_typs.add(typ)
        atoms.append((s, d, w, typ))

    raw_blk = inner["blocking"]
    require(isinstance(raw_blk, list), "inner.blocking must be a list")
    blocks = set()
    for i, bt in enumerate(raw_blk):
        bval = require_int(bt, f"inner.blocking[{i}]")
        require(bval not in blocks, f"duplicate blocking type {bval}")
        require(bval in valid_typs, f"unknown blocking type {bval}")
        blocks.add(bval)

    raw_p2 = inner["ports"]
    require(isinstance(raw_p2, list) and len(raw_p2) == 2, "inner.ports must have length 2")
    p2 = []
    for i, pair in enumerate(raw_p2):
        require(isinstance(pair, list) and len(pair) == 2, f"inner.ports[{i}] must be a 2-list")
        t = require_int(pair[0], f"inner.ports[{i}][0]")
        b = require_int(pair[1], f"inner.ports[{i}][1]")
        require(0 <= t < L2 and 0 <= b < W, f"inner.ports[{i}] out of range: {(t, b)}")
        p2.append((t, b))
    require(len(set(p2)) == 2, "inner.ports must be distinct")

    scores = inner["scores"]
    require(isinstance(scores, dict), "inner.scores must be a JSON object")
    allowed_scores = {"lower", "upper", "lower_start", "upper_start", "slope"}
    extra_scores = set(scores.keys()) - allowed_scores
    require(not extra_scores, f"Unexpected scores keys: {sorted(extra_scores)}")
    for req_k in ("lower", "upper", "lower_start", "upper_start"):
        require(req_k in scores and isinstance(scores[req_k], list), f"Missing/invalid scores.{req_k}")
    require(len(scores["lower"]) == len(atoms) and len(scores["upper"]) == len(atoms), "Score vector length mismatch")
    require(len(scores["lower_start"]) == 2 and len(scores["upper_start"]) == 2, "Start score length must be 2")
    lo_s = [require_int(v, f"scores.lower[{i}]") for i, v in enumerate(scores["lower"])]
    hi_s = [require_int(v, f"scores.upper[{i}]") for i, v in enumerate(scores["upper"])]
    lo0 = [require_int(v, f"scores.lower_start[{i}]") for i, v in enumerate(scores["lower_start"])]
    hi0 = [require_int(v, f"scores.upper_start[{i}]") for i, v in enumerate(scores["upper_start"])]
    if "slope" in scores:
        # Optional provenance metadata recording the search parameterization (unused in admission).
        require(isinstance(scores["slope"], list) and len(scores["slope"]) == 2, "scores.slope must be a 2-list")
        for i, v in enumerate(scores["slope"]):
            require(require_int(v, f"scores.slope[{i}]") > 0, f"scores.slope[{i}] must be positive")

    raw_p3 = spec["ports"]
    require(isinstance(raw_p3, list) and len(raw_p3) == 2, "ports must have length 2")
    p3 = []
    for i, trip in enumerate(raw_p3):
        require(isinstance(trip, list) and len(trip) == 3, f"ports[{i}] must be a 3-list")
        tm = require_int(trip[0], f"ports[{i}][0]")
        ti = require_int(trip[1], f"ports[{i}][1]")
        bi = require_int(trip[2], f"ports[{i}][2]")
        require(0 <= tm < L3 and 0 <= ti < L2 and 0 <= bi < W, f"ports[{i}] out of range: {(tm, ti, bi)}")
        require((ti, bi) not in p2, f"Level-3 port {(ti, bi)} collides with Level-2 port {p2}")
        p3.append((tm, ti, bi))
    require(len(set(p3)) == 2, "Macro ports must be distinct")
    require(p3[0][0] != p3[1][0], "Macro ports must lie in distinct macro steps")

    bc = None
    if "blocker_class" in spec:
        raw_bc = spec["blocker_class"]
        require(isinstance(raw_bc, list) and len(raw_bc) == 4, "blocker_class must be a 4-list")
        t0_c = require_int(raw_bc[0], "blocker_class[0]")
        b0_c = require_int(raw_bc[1], "blocker_class[1]")
        t1_c = require_int(raw_bc[2], "blocker_class[2]")
        b1_c = require_int(raw_bc[3], "blocker_class[3]")
        require(b0_c in (0, 1) and b1_c in (0, 1), "blocker_class bits must be in {0, 1}")
        require(p2[0][0] != p2[1][0], "blocker_class requires distinct inner port steps")
        bc = (t0_c, b0_c, t1_c, b1_c)

    return {
        "L2": L2, "L3": L3, "W": W, "sc_mask": sc_mask, "atoms": atoms,
        "blocks": blocks, "p2": p2, "p3": p3,
        "lo_s": lo_s, "hi_s": hi_s, "lo0": lo0, "hi0": hi0, "bc": bc,
    }


def verify_sync(spec: dict, verbose: bool = True) -> dict:
    """Exhaustive finite verification of Levels 1, 2, 3 and top-level root return."""
    cfg = validate_spec_schema(spec)
    atoms, L2, L3, p2, bc = cfg["atoms"], cfg["L2"], cfg["L3"], cfg["p2"], cfg["bc"]
    blocks, lo_s, hi_s, lo0, hi0 = cfg["blocks"], cfg["lo_s"], cfg["hi_s"], cfg["lo0"], cfg["hi0"]

    # --- Lemma 2.2: Level-2 full-word synchronization ---
    adj_full = [[] for _ in range(8)]
    compat_count = 0
    for i, a in enumerate(atoms):
        for j, b in enumerate(atoms):
            for k, c in enumerate(atoms):
                if two_ones_mask(a[2], b[2], c[2]) != 0:
                    continue
                compat_count += 1
                sv = (a[0] << 2) | (b[0] << 1) | c[0]
                dv = (a[1] << 2) | (b[1] << 1) | c[1]
                has_blk = (a[3] in blocks) or (b[3] in blocks) or (c[3] in blocks)
                unequal = not (i == j == k)
                dl = lo_s[i] + lo_s[j] + lo_s[k]
                du = hi_s[i] + hi_s[j] + hi_s[k]
                adj_full[sv].append((dv, has_blk, unequal, dl, du))
    adj_full_uniq = [sorted(set(row)) for row in adj_full]

    for s0 in range(8):
        dp_blk = {(s0, False, False)}
        for _ in range(L2):
            nxt = set()
            for s, unq, blk in dp_blk:
                for dv, hb, u, dl, du in adj_full_uniq[s]:
                    nxt.add((dv, unq or u, blk or hb))
            dp_blk = nxt
        require(
            (s0, True, True) not in dp_blk,
            f"Level-2 FAIL: start={s0} admits unequal full-compatible closed walk touching a blocker",
        )
        if (s0, True, False) not in dp_blk:
            continue

        l_init = sum(lo0[(s0 >> (2 - ax)) & 1] for ax in range(3))
        u_init = sum(hi0[(s0 >> (2 - ax)) & 1] for ax in range(3))
        dp_lo = {(s0, False): l_init}
        dp_hi = {(s0, False): u_init}
        for _ in range(L2):
            n_lo = {}
            n_hi = {}
            for (s, unq), val in dp_lo.items():
                for dv, hb, u, dl, du in adj_full_uniq[s]:
                    if hb:
                        continue
                    key = (dv, unq or u)
                    nv = val + dl
                    if key not in n_lo or nv > n_lo[key]:
                        n_lo[key] = nv
            for (s, unq), val in dp_hi.items():
                for dv, hb, u, dl, du in adj_full_uniq[s]:
                    if hb:
                        continue
                    key = (dv, unq or u)
                    nv = val + du
                    if key not in n_hi or nv > n_hi[key]:
                        n_hi[key] = nv
            dp_lo, dp_hi = n_lo, n_hi
        max_lo = dp_lo.get((s0, True), -10**18)
        max_hi = dp_hi.get((s0, True), -10**18)
        require(
            max_lo < 3 or max_hi < 3,
            f"Level-2 FAIL: start={s0} has max_lo={max_lo} >= 3 and max_hi={max_hi} >= 3",
        )
        if verbose:
            print(
                f"  [L2] start={s0} (pop={popcount(s0)}): no-blocker=OK, "
                f"max_lo={max_lo}, max_hi={max_hi} -> EXCLUDED"
            )

    # --- Corollary 2.3 & Lemma 2.1: forced port-witness upper relation ---
    upper_rel = set()
    for a in (0, 7):
        for b in (0, 7):
            upper_rel.add((a, b, False))
    for a in range(8):
        for b in range(8):
            if popcount(a) == 2 or popcount(b) == 1:
                upper_rel.add((a, b, True))

    reach_any = [set() for _ in range(8)]
    for u in range(8):
        q = deque([u])
        seen = set()
        while q:
            x = q.popleft()
            for a, b, _ in upper_rel:
                if a == x and b not in seen:
                    seen.add(b)
                    q.append(b)
        reach_any[u] = seen

    for a, b, m in upper_rel:
        if m and a in reach_any[b]:
            scc = {v for v in range(8) if v in reach_any[a] and a in reach_any[v]}
            for v in scc:
                require(
                    popcount(v) == popcount(a) and popcount(a) in (1, 2),
                    "upper_rel SCC invariant violated",
                )
    if verbose:
        print(f"  [L2] {compat_count}/{len(atoms)**3} compatible triples; port-witness SCC invariant PASS")

    # --- Lemma 2.4: Companion-blocker exclusion on persistent mixed states ---
    if bc is not None:
        (t0_p2, b0_p2), (t1_p2, b1_p2) = p2
        plain_edges = defaultdict(set)
        for a, b, c in product(atoms, repeat=3):
            if two_ones_mask(a[2], b[2], c[2]) != 0:
                continue
            plain_edges[(a[0] << 2) | (b[0] << 1) | c[0]].add((a[1] << 2) | (b[1] << 1) | c[1])

        def port_step_edges(bit_idx: int, want_typ: int, want_bit: int):
            omit = 1 << bit_idx
            out = defaultdict(set)
            for a, b, c in product(atoms, repeat=3):
                if (two_ones_mask(a[2], b[2], c[2]) & ~omit) != 0:
                    continue
                sv = (a[0] << 2) | (b[0] << 1) | c[0]
                dv = (a[1] << 2) | (b[1] << 1) | c[1]
                bits = ((a[2] >> bit_idx) & 1, (b[2] >> bit_idx) & 1, (c[2] >> bit_idx) & 1)
                pr = bits[0] + bits[1] + bits[2]
                hm = (
                    (4 if (a[3] == want_typ and bits[0] == want_bit) else 0)
                    | (2 if (b[3] == want_typ and bits[1] == want_bit) else 0)
                    | (1 if (c[3] == want_typ and bits[2] == want_bit) else 0)
                )
                out[sv].add((dv, pr, hm))
            return out

        step_p0 = port_step_edges(b0_p2, bc[0], bc[1])
        step_p1 = port_step_edges(b1_p2, bc[2], bc[3])

        for s0 in range(8):
            states = {(s0, -1, -1, 0, 0)}
            for t in range(L2):
                nxt = set()
                if t == t0_p2:
                    for s, pop0, pop1, h0, h1 in states:
                        for dv, pr, hm in step_p0[s]:
                            nxt.add((dv, pr, pop1, hm, h1))
                elif t == t1_p2:
                    for s, pop0, pop1, h0, h1 in states:
                        for dv, pr, hm in step_p1[s]:
                            nxt.add((dv, pop0, 3 - pr, h0, hm))
                else:
                    for s, pop0, pop1, h0, h1 in states:
                        for dv in plain_edges[s]:
                            nxt.add((dv, pop0, pop1, h0, h1))
                states = nxt
            for s, pop0, pop1, h0, h1 in states:
                require(
                    not (s == s0 and pop0 in (1, 2) and pop0 == pop1 and (h0 & h1) != 0),
                    f"Level-3 blocker_class FAIL: s0={s0}, pop={pop0}, hit_axes={h0 & h1}",
                )
        if verbose:
            print(f"  [L3] companion blocker_class={bc} check PASS: 0 triples in pop=1 or pop=2")

    # --- Lemma 2.5: Level-3 full-word synchronization DP ---
    for s0 in range(8):
        dp = {(s0, False): {(0, 0, 0)}}
        for t in range(L3):
            nxt = defaultdict(set)
            for (s, m), ks in dp.items():
                b0, b1, b2 = (s >> 2) & 1, (s >> 1) & 1, s & 1
                for a, d, dm in upper_rel:
                    if a != s or (t == L3 - 1 and d != s0):
                        continue
                    dst_set = nxt[(d, m or dm)]
                    for k0, k1, k2 in ks:
                        dst_set.add((k0 + b0, k1 + b1, k2 + b2))
            dp = nxt
        r0, r1, r2 = (s0 >> 2) & 1, (s0 >> 1) & 1, s0 & 1
        for k0, k1, k2 in dp.get((s0, True), set()):
            require(
                not (occ_accepted(r0, k0, L3) and occ_accepted(r1, k1, L3) and occ_accepted(r2, k2, L3)),
                f"Level-3 FULL-WORD FAIL: s0={s0}, occupancies={(k0, k1, k2)} all accepted",
            )
    if verbose:
        print(f"  [L3] full-word synchronization PASS (0 unequal compatible length-{L3} macro triples)")

    # --- Theorem 2.7: Rooted top-level BFS confirmation ---
    seen = {(0, False)}
    q = deque(seen)
    while q:
        s, m = q.popleft()
        for a, b, dm in upper_rel:
            if a == s:
                node = (b, m or dm)
                if node not in seen:
                    seen.add(node)
                    q.append(node)
    require((0, True) not in seen, "Outer Level-3 BFS FAIL: (0, True) reachable from (0, False)")
    if verbose:
        print(f"  [TOP] rooted closed-walk BFS PASS: reachable={sorted(seen)}, (0, True) unreachable")
    return {"compat_triples": compat_count, "top_reachable": sorted(seen)}


def compute_inner_polys(spec: dict):
    """Exact dictionary-based Level-2 weight polynomials (no bit-packing)."""
    cfg = validate_spec_schema(spec)
    atoms, W, L2, sc_mask = cfg["atoms"], cfg["W"], cfg["L2"], cfg["sc_mask"]
    blocks, p2, p3, bc = cfg["blocks"], cfg["p2"], cfg["p3"], cfg["bc"]
    lo_s, hi_s, lo0, hi0 = cfg["lo_s"], cfg["hi_s"], cfg["lo0"], cfg["hi0"]
    full_mask = (1 << W) - 1

    def one_poly(pin=None, only_bc=False, excl_bc=False):
        require(not (only_bc and excl_bc), "invalid blocker filter flags")
        erased = list(p2) + ([(pin[0], pin[1])] if pin is not None else [])
        require(len(set(erased)) == len(erased), "overlapping erased positions")
        er_by_t = defaultdict(int)
        for et, eb in erased:
            er_by_t[et] |= 1 << eb
        n7 = L2 * (W - popcount(sc_mask)) - sum(1 for _, eb in erased if not ((sc_mask >> eb) & 1))
        n1 = L2 * popcount(sc_mask) - sum(1 for _, eb in erased if ((sc_mask >> eb) & 1))
        out_polys = [[defaultdict(int) for _ in range(2)] for _ in range(2)]
        for b_out in (0, 1):
            for c_out in (0, 1):
                for start in (0, 1):
                    dp = {(start, lo0[start], hi0[start], False, 0): {0: 1}}
                    for t in range(L2):
                        rem = full_mask ^ er_by_t[t]
                        trans_t = defaultdict(lambda: defaultdict(int))
                        for idx, (s, d, w, typ) in enumerate(atoms):
                            if t == p2[0][0] and ((w >> p2[0][1]) & 1) != b_out:
                                continue
                            if t == p2[1][0] and ((w >> p2[1][1]) & 1) != (1 - c_out):
                                continue
                            if pin is not None and t == pin[0] and ((w >> pin[1]) & 1) != pin[2]:
                                continue
                            bc_add = 0
                            if bc is not None:
                                if t == p2[0][0] and (typ, (w >> p2[0][1]) & 1) == (bc[0], bc[1]):
                                    bc_add |= 1
                                if t == p2[1][0] and (typ, (w >> p2[1][1]) & 1) == (bc[2], bc[3]):
                                    bc_add |= 2
                            dk7 = popcount(w & rem & ~sc_mask)
                            sc_ord = popcount((~w) & rem & sc_mask)
                            trans_t[(s, d, lo_s[idx], hi_s[idx], typ in blocks, bc_add)][dk7] += 1 << sc_ord
                        nxt = defaultdict(lambda: defaultdict(int))
                        for (s, lo, hi, hblk, bcb), poly in dp.items():
                            for (as_, ad, dl, du, ablk, bc_add), tpoly in trans_t.items():
                                if as_ != s:
                                    continue
                                nhblk = hblk or ablk
                                nbcb = bcb | bc_add
                                nkey = (ad, 0, 0, True, nbcb) if nhblk else (ad, lo + dl, hi + du, False, nbcb)
                                dst = nxt[nkey]
                                for k1, w1 in poly.items():
                                    for k2, w2 in tpoly.items():
                                        dst[k1 + k2] += w1 * w2
                        dp = nxt
                    for (s, lo, hi, hblk, bcb), poly in dp.items():
                        if s != start or not (hblk or (lo > 0 and hi > 0)):
                            continue
                        is_bc = bcb == 3
                        if only_bc and not is_bc:
                            continue
                        if excl_bc and is_bc:
                            continue
                        dst = out_polys[b_out][c_out]
                        for k7, w in poly.items():
                            require(0 <= k7 <= n7, "k7 out of range")
                            dst[k7] += w
        return n7, n1, out_polys

    needed = [None]
    for _, ti, bi in p3:
        for val in (0, 1):
            if (ti, bi, val) not in needed:
                needed.append((ti, bi, val))

    polys_norm = {}
    polys_blk = {}
    for pk in needed:
        if bc is not None:
            polys_norm[pk] = one_poly(pin=pk, excl_bc=True)
            polys_blk[pk] = one_poly(pin=pk, only_bc=True)
        else:
            polys_norm[pk] = one_poly(pin=pk)
            polys_blk[pk] = None

    L3 = cfg["L3"]
    D_plain = 7 * polys_norm[None][0] + polys_norm[None][1]
    D_p0 = 7 * polys_norm[(p3[0][1], p3[0][2], 0)][0] + polys_norm[(p3[0][1], p3[0][2], 0)][1]
    D_p1 = 7 * polys_norm[(p3[1][1], p3[1][2], 0)][0] + polys_norm[(p3[1][1], p3[1][2], 0)][1]
    D_total = (L3 - 2) * D_plain + D_p0 + D_p1
    return D_total, needed, polys_norm, polys_blk


def verify_price_witnesses(z_fr, nr: dict, s_, v_, p_, q_):
    """Exact rational verification of Lu's four eq. (A.1) inequalities (zero floats)."""
    z_fr = require_exact_rational(z_fr, "z_fr")
    s_ = require_exact_rational(s_, "s")
    v_ = require_exact_rational(v_, "v")
    p_ = require_exact_rational(p_, "p")
    q_ = require_exact_rational(q_, "q")
    nr = validate_node_rates(nr)

    require(z_fr > 1, f"Seed z must exceed 1, got {z_fr}")
    require(s_ > 0 and v_ > 0 and p_ > 0 and q_ > 0, "Price witnesses must be strictly positive")
    beta = z_fr / 3
    D_ = 12 + 44 * s_
    Nn = 48 + 2 * D_ * v_
    x_ = (4 + 4 * z_fr) / Nn
    y_ = Fraction(1, 16)
    e183, B183 = nr[183]
    U0 = beta * e183 * (3 * x_ + 180 * y_)
    R0 = beta * B183 / U0

    for b_id, u_val, h_val in [
        (252, Fraction(251, 22), s_**251),
        (641, Fraction(640) / D_, v_**640),
        (144, 137 * x_ + 6 * y_, (p_**137) * (q_**6)),
        (182, 3 * R0 + 178 * y_, (p_**9) * (q_**718) / (U0**3)),
    ]:
        eta, B = nr[b_id]
        require(
            h_val > 0 and h_val * (h_val - beta * eta * u_val) < (beta**2) * eta * B,
            f"Lu eq. (A.1) inequality failed for b={b_id}",
        )
    return Nn * p_, 128 * q_


def certify_prices_exact(z_fr, nr: dict = None):
    """Propose rational witnesses (s, v, p, q) and verify all four Lu eq. (A.1) inequalities exactly."""
    z_fr = require_exact_rational(z_fr, "z_fr")
    nr = validate_node_rates(LU_TABLE2_FLOORS if nr is None else nr)

    def to_dec(f: Fraction) -> Decimal:
        return Decimal(f.numerator) / Decimal(f.denominator)

    beta_d = to_dec(z_fr) / 3

    def H_dec(b_id: int, u_d: Decimal) -> Decimal:
        eta_d, B_d = to_dec(nr[b_id][0]), to_dec(nr[b_id][1])
        a_d = beta_d * eta_d * u_d
        return (a_d + (a_d * a_d + 4 * beta_d * beta_d * eta_d * B_d).sqrt()) / 2

    s_d = (H_dec(252, Decimal(251) / 22).ln() / 251).exp()
    D_d = 12 + 44 * s_d
    v_d = (H_dec(641, Decimal(640) / D_d).ln() / 640).exp()
    N_d = 48 + 2 * D_d * v_d
    x_d = (4 + 4 * to_dec(z_fr)) / N_d
    y_d = Decimal(1) / 16
    e183_d, B183_d = to_dec(nr[183][0]), to_dec(nr[183][1])
    U0_d = beta_d * e183_d * (3 * x_d + 180 * y_d)
    R0_d = beta_d * B183_d / U0_d
    a1 = H_dec(144, 137 * x_d + 6 * y_d).ln()
    a2 = 3 * U0_d.ln() + H_dec(182, 3 * R0_d + 178 * y_d).ln()
    det = 137 * 718 - 6 * 9
    p_d = ((718 * a1 - 6 * a2) / det).exp()
    q_d = ((137 * a2 - 9 * a1) / det).exp()

    def mk_rat(val: Decimal) -> Fraction:
        sc = 10**30
        return Fraction(int(val * (1 - Decimal("1e-24")) * sc), sc)

    s_, v_, p_, q_ = map(mk_rat, (s_d, v_d, p_d, q_d))
    X_fr, Y_fr = verify_price_witnesses(z_fr, nr, s_, v_, p_, q_)
    return X_fr, Y_fr, (s_, v_, p_, q_)


def eval_level3_scaled(L3: int, p3: list, needed: list, polys_norm: dict, polys_blk: dict,
                       X_fr: Fraction, O_fr: Fraction, round_up: bool):
    """Evaluate alpha * K(X_fr, O_fr - 64) with directed rounding (alpha = S^L3 * F_NORM^(-D))."""
    X_fr = require_exact_rational(X_fr, "X_fr")
    O_fr = require_exact_rational(O_fr, "O_fr")

    def eval_inner(entry):
        n7, n1, mat_poly = entry
        dim = 7 * n7 + n1
        if round_up:
            xi = -((-X_fr.numerator * P_INT) // X_fr.denominator)
            oi = -((-O_fr.numerator * P_INT) // O_fr.denominator)
        else:
            xi = (X_fr.numerator * P_INT) // X_fr.denominator
            oi = (O_fr.numerator * P_INT) // O_fr.denominator
        require(xi >= 0 and oi >= 0, "Prices must be nonnegative")

        xp = [1] * (n7 + 1)
        op = [1] * (n7 + 1)
        for i in range(1, n7 + 1):
            xp[i] = xp[i - 1] * xi
            op[i] = op[i - 1] * oi

        mult = S_INT * (F_NORM.denominator**dim)
        den = (P_INT**n7) * (F_NORM.numerator**dim)
        out = [[0, 0], [0, 0]]
        for b in (0, 1):
            for c in (0, 1):
                s = 0
                for k7, coeff in mat_poly[b][c].items():
                    s += coeff * xp[k7] * op[n7 - k7]
                num = s * mult
                out[b][c] = (num + den - 1) // den if round_up else num // den
        return out

    ev_n = {pk: eval_inner(polys_norm[pk]) for pk in needed}
    ev_b = {
        pk: (eval_inner(polys_blk[pk]) if polys_blk[pk] is not None else None)
        for pk in needed
    }
    M = [[0, 0], [0, 0]]
    for B in (0, 1):
        for C in (0, 1):
            stage_pin = {
                p3[0][0]: (p3[0][1], p3[0][2], B),
                p3[1][0]: (p3[1][1], p3[1][2], 1 - C),
            }
            tot = 0
            for root in (0, 1):
                dp = {(root, 0): 1}
                for t in range(L3):
                    pk = stage_pin.get(t, None)
                    mn, mb = ev_n[pk], ev_b[pk]
                    nxt = defaultdict(int)
                    for (s, k), wt in dp.items():
                        for d in (0, 1):
                            if mn[s][d]:
                                nxt[(d, -1 if k < 0 else k + s)] += wt * mn[s][d]
                            if mb is not None and mb[s][d]:
                                nxt[(d, -1)] += wt * mb[s][d]
                    dp = nxt
                for (d, k), wt in dp.items():
                    if d == root and (k < 0 or occ_accepted(root, k, L3)):
                        tot += wt
            M[B][C] = tot
    return M


def verify_spec(
    spec: dict,
    node_rates: dict = None,
    t_tilt: Fraction = Fraction(1000001, 1000000),
    run_bootstrap: bool = True,
    min_target_grid: int = None,
    verbose: bool = True,
) -> dict:
    t_tilt = require_exact_rational(t_tilt, "t_tilt")
    require(t_tilt > 1, f"Tilt parameter t must exceed 1, got {t_tilt}")
    node_rates = validate_node_rates(LU_TABLE2_FLOORS if node_rates is None else node_rates)

    verify_sync(spec, verbose=verbose)
    if verbose:
        print("  [DP] Computing exact inner polynomials (unpacked dict arithmetic)...", flush=True)
    D_total, needed, polys_norm, polys_blk = compute_inner_polys(spec)
    L3 = spec["length"]
    p3 = [tuple(p) for p in spec["ports"]]
    DEN_S = 1 << (S_BITS * L3)
    if verbose:
        print(f"  [DP] Exact physical dimension per macro edge: D = {D_total}", flush=True)

    def perron_floor(M):
        a, b, c, d = M[0][0], M[0][1], M[1][0], M[1][1]
        return (a + d + math.isqrt((a - d) ** 2 + 4 * b * c)) // 2

    def certify_at(X_fr: Fraction, Y_fr: Fraction):
        M_lo = eval_level3_scaled(L3, p3, needed, polys_norm, polys_blk, X_fr, 64 + Y_fr, round_up=False)
        M_hi = eval_level3_scaled(L3, p3, needed, polys_norm, polys_blk, X_fr, 64 + Y_fr, round_up=True)
        require(min(M_lo[0][0], M_lo[0][1], M_lo[1][0], M_lo[1][1]) > 0, "K0 lower bound not strictly positive")
        J_lo = perron_floor(M_lo)
        a, b, c, d = M_lo[0][0], M_lo[0][1], M_lo[1][0], M_lo[1][1]
        require(
            (2 * J_lo <= a + d) or ((J_lo - a) * (J_lo - d) - b * c <= 0),
            "Perron floor invariant failed",
        )

        tail_ratios = []
        for ex, ey in ((-718, 9), (6, -137)):
            Mt = eval_level3_scaled(
                L3, p3, needed, polys_norm, polys_blk,
                X_fr * (t_tilt**ex), 64 + Y_fr * (t_tilt**ey), round_up=True,
            )
            ua, ub, uc, ud = Mt[0][0], Mt[0][1], Mt[1][0], Mt[1][1]
            require(
                J_lo > max(ua, ud) and (J_lo - ua) * (J_lo - ud) > ub * uc,
                f"Tilted spectral dominance FAIL for {(ex, ey)}",
            )
            tail_ratios.append(float(Fraction(perron_floor(Mt) + 1, J_lo)))

        approx = (Decimal(F_NORM.numerator) / Decimal(F_NORM.denominator)) * (
            (Decimal(J_lo).ln() - Decimal(DEN_S).ln()) / D_total
        ).exp()
        k = int(approx * GRID)
        fn_pow = (GRID * F_NORM.numerator) ** D_total
        fd_pow = DEN_S * (F_NORM.denominator**D_total)

        def below(kv: int, Jv: int) -> bool:
            return (kv**D_total) * fd_pow < Jv * fn_pow

        while not below(k, J_lo):
            k -= 1
        while below(k + 1, J_lo):
            k += 1
        J_hi = perron_floor(M_hi) + 1
        k_hi = k
        while below(k_hi, J_hi):
            k_hi += 1
        return k, k_hi, tail_ratios

    # Diagnostic fixed-price pass using truncated LaVerdi L17c3 prices (not self-certified;
    # the unconditional proof below bootstraps from z = 2 via Lu's Table 2 floors).
    k_fix_lo, k_fix_hi, fix_tails = certify_at(
        Fraction("161.638727871922"), Fraction("128.692842657961")
    )
    if verbose:
        print(
            f"  [DIAGNOSTIC fixed LaVerdi-L17c3 prices] spectral root in "
            f"({k_fix_lo/GRID:.12f}, {k_fix_hi/GRID:.12f}], tilted ratios={[round(x, 6) for x in fix_tails]}",
            flush=True,
        )

    res = {"D": D_total, "fixed_lo": k_fix_lo, "fixed_hi": k_fix_hi, "fixed_tails": fix_tails}
    if run_bootstrap:
        z = Fraction(2)
        rounds = []
        for rd in range(16):
            X_fr, Y_fr, _ = certify_prices_exact(z, node_rates)
            k_lo, k_hi, tails = certify_at(X_fr, Y_fr)
            rounds.append((int(z * GRID), k_lo, k_hi, tails))
            if verbose:
                print(
                    f"  [BOOT rd {rd}] {float(z):.12f} -> {k_lo/GRID:.12f} "
                    f"(round_root_hi<={k_hi/GRID:.12f}, tails={[round(x, 6) for x in tails]})",
                    flush=True,
                )
            if Fraction(k_lo, GRID) <= z:
                break
            z = Fraction(k_lo, GRID)
        blo = int(z * GRID)
        if min_target_grid is not None:
            require(
                blo >= min_target_grid,
                f"Advertised target not reached: got {blo} < required {min_target_grid}",
            )
        res["bootstrap_lo"] = blo
        res["bootstrap_tails"] = tails
        res["rounds"] = rounds
    return res


def run_negative_controls(base_spec: dict):
    print("\n=== RUNNING 16 TYPED ADVERSARIAL NEGATIVE CONTROLS ===", flush=True)
    cases = []

    c1 = copy.deepcopy(base_spec)
    c1["inner"]["atoms"][0][2] = 0
    cases.append((
        "C1: all-zero atom mask (L2 sync break)",
        VerificationError, "Level-2 FAIL",
        lambda: verify_spec(c1, run_bootstrap=False, verbose=False),
    ))

    c2 = copy.deepcopy(base_spec)
    c2["inner"]["scores"]["lower_start"] = [3, 3]
    c2["inner"]["scores"]["upper_start"] = [10, 10]
    cases.append((
        "C2: inflated L2 start scores",
        VerificationError, "Level-2 FAIL",
        lambda: verify_spec(c2, run_bootstrap=False, verbose=False),
    ))

    c3 = copy.deepcopy(base_spec)
    c3["blocker_class"] = [1, 0, 1, 1]
    cases.append((
        "C3: invalid blocker_class [1,0,1,1]",
        VerificationError, "Level-3 blocker_class FAIL",
        lambda: verify_spec(c3, run_bootstrap=False, verbose=False),
    ))

    c4 = copy.deepcopy(base_spec)
    c4["blocker_class"] = [0, 0, 0, 0]
    cases.append((
        "C4: invalid blocker_class [0,0,0,0]",
        VerificationError, "Level-3 blocker_class FAIL",
        lambda: verify_spec(c4, run_bootstrap=False, verbose=False),
    ))

    c5 = copy.deepcopy(base_spec)
    c5["ports"][0] = [0, 0, 0]
    cases.append((
        "C5: Level-3 port collides with Level-2 port",
        VerificationError, "collides with Level-2 port",
        lambda: verify_spec(c5, run_bootstrap=False, verbose=False),
    ))

    c6 = copy.deepcopy(base_spec)
    c6["inner"]["atoms"][1][2] = c6["inner"]["atoms"][0][2]
    cases.append((
        "C6: duplicate atom mask (breaks injectivity)",
        VerificationError, "duplicate atom mask",
        lambda: verify_spec(c6, run_bootstrap=False, verbose=False),
    ))

    cases.append((
        "C7: invalid tilt parameter t = 1",
        VerificationError, "Tilt parameter t must exceed 1",
        lambda: verify_spec(base_spec, t_tilt=Fraction(1), run_bootstrap=False, verbose=False),
    ))

    c8 = copy.deepcopy(base_spec)
    c8["inner"]["blocking"] = [0]
    cases.append((
        "C8: non-blocking atom type 0 marked as blocking",
        VerificationError, "Level-2 FAIL",
        lambda: verify_spec(c8, run_bootstrap=False, verbose=False),
    ))

    c9 = copy.deepcopy(base_spec)
    c9["ports"] = [[0.5, 23, 0], [2.5, 23, 0]]
    cases.append((
        "C9: fractional macro port times (regression test)",
        TypeError, "strict int",
        lambda: verify_spec(c9, run_bootstrap=False, verbose=False),
    ))

    c10 = copy.deepcopy(base_spec)
    c10["inner"]["ports"] = [[0.5, 0], [15.5, 0]]
    cases.append((
        "C10: fractional inner port times (regression test)",
        TypeError, "strict int",
        lambda: verify_spec(c10, run_bootstrap=False, verbose=False),
    ))

    c11 = copy.deepcopy(base_spec)
    c11["inner"]["scores"]["lower"][0] = True
    cases.append((
        "C11: boolean value in score array (regression test)",
        TypeError, "strict int",
        lambda: verify_spec(c11, run_bootstrap=False, verbose=False),
    ))

    def bad_price_witness():
        _, _, (s_, v_, p_, q_) = certify_prices_exact(Fraction(2), LU_TABLE2_FLOORS)
        verify_price_witnesses(Fraction(2), LU_TABLE2_FLOORS, s_, v_, p_ * Fraction(1001, 1000), q_)

    cases.append((
        "C12: inflated price witness violates Lu eq. (A.1)",
        VerificationError, "Lu eq. (A.1) inequality failed",
        bad_price_witness,
    ))

    c13 = copy.deepcopy(base_spec)
    del c13["blocker_class"]
    cases.append((
        "C13: omitted blocker_class fails headline target 2.229671139787",
        VerificationError, "Advertised target not reached",
        lambda: verify_spec(c13, run_bootstrap=True, min_target_grid=HEADLINE_TARGET_GRID, verbose=False),
    ))

    # C14 & C15: exact-rational regression controls (integer z=2 must stay exact Fraction, never float!)
    cases.append((
        "C14: integer z=2 boundary witness for b=144 stays exact (regression test)",
        VerificationError, "Lu eq. (A.1) inequality failed for b=144",
        lambda: verify_price_witnesses(
            2, LU_TABLE2_FLOORS, Fraction(1), Fraction(1), Fraction("1.005922873022460034283"), Fraction(1)
        ),
    ))

    cases.append((
        "C15: integer z=2 boundary witness for b=182 stays exact (regression test)",
        VerificationError, "Lu eq. (A.1) inequality failed for b=182",
        lambda: verify_price_witnesses(
            2, LU_TABLE2_FLOORS, Fraction(1), Fraction(1), Fraction(1), Fraction("1.004885809520416793998")
        ),
    ))

    # C16: unproved inflated replacement rates above Lu Table 2 floors must be rejected
    inflated_rates = {b: (Fraction(1), Fraction(1)) for b in LU_TABLE2_FLOORS}
    cases.append((
        "C16: unproved replacement rates above Table 2 floors rejected (regression test)",
        VerificationError, "Table2 floor",
        lambda: verify_spec(base_spec, node_rates=inflated_rates, run_bootstrap=False, verbose=False),
    ))

    for label, exp_exc, exp_sub, fn in cases:
        try:
            fn()
        except exp_exc as e:
            if exp_sub not in str(e):
                raise RuntimeError(
                    f"NEGATIVE CONTROL WRONG REASON for {label}: expected {exp_sub!r} in {str(e)!r}"
                ) from e
            print(f"  [REJECTED OK] {label} -> {type(e).__name__}: {e}", flush=True)
        except Exception as e:
            raise RuntimeError(
                f"NEGATIVE CONTROL WRONG EXCEPTION for {label}: expected {exp_exc.__name__}, got {type(e).__name__}: {e}"
            ) from e
        else:
            raise RuntimeError(f"NEGATIVE CONTROL FAILED (ACCEPTED): {label}")
    print("=== ALL 16 NEGATIVE CONTROLS REJECTED WITH EXPECTED REASONS ===", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Certificate verification refuses Python optimized mode (-O / PYTHONOPTIMIZE)")
    ap = argparse.ArgumentParser(description="Standalone exact verifier for the W3A cap-set lower bound.")
    ap.add_argument(
        "spec", nargs="?", type=Path,
        default=Path(__file__).resolve().parents[1] / "cert" / "w3a_spec.json",
    )
    ap.add_argument("--fixed-only", action="store_true", help="Diagnostic fixed-price check only (skips bootstrap).")
    ap.add_argument("--controls", action="store_true", help="Run all 16 typed adversarial negative controls.")
    ap.add_argument("--allow-custom-spec", action="store_true", help="Skip SHA-256 pin and headline target check.")
    args = ap.parse_args()

    raw_bytes = args.spec.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    print(f"=== PRIMARY STANDALONE VERIFICATION OF {args.spec.name} ===", flush=True)
    print(f"  SHA-256: {digest}", flush=True)
    if not args.allow_custom_spec:
        require(
            digest == EXPECTED_SPEC_SHA256,
            f"Certificate SHA-256 mismatch: got {digest}, expected {EXPECTED_SPEC_SHA256} (use --allow-custom-spec for custom files)",
        )

    spec = load_json_strict(raw_bytes.decode("utf-8"))
    target = None if (args.fixed_only or args.allow_custom_spec) else HEADLINE_TARGET_GRID
    res = verify_spec(spec, run_bootstrap=not args.fixed_only, min_target_grid=target, verbose=True)

    if args.controls:
        run_negative_controls(spec)

    if not args.fixed_only:
        blo = res["bootstrap_lo"]
        banner = "CUSTOM SPEC PASS" if args.allow_custom_spec else "PASS"
        print(
            f"\n{banner} Lambda > {blo // GRID}.{blo % GRID:012d} from z=2 "
            f"(Table 2 floors only, D={res['D']}, all requested checks passed)",
            flush=True,
        )


if __name__ == "__main__":
    main()
