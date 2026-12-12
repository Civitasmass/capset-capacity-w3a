#!/usr/bin/env python3
"""
End-to-end explicit physical color-bitstring brute-force tests on five small
3-level sub-instances of cert/w3a_spec.json (L in {3, 4}, J in {2, 3},
top-level rooted walk lengths n = 1 and n = 2).

Scope: verifies physical color-bitstring synchronization, strict walk->bitstring
injectivity, exact multivariate macro polynomial coefficients, and production
outward-rounding enclosures (these test color-bitstring synchronization and
transfer-matrix weights, not filled ternary cap sets in F_3^D).
"""
import copy
import json
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Small-instance verification refuses Python optimized mode (-O / PYTHONOPTIMIZE)")

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "checkers"))
import verify_w3a as verifier  # noqa: E402


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def bits_to_int(bits: tuple) -> int:
    v = 0
    for i, b in enumerate(bits):
        if b:
            v |= 1 << i
    return v


def local_occ_accepted(root: int, k: int, J: int) -> bool:
    """Independent local occupancy predicate (does not call verifier.occ_accepted)."""
    lo_ok = (3 * k > J) or (3 * k == J and root == 0)
    hi_ok = (3 * k < 2 * J) or (3 * k == 2 * J and root == 1)
    return lo_ok and hi_ok


def count_unequal_compat_triples(bit_ints: list) -> int:
    """Exhaustive check over ALL ordered triples (i, j, k) including repetitions."""
    bad = 0
    n = len(bit_ints)
    for i in range(n):
        a = bit_ints[i]
        for j in range(n):
            b = bit_ints[j]
            ab = a & b
            axb = a ^ b
            for k in range(n):
                if i == j == k:
                    continue
                c = bit_ints[k]
                if ((ab & ~c) | (axb & c)) == 0:
                    bad += 1
    return bad


def count_n2_compat_triples_exact(macros: list) -> tuple:
    """
    Exact count of ALL compatible ordered triples of n=2 rooted closed macro walks
    (B3(e0)=0, C3(e0)=B3(e1), C3(e1)=0), factored exactly by the intermediate
    macro-state triple (m0, m1, m2) in {0,1}^3!
    Since two macro steps occupy disjoint physical bit blocks, a triple of n=2
    walks is compatible iff BOTH step 0 and step 1 are compatible independently.
    """
    by_bc = {(b, c): [] for b in (0, 1) for c in (0, 1)}
    for idx, E in enumerate(macros):
        by_bc[(E["B3"], E["C3"])].append((idx, bits_to_int(E["phys_bits"])))

    # Precompute compatible triple counts for step 0: (0,0,0) -> (m0,m1,m2)
    # and step 1: (m0,m1,m2) -> (0,0,0), with zero approximation!
    total_compat = 0
    total_walks = len(by_bc[(0, 0)]) ** 2 + len(by_bc[(0, 1)]) * len(by_bc[(1, 0)])
    for m0, m1, m2 in product((0, 1), repeat=3):
        L0 = [by_bc[(0, m0)], by_bc[(0, m1)], by_bc[(0, m2)]]
        L1 = [by_bc[(m0, 0)], by_bc[(m1, 0)], by_bc[(m2, 0)]]
        c0 = 0
        for _, a in L0[0]:
            for _, b in L0[1]:
                ab = a & b
                axb = a ^ b
                for _, c in L0[2]:
                    if ((ab & ~c) | (axb & c)) == 0:
                        c0 += 1
        if c0 == 0:
            continue
        c1 = 0
        for _, a in L1[0]:
            for _, b in L1[1]:
                ab = a & b
                axb = a ^ b
                for _, c in L1[2]:
                    if ((ab & ~c) | (axb & c)) == 0:
                        c1 += 1
        total_compat += c0 * c1
    # Every diagonal triple (W, W, W) is compatible; unequal compatible count = total_compat - total_walks
    return total_walks, total_compat, total_compat - total_walks


def materialize_modules(spec: dict):
    inner = spec["inner"]
    atoms = [tuple(a) for a in inner["atoms"]]
    W = inner["atom_width"]
    L = inner["length"]
    blk = set(inner["blocking"])
    lo_s = inner["scores"]["lower"]
    hi_s = inner["scores"]["upper"]
    lo0 = inner["scores"]["lower_start"]
    hi0 = inner["scores"]["upper_start"]
    (p0t, p0b), (p1t, p1b) = inner["ports"]
    bc = tuple(spec["blocker_class"]) if "blocker_class" in spec else None

    modules = []
    for seq in product(range(len(atoms)), repeat=L):
        if any(atoms[seq[t]][1] != atoms[seq[(t + 1) % L]][0] for t in range(L)):
            continue
        r0 = atoms[seq[0]][0]
        has_blk = any(atoms[idx][3] in blk for idx in seq)
        lo_val = lo0[r0] + sum(lo_s[idx] for idx in seq)
        hi_val = hi0[r0] + sum(hi_s[idx] for idx in seq)
        if not (has_blk or (lo_val > 0 and hi_val > 0)):
            continue
        b2 = (atoms[seq[p0t]][2] >> p0b) & 1
        c2 = 1 - ((atoms[seq[p1t]][2] >> p1b) & 1)
        full_bits = tuple((atoms[seq[t]][2] >> j) & 1 for t in range(L) for j in range(W))
        ret_bits = tuple(
            (atoms[seq[t]][2] >> j) & 1
            for t in range(L)
            for j in range(W)
            if (t, j) not in ((p0t, p0b), (p1t, p1b))
        )
        is_bc = False
        if bc is not None:
            is_bc = (
                atoms[seq[p0t]][3] == bc[0]
                and ((atoms[seq[p0t]][2] >> p0b) & 1) == bc[1]
                and atoms[seq[p1t]][3] == bc[2]
                and ((atoms[seq[p1t]][2] >> p1b) & 1) == bc[3]
            )
        modules.append(
            {"seq": seq, "b2": b2, "c2": c2, "full_bits": full_bits, "ret_bits": ret_bits, "is_bc": is_bc}
        )
    return modules


def materialize_macros(spec: dict, modules: list):
    inner = spec["inner"]
    atoms = [tuple(a) for a in inner["atoms"]]
    W = inner["atom_width"]
    L = inner["length"]
    sc_mask = inner["atom_scalar_mask"]
    q1 = {tuple(p) for p in inner["ports"]}
    J = spec["length"]
    (m0, t0, b0), (m1, t1, b1) = [tuple(p) for p in spec["ports"]]
    q2 = {(m0, t0, b0), (m1, t1, b1)}

    macros = []
    for mseq in product(range(len(modules)), repeat=J):
        if any(modules[mseq[r]]["c2"] != modules[mseq[(r + 1) % J]]["b2"] for r in range(J)):
            continue
        r2 = modules[mseq[0]]["b2"]
        k_occ = sum(modules[mseq[r]]["b2"] for r in range(J))
        has_bc = any(modules[mseq[r]]["is_bc"] for r in range(J))
        if not (has_bc or local_occ_accepted(r2, k_occ, J)):
            continue
        B3 = (atoms[modules[mseq[m0]]["seq"][t0]][2] >> b0) & 1
        C3 = 1 - ((atoms[modules[mseq[m1]]["seq"][t1]][2] >> b1) & 1)
        mod_ret_bits = tuple(bit for r in range(J) for bit in modules[mseq[r]]["ret_bits"])
        phys_bits = []
        phys_is_scalar = []
        for r in range(J):
            seq = modules[mseq[r]]["seq"]
            for t in range(L):
                mask = atoms[seq[t]][2]
                for j in range(W):
                    if (t, j) in q1 or (r, t, j) in q2:
                        continue
                    phys_bits.append((mask >> j) & 1)
                    phys_is_scalar.append((sc_mask >> j) & 1)
        phys_bits = tuple(phys_bits)
        m7 = sum(1 for bit, sc in zip(phys_bits, phys_is_scalar) if not sc and bit == 1)
        o7 = sum(1 for bit, sc in zip(phys_bits, phys_is_scalar) if not sc and bit == 0)
        m1_cnt = sum(1 for bit, sc in zip(phys_bits, phys_is_scalar) if sc and bit == 1)
        o1 = sum(1 for bit, sc in zip(phys_bits, phys_is_scalar) if sc and bit == 0)
        macros.append(
            {
                "mseq": mseq, "B3": B3, "C3": C3, "mod_ret_bits": mod_ret_bits,
                "phys_bits": phys_bits, "m7": m7, "o7": o7, "m1": m1_cnt, "o1": o1,
                "dim": 7 * (m7 + o7) + (m1_cnt + o1),
            }
        )
    return macros


def macro_polys_from_verifier(spec: dict):
    """Compose verifier.compute_inner_polys into exact macro polynomial dicts K_poly[B][C][m7]."""
    D_total, needed, polys_norm, polys_blk = verifier.compute_inner_polys(spec)
    L3 = spec["length"]
    p3 = [tuple(p) for p in spec["ports"]]

    def mul_poly(p1: dict, p2: dict) -> dict:
        out = defaultdict(int)
        for k1, v1 in p1.items():
            for k2, v2 in p2.items():
                out[k1 + k2] += v1 * v2
        return out

    K_poly = [[defaultdict(int) for _ in range(2)] for _ in range(2)]
    for B in (0, 1):
        for C in (0, 1):
            sp = {p3[0][0]: (p3[0][1], p3[0][2], B), p3[1][0]: (p3[1][1], p3[1][2], 1 - C)}
            for root in (0, 1):
                dp = {(root, 0): {0: 1}}
                for t in range(L3):
                    pk = sp.get(t, None)
                    mn = polys_norm[pk][2]
                    mb = polys_blk[pk][2] if polys_blk[pk] is not None else None
                    nxt = defaultdict(lambda: defaultdict(int))
                    for (s, k), poly in dp.items():
                        for d in (0, 1):
                            if mn[s][d]:
                                dst = nxt[(d, -1 if k < 0 else k + s)]
                                for k1, v1 in poly.items():
                                    for k2, v2 in mn[s][d].items():
                                        dst[k1 + k2] += v1 * v2
                            if mb is not None and mb[s][d]:
                                dst = nxt[(d, -1)]
                                for k1, v1 in poly.items():
                                    for k2, v2 in mb[s][d].items():
                                        dst[k1 + k2] += v1 * v2
                    dp = nxt
                for (d, k), poly in dp.items():
                    if d == root and (k < 0 or local_occ_accepted(root, k, L3)):
                        for m7, coeff in poly.items():
                            if coeff:
                                K_poly[B][C][m7] += coeff
    return D_total, needed, polys_norm, polys_blk, K_poly


def test_valid_small_instance(name: str, spec: dict):
    print(f"\n--- Testing VALID small instance: {name} ---", flush=True)
    verifier.verify_sync(spec, verbose=False)
    modules = materialize_modules(spec)
    macros = materialize_macros(spec, modules)
    must(len(modules) > 0 and len(macros) > 0, "Empty small instance")
    K_cnt = [[0, 0], [0, 0]]
    for E in macros:
        K_cnt[E["B3"]][E["C3"]] += 1
    print(
        f"  Materialized: {len(modules)} L2 modules ({sum(m['is_bc'] for m in modules)} in blocker_class), "
        f"{len(macros)} L3 macro edges, K_cnt={K_cnt}, dim D={macros[0]['dim']}"
    )

    # 1. Exhaustive L2 brute-force triple check
    l2_bad = count_unequal_compat_triples([bits_to_int(m["full_bits"]) for m in modules])
    must(l2_bad == 0, f"L2 brute-force found {l2_bad} unequal compatible triples")
    print(f"  [L2] brute-force PASS: 0 unequal compatible among {len(modules)**3} triples")

    # 2. Exhaustive L3 brute-force triple check
    l3_bad = count_unequal_compat_triples([bits_to_int(e["mod_ret_bits"]) for e in macros])
    must(l3_bad == 0, f"L3 brute-force found {l3_bad} unequal compatible triples")
    print(f"  [L3] brute-force PASS: 0 unequal compatible among {len(macros)**3} triples")

    # 3. Exhaustive TOP n=1 direct triple check & injectivity
    walks1 = [E for E in macros if E["B3"] == 0 and E["C3"] == 0]
    must(len({E["phys_bits"] for E in walks1}) == len(walks1), "TOP n=1 not injective")
    top1_bad = count_unequal_compat_triples([bits_to_int(E["phys_bits"]) for E in walks1])
    must(top1_bad == 0, f"TOP n=1 found {top1_bad} unequal compatible triples")
    print(f"  [TOP n=1] brute-force PASS: {len(walks1)} walks, 100% injective, 0 unequal among {len(walks1)**3} triples")

    # 4. Exhaustive TOP n=2 injectivity AND exact factored compatible-triple count (covers ALL cases!)
    walks2_phys = set()
    walks2_cnt = 0
    for e0 in macros:
        if e0["B3"] != 0:
            continue
        for e1 in macros:
            if e0["C3"] == e1["B3"] and e1["C3"] == 0:
                walks2_cnt += 1
                walks2_phys.add(e0["phys_bits"] + e1["phys_bits"])
    must(len(walks2_phys) == walks2_cnt, f"TOP n=2 not injective: {walks2_cnt} vs {len(walks2_phys)}")
    w2_n, w2_compat, w2_unequal = count_n2_compat_triples_exact(macros)
    must(w2_n == walks2_cnt and w2_unequal == 0, f"TOP n=2 unequal compatible triples: {w2_unequal}")
    print(
        f"  [TOP n=2] EXACT factored triple check PASS: {w2_n} walks, 100% injective, "
        f"compatible triples = {w2_compat} (0 unequal among {w2_n**3})"
    )

    # 5. Exact polynomial coefficient equality (for EVERY m7 power and EVERY (B, C)!)
    D_dp, needed, polys_norm, polys_blk, K_poly_dp = macro_polys_from_verifier(spec)
    must(D_dp == macros[0]["dim"], f"Dim mismatch: {D_dp} vs {macros[0]['dim']}")
    K_poly_bf = [[defaultdict(int) for _ in range(2)] for _ in range(2)]
    n7_macro = macros[0]["m7"] + macros[0]["o7"]
    for E in macros:
        must(E["m7"] + E["o7"] == n7_macro, "Non-constant 7D slot count")
        K_poly_bf[E["B3"]][E["C3"]][E["m7"]] += 1 << E["o1"]
    nonzero_coeffs = 0
    for B in (0, 1):
        for C in (0, 1):
            must(dict(K_poly_bf[B][C]) == dict(K_poly_dp[B][C]), f"Polynomial coeff mismatch at {(B, C)}")
            nonzero_coeffs += len(K_poly_bf[B][C])
    print(f"  [POLY] EXACT coefficient equality PASS across all {nonzero_coeffs} nonzero macro monomials!")

    # 6. Verify actual production directed-rounding enclosure (eval_level3_scaled) brackets exact matrix!
    L3 = spec["length"]
    p3 = [tuple(p) for p in spec["ports"]]
    alpha = (Fraction(verifier.S_INT) ** L3) / (verifier.F_NORM ** D_dp)
    for X_fr, Y_fr in ((Fraction(7), Fraction(13)), (Fraction("161.638727871922"), Fraction("128.692842657961"))):
        M_lo = verifier.eval_level3_scaled(L3, p3, needed, polys_norm, polys_blk, X_fr, 64 + Y_fr, round_up=False)
        M_hi = verifier.eval_level3_scaled(L3, p3, needed, polys_norm, polys_blk, X_fr, 64 + Y_fr, round_up=True)
        for B in (0, 1):
            for C in (0, 1):
                exact_val = sum(
                    Fraction(coeff) * (X_fr**m7) * ((64 + Y_fr) ** (n7_macro - m7))
                    for m7, coeff in K_poly_bf[B][C].items()
                )
                scaled_exact = alpha * exact_val
                must(
                    Fraction(M_lo[B][C]) <= scaled_exact <= Fraction(M_hi[B][C]),
                    f"Production rounding enclosure violated at {(B, C)} for ({X_fr}, {Y_fr})",
                )
    print("  [ROUNDING] Production eval_level3_scaled lower/upper enclosures bracket exact brute-force matrix!")
    return len(modules), len(macros)


def test_multicompanion_j4(spec_j4: dict):
    """Multi-companion regression case (L=4, J=4): verifies single- and double-companion macro edges."""
    print("\n--- Testing MULTI-COMPANION regression instance: Case 3c (L=4, J=4) ---", flush=True)
    verifier.verify_sync(spec_j4, verbose=False)
    modules = materialize_modules(spec_j4)
    macros = materialize_macros(spec_j4, modules)
    bc_hist = defaultdict(int)
    for E in macros:
        bc_hist[sum(1 for idx in E["mseq"] if modules[idx]["is_bc"])] += 1
    print(f"  Materialized: {len(modules)} L2 modules, {len(macros)} L3 macro edges; companion-hit counts={dict(sorted(bc_hist.items()))}")
    must(bc_hist[1] == 1296 and bc_hist[2] == 288, f"Unexpected multi-companion counts: {dict(bc_hist)}")

    D_dp, needed, polys_norm, polys_blk, K_poly_dp = macro_polys_from_verifier(spec_j4)
    must(D_dp == macros[0]["dim"], f"Dim mismatch: {D_dp} vs {macros[0]['dim']}")
    K_poly_bf = [[defaultdict(int) for _ in range(2)] for _ in range(2)]
    for E in macros:
        K_poly_bf[E["B3"]][E["C3"]][E["m7"]] += 1 << E["o1"]
    nonzero = 0
    for B in (0, 1):
        for C in (0, 1):
            must(dict(K_poly_bf[B][C]) == dict(K_poly_dp[B][C]), f"J=4 poly mismatch at {(B, C)}")
            nonzero += len(K_poly_bf[B][C])
    print(f"  [POLY] EXACT coefficient equality PASS across all {nonzero} nonzero J=4 macro monomials (1-hit=1296, 2-hit=288)!")


def test_negative_small_instance(name: str, spec: dict, expected_sub: str):
    print(f"\n--- Testing NEGATIVE (corrupted) small instance: {name} ---", flush=True)
    rejected = False
    try:
        verifier.verify_sync(spec, verbose=False)
    except verifier.VerificationError as e:
        must(expected_sub in str(e), f"Unexpected rejection message: {e}")
        rejected = True
        print(f"  Verifier REJECTED as expected: {type(e).__name__}: {e}")
    must(rejected, f"Negative small instance {name} was NOT rejected!")

    modules = materialize_modules(spec)
    macros = materialize_macros(spec, modules)
    walks1 = [E for E in macros if E["B3"] == 0 and E["C3"] == 0]
    l2_bad = count_unequal_compat_triples([bits_to_int(m["full_bits"]) for m in modules])
    l3_bad = count_unequal_compat_triples([bits_to_int(e["mod_ret_bits"]) for e in macros])
    top_bad = count_unequal_compat_triples([bits_to_int(e["phys_bits"]) for e in walks1])
    print(f"  Brute-force physical color-bitstring counterexamples: L2={l2_bad}, L3={l3_bad}, TOP(n=1)={top_bad}")
    must((l2_bad > 0) or (l3_bad > 0) or (top_bad > 0), "Expected real physical counterexample!")


def main():
    if not __debug__:
        raise RuntimeError("Small-instance verification refuses Python optimized mode (-O / PYTHONOPTIMIZE)")
    full_spec = json.loads((ROOT / "cert" / "w3a_spec.json").read_text())
    all_atoms = full_spec["inner"]["atoms"]
    full_lo = full_spec["inner"]["scores"]["lower"]
    full_hi = full_spec["inner"]["scores"]["upper"]

    def make_subspec(indices, L, J, p2, p3, blocker_class=(1, 0, 1, 0)):
        spec = {
            "states": 2,
            "root": 0,
            "inner": {
                "states": 2,
                "root": 0,
                "length": L,
                "atom_width": 6,
                "atom_scalar_mask": 32,
                "atoms": [all_atoms[i] for i in indices],
                "blocking": [3] if any(all_atoms[i][3] == 3 for i in indices) else [],
                "ports": p2,
                "scores": {
                    "lower": [full_lo[i] for i in indices],
                    "upper": [full_hi[i] for i in indices],
                    "lower_start": list(full_spec["inner"]["scores"]["lower_start"]),
                    "upper_start": list(full_spec["inner"]["scores"]["upper_start"]),
                },
            },
            "length": J,
            "ports": p3,
            "rule": "occupancy_with_start_ties",
        }
        if blocker_class is not None:
            spec["blocker_class"] = list(blocker_class)
        return spec

    spec1 = make_subspec([0, 2, 15, 18, 21], L=3, J=2, p2=[[0, 0], [1, 0]], p3=[[0, 2, 0], [1, 2, 0]])
    spec2 = make_subspec([0, 2, 15, 18, 21], L=3, J=3, p2=[[0, 0], [1, 0]], p3=[[0, 2, 0], [2, 2, 0]])
    spec3_bc = make_subspec([0, 9, 15, 16], L=4, J=3, p2=[[0, 0], [1, 0]], p3=[[0, 2, 0], [2, 2, 0]], blocker_class=(1, 0, 1, 0))
    spec3_no = make_subspec([0, 9, 15, 16], L=4, J=3, p2=[[0, 0], [1, 0]], p3=[[0, 2, 0], [2, 2, 0]], blocker_class=None)
    spec3_j4 = make_subspec([0, 9, 15, 16], L=4, J=4, p2=[[0, 0], [1, 0]], p3=[[0, 2, 0], [2, 2, 0]], blocker_class=(1, 0, 1, 0))
    spec4 = make_subspec([0, 9, 15, 18, 22], L=4, J=2, p2=[[0, 0], [2, 0]], p3=[[0, 3, 0], [1, 3, 0]])

    test_valid_small_instance("Case 1 (active L2 score exclusion, L=3, J=2)", spec1)
    test_valid_small_instance("Case 2 (active L2 score exclusion, L=3, J=3 start-ties)", spec2)
    _, m_bc = test_valid_small_instance("Case 3a (L=4, J=3, ACTIVE companion blocker_class [1,0,1,0])", spec3_bc)
    _, m_no = test_valid_small_instance("Case 3b (L=4, J=3, SAME atoms WITHOUT blocker_class)", spec3_no)
    must(m_bc > m_no, f"Expected blocker_class to add macro edges ({m_bc} vs {m_no})")
    print(f"\n  CONFIRMED ACTIVE blocker_class: +{m_bc - m_no} extra macro edges ({m_no} -> {m_bc}), all synchronized & polynomial-matched!")
    test_multicompanion_j4(spec3_j4)
    test_valid_small_instance("Case 4 (L=4, J=2, non-adjacent ports)", spec4)

    neg1 = copy.deepcopy(spec1)
    neg1["inner"]["scores"]["lower_start"] = [10000, 10000]
    neg1["inner"]["scores"]["upper_start"] = [1000, 1000]
    test_negative_small_instance("Neg 1 (inflated L2 scores -> (0,2,21) triple slips through)", neg1, "Level-2 FAIL")

    neg2 = make_subspec([0, 1, 10, 13, 16, 20], L=3, J=2, p2=[[0, 0], [1, 0]], p3=[[0, 2, 0], [1, 2, 0]], blocker_class=(0, 1, 0, 0))
    test_negative_small_instance("Neg 2 (invalid blocker_class [0,1,0,0] -> explicit L3 counterexample)", neg2, "Level-3 blocker_class FAIL")

    print("\nALL SMALL-INSTANCE COLOR-BITSTRING BRUTE-FORCE & POLYNOMIAL TESTS PASSED!", flush=True)


if __name__ == "__main__":
    main()
