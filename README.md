# Cap set capacity: $\Lambda > 2.229671139787$

Let $r_3(d)$ be the largest cap set in $\mathbb{F}_3^d$ and $\Lambda = \lim_{d\to\infty} r_3(d)^{1/d}$ (`teorth/optimizationproblems`, constant `4a`).

This repository contains the proof (`PROOF.md`), specification (`cert/w3a_spec.json`), two standalone Python 3.9+ exact verifiers (`checkers/verify_w3a.py`, `checkers/verify_w3a_alt.py`), 16 typed negative controls, and small-instance color-bitstring brute-force tests (`tests/small_instance_bruteforce.py`) certifying

$$\Lambda > 2.229671139787$$

from $z = 2$ ($9^{1/3} > 2$) using only the five printed pairs of $12$-decimal rate floors in Table 2 of ZeHua Lu ([arXiv:2611.30110v1](https://arxiv.org/abs/2611.30110v1)).

Prior bounds on `constants/4a`:
- `2.2296496059*` — Jack Linge (`[Lin2026]`, [9e6632a](https://github.com/Jacklinge12/capset-capacity-bound/tree/9e6632aea4ba76622e99885651350e9079aebe4c))
- `2.2296357841*` — Alexander LaVerdi (`[LaV2026]`, [aa3817c](https://github.com/alexanderlvdi/capset-lower-bound-/tree/aa3817c))
- `2.229206468135...` — ZeHua Lu (`[L2026]`, [arXiv:2611.30110v1](https://arxiv.org/abs/2611.30110v1))

Gain over `[Lin2026]`: `+0.000021533887` ($+2.15 \times 10^{-5}$).

## Credit and method

The two-color slot gluing framework, port-state conservation, seven-dimensional alphabets $(U, M)$, fixed-sum grouped nodes, and tilted transfer-matrix method are ZeHua Lu's (`arXiv:2611.30110v1`). The $372$-row $14$-point family and variable walk lengths are Alexander LaVerdi's (`[LaV2026]`), and its explicit factorization into a $27$-set, $8$-bit DEGKM gadget is Jack Linge's (`[Lin2026]`). The $27$-atom $8$-bit gadget in `cert/w3a_spec.json` (`s + 2(1-d) + 4w`) is isomorphic to Linge's $27$ rows via $120$ coordinate permutations (e.g., `(1,0,2,3,5,7,6,4)`, preserving the scalar role and exchanging the two raw port coordinates), and gluing two copies reproduces LaVerdi's $372$-row family exactly. We do not claim priority for the $27$-set factorization or $8$-bit gadget steps.

What changes here is a three-level nested cyclic-port construction: closed walks of $L = 31$ atoms with linear integer scores and erased module ports $Q_1 = \{(0,0),(15,0)\}$ ($1{,}102$ dims/module), closed into $J = 32$ macro edges with companion-blocker class `(1,0,1,0)` and erased macro ports $Q_2 = \{(0,23,0),(2,23,0)\}$ ($D = 35{,}250$ dims/edge: $4{,}894$ seven-dimensional slots and $992$ scalars), composed as flat closed walks rooted at macro state $0$. Rooting at state $0$ eliminates single-slot recursive embedding and scalar deletion (`PROOF.md`, Theorems 2.7 and 3.1).

Search, implementation, proof drafting, and internal checks were carried out with AI assistance (OpenAI Codex, Anthropic Claude, Google Antigravity) under the direction and review of Jing Qian (`Civitasmass`). Pending independent public replay, the bound carries an asterisk (`*`).

## Verification

Python 3.9+ standard library only, no network:

```bash
shasum -a 256 -c SHA256SUMS
python3 -B checkers/verify_w3a.py --controls
python3 -B checkers/verify_w3a_alt.py
python3 -B tests/small_instance_bruteforce.py
```

Both verifiers and the brute-force suite refuse `-O` / `PYTHONOPTIMIZE` and use explicit exceptions instead of `assert`. Recorded runs are in `logs/`.

## Bootstrap from $z = 2$ (Table 2 floors)

| Round | Input $z$ | Certified lower bound | Round spectral root upper bracket | Tilted ratios |
|---:|---:|---:|---:|---|
| 0 | `2.000000000000` | `2.229329838184` | `2.229329838185` | `0.136599`, `0.838891` |
| 1 | `2.229329838184` | `2.229670656507` | `2.229670656508` | `0.136491`, `0.838948` |
| 2 | `2.229670656507` | `2.229671139102` | `2.229671139103` | `0.136491`, `0.838948` |
| 3 | `2.229671139102` | `2.229671139786` | `2.229671139787` | `0.136491`, `0.838948` |
| 4 | `2.229671139786` | `2.229671139787` | `2.229671139788` | `0.136491`, `0.838948` |
| 5 | `2.229671139787` | `2.229671139787` | `2.229671139788` | `0.136491`, `0.838948` |

Checksums:
- `cert/w3a_spec.json` SHA-256 (both verifiers): `474ea16dac2c7f47cf8c2fd0509686bc424685630cecdeb3993280f17890757b`
- Physical dimension per macro edge (derived by both verifiers): `D = 35250` (`4894` 7D slots + `992` scalars)
- Admitted Level-2 modules, unpinned (`verify_w3a_alt.py`): `203118286312432177125046715189632905`
- Companion-blocker `(1,0,1,0)` modules, unpinned (`verify_w3a_alt.py`): `410795799706858365269318560164150`
- Unweighted macro cardinality matrix mod `10^9 + 7` (`verify_w3a_alt.py`): `[[386404775, 434050122], [616025615, 386404775]]`

## Scope

Checked here: strict integer JSON schema and SHA-256 pin; Level-2 full-word synchronization (single-pass max-score DP and 64-case `(S, F)` DP); Level-3 companion-blocker exclusion (stepwise reachability and Boolean powers $R^{14}, R^{15}$); Level-3 occupancy ($11 \le k \le 21$) and rooted top-level BFS; two independent module polynomial DPs and outward-rounded integer spectral isolation at $(S=2^{200}, f=222967/100000)$ and $(S=10^{48}, f=223/100)$; exact rational verification of Lu's eq. (A.1) from $z=2$; 16 typed negative controls; and six small-instance physical color-bitstring brute-force tests (including a $J=4$ multi-companion case).

Imported from Lu (`arXiv:2611.30110v1`) without re-proof: Proposition 2.3(1), Section 5.1 / Appendix B (alphabets $U, M$), Lemma 5.1 / Table 2 / Appendix C (grouped-node rates), and Proposition 5.2 (seven-dimensional filling on the cone $9B \le 718A, 6A \le 137B$).

## License
MIT
