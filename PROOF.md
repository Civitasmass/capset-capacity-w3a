# Proof of the 3-Level Nested Cyclic-Port Bound $\Lambda > 2.229671139787$

**Author:** Jing Qian (`civitasmass`)  
**Target constant:** Cap set asymptotic growth constant $\Lambda = \lim_{d\to\infty} r_3(d)^{1/d} = \sup_{d\ge 1} r_3(d)^{1/d}$ (`teorth/optimizationproblems` constant `4a`).

## Credit and Provenance

This work builds directly on four prior contributions:
1. **Deuber–Erdős–Gunderson–Kostochka–Meyer (DEGKM)** — two-port deletion gluing for $3$-sunflower-free set families.
2. **ZeHua Lu (`[L2026]`, [arXiv:2611.30110v1](https://arxiv.org/abs/2611.30110v1), 23 Nov 2026; $\Lambda > 2.229206468135$)** — two-color slot synchronization (Proposition 2.3), port-state conservation (Lemma 3.1), seven-dimensional alphabets $(U, M)$ (Section 5.1 & Appendix B), fixed-sum grouped-node filling (Lemma 5.1, Table 2, Proposition 5.2, Appendix C), and tilted transfer-matrix spectral certification (Theorem 4.1 & Appendix A).
3. **Alexander LaVerdi (`[LaV2026]`, [capset-lower-bound- @ `aa3817c`](https://github.com/alexanderlvdi/capset-lower-bound-/tree/aa3817c), 25 Nov 2026; $\Lambda > 2.2296357841$*)** — the $372$-row $14$-point $3$-sunflower-free family, free closed-walk lengths, and optimized score rules.
4. **Jack Linge (`[Lin2026]`, [capset-capacity-bound @ `9e6632a`](https://github.com/Jacklinge12/capset-capacity-bound/tree/9e6632aea4ba76622e99885651350e9079aebe4c), 2 Dec 2026; $\Lambda > 2.2296496059$*)** — explicit factorization of LaVerdi's $372$-row family into a $27$-set, $8$-bit DEGKM gadget and gadget-step walks.

The $27$-atom $8$-bit family used at Level 1 below is isomorphic (via $120$ coordinate permutations; $60$ preserve the scalar coordinate, e.g. `(1, 0, 2, 3, 5, 7, 6, 4)` mapping $s + 2(1-d) + 4w$ to Linge's published $27$ rows, preserving the scalar role while exchanging the two raw port coordinates) to Linge's $27$-set gadget, and gluing two copies reproduces LaVerdi's $372$-row family with symmetric difference $0$. We do **not** claim priority for discovering the $27$-set factorization or introducing $8$-bit gadget steps.

**What is new here:**
- a **3-level nested cyclic-port extraction** (`L = 31` fine-score modules $\to$ `J = 32` macro edges with companion-blocker class `(1, 0, 1, 0)` and erased macro ports $Q_2 = \{(0, 23, 0), (2, 23, 0)\}$),
- **flat rooted closed macro walks** of dimension $D = 35{,}250$ per step, eliminating single-slot recursive embedding and scalar deletion (relying only on Lu's Proposition 2.3(1) and Proposition 5.2),
- a self-contained exact-integer bootstrap from the trivial seed $z = 2$ using only the five printed pairs of $12$-decimal rate floors in Lu's Table 2, certifying **$\Lambda > 2.229671139787$** (`+0.000021533887` over `[Lin2026]`).

---

## 1. Construction of the 3-Level Synchronizing Word Family

Throughout, binary vectors over $\{0, 1\}$ represent slot colorings with $1 = T$ (marked) and $0 = O$ (ordinary). An ordered triple $(u, v, w) \in (\{0, 1\}^N)^3$ (allowing repetitions) is **compatible** on a coordinate subset $S \subseteq \{0, \dots, N-1\}$ if no coordinate $i \in S$ satisfies $u_i + v_i + w_i = 2$ (i.e., never two $T$'s and one $O$).

### Level 1: Primitive atoms (`HALF27`)

Let $\mathcal{A}$ be the explicit set of $27$ tuples $a_i = (s_i, d_i, w_i, \mathrm{typ}_i)$ ($0 \le i \le 26$) specified in `cert/w3a_spec.json` (SHA-256 `474ea16dac2c7f47cf8c2fd0509686bc424685630cecdeb3993280f17890757b`), where:
- $s_i, d_i \in \{0, 1\}$ are the atom's source and target states (not physical coordinates);
- $w_i \in \{0, \dots, 63\}$ is a $6$-bit mask, with bits $0, 1, 2, 3, 4$ assigned to $7$-dimensional slots and bit $5$ (`atom_scalar_mask = 32`) assigned to a $1$-dimensional scalar slot;
- $\mathrm{typ}_i \in \{0, \dots, 6\}$ is the atom type, with blocking type set $\mathcal{B}_1 = \{3\}$ (a single atom: $(0, 1, 31, 3)$).

All $27$ masks $w_i$ are pairwise distinct. *(Although $s_i + 2(1-d_i) + 4w_i$ gives the $8$-bit `HALF27` gadget isomorphic to `[Lin2026]`, the proof below verifies Level 2 directly on the $27$ explicit tuples without assuming any abstract property of `HALF27`.)*

### Level 2: Admitted modules of length $L = 31$

A **module** is a closed atom walk $M = (a^{(0)}, \dots, a^{(L-1)}) \in \mathcal{A}^L$ ($L = 31$) satisfying $d(a^{(t)}) = s(a^{(t+1 \bmod L)})$ for all $t \in \mathbb{Z}_L$. Write $r_1(M) := s(a^{(0)}) \in \{0, 1\}$.

A module $M$ is **admitted** ($M \in \mathcal{M}$) if and only if either:
1. at least one step $t \in \{0, \dots, L-1\}$ uses a blocking atom ($\mathrm{typ}(a^{(t)}) \in \mathcal{B}_1$), **or**
2. both strict integer score inequalities hold:
   $$S_{\mathrm{lo}}(M) := \ell_0[r_1(M)] + \sum_{t=0}^{L-1} \ell(a^{(t)}) > 0, \qquad S_{\mathrm{hi}}(M) := u_0[r_1(M)] + \sum_{t=0}^{L-1} u(a^{(t)}) > 0,$$
   where $\ell_0 = (0, 0)$, $u_0 = (-2, 1)$, and $\ell(a_i), u(a_i) \in \mathbb{Z}$ are the explicit integer scores in `cert/w3a_spec.json` (which satisfy $u(a_i) = 6 - 9 s_i$ and $\ell(a_i) = -1872 + 5616 s_i + 2247 \delta_i$ with $\delta_i \in \{+1, 0, -1, -2\}$ determined by $\mathrm{typ}_i$).

Designate two bit positions $Q_1 := \{(0, 0), (15, 0)\}$ (indexed as $(\text{step } t, \text{bit } j)$) as **module ports**, and define
$$b_2(M) := (w(a^{(0)}) \gg 0) \bmod 2, \qquad c_2(M) := 1 - \big((w(a^{(15)}) \gg 0) \bmod 2\big).$$
Erasing the two $7$-dimensional slot positions in $Q_1$ leaves $184$ bits per module: $5 \cdot 31 - 2 = 153$ seven-dimensional slots and $31$ one-dimensional scalar slots, totaling $153 \cdot 7 + 31 = 1{,}102$ dimensions.

### Level 3: Admitted macro edges of length $J = 32$

A **macro edge** is a closed walk of admitted modules $E = (M^{(0)}, \dots, M^{(J-1)}) \in \mathcal{M}^J$ ($J = 32$) satisfying $c_2(M^{(r)}) = b_2(M^{(r+1 \bmod J)})$ for all $r \in \mathbb{Z}_J$. Write $r_2(E) := b_2(M^{(0)}) \in \{0, 1\}$ and let $k(E) := \sum_{r=0}^{J-1} b_2(M^{(r)})$ be its source-one occupancy.

Define the **companion-blocker module class** $\mathcal{B}_2 \subset \mathcal{M}$ as the set of admitted modules $M = (a^{(0)}, \dots, a^{(L-1)})$ satisfying
$$\big(\mathrm{typ}(a^{(0)}),\ (w(a^{(0)})\gg 0)\bmod 2,\ \mathrm{typ}(a^{(15)}),\ (w(a^{(15)})\gg 0)\bmod 2\big) = (1, 0, 1, 0).$$
(In `w3a_spec.json`, the unique atom with $\mathrm{typ} = 1$ and bit $0$ equal to $0$ is $(0, 0, 30, 1)$, so for an admitted module $M \in \mathcal{M}$, membership in $\mathcal{B}_2$ is equivalent to $a^{(0)} = a^{(15)} = (0, 0, 30, 1)$; every such module has $b_2(M) = 0$ and $c_2(M) = 1$.)

A macro edge $E$ is **admitted** ($E \in \mathcal{E}$) if and only if either:
1. at least one module $M^{(r)}$ belongs to $\mathcal{B}_2$, **or**
2. $(r_2(E), k(E))$ satisfies the **occupancy rule with start ties**:
   $$\big(3k(E) > J \text{ or } (3k(E) = J \wedge r_2(E) = 0)\big) \ \wedge\ \big(3k(E) < 2J \text{ or } (3k(E) = 2J \wedge r_2(E) = 1)\big). \tag{1}$$
   For $J = 32$, neither $32/3$ nor $64/3$ is an integer, so (1) is equivalent to $11 \le k(E) \le 21$.

Designate two bit positions $Q_2 := \{(0, 23, 0), (2, 23, 0)\}$ (indexed as $(\text{module } m, \text{inner step } t, \text{bit } j)$) as **macro ports**. Since $23 \notin \{0, 15\}$, $Q_2$ is disjoint from $Q_1$ in every module. Define
$$B_3(E) := \text{bit }(0, 23, 0)\text{ of }E, \qquad C_3(E) := 1 - \text{bit }(2, 23, 0)\text{ of }E.$$
Erasing the two $7$-dimensional slot positions in $Q_2$ leaves
$$D = 30 \cdot 1{,}102 + 2 \cdot (1{,}102 - 7) = 35{,}250$$
physical dimensions per macro edge, comprising $4{,}894$ seven-dimensional slots and $992$ one-dimensional scalar slots ($4{,}894 \cdot 7 + 992 = 35{,}250$).

### Top level: Rooted closed macro walks of length $n$

For any integer $n \ge 1$, let $\mathcal{W}_n$ be the set of all length-$n$ closed macro walks $W = (E^{(0)}, \dots, E^{(n-1)}) \in \mathcal{E}^n$ **rooted at macro state $0$**:
$$B_3(E^{(0)}) = 0, \qquad C_3(E^{(q)}) = B_3(E^{(q+1)}) \quad (0 \le q \le n-2), \qquad C_3(E^{(n-1)}) = 0.$$
Let $\Phi_n(W) \in \{O, T\}^{(4894 + 992)n}$ be the physical color word obtained by concatenating all retained bits of $E^{(0)}, \dots, E^{(n-1)}$ (omitting $Q_1$ in every module and $Q_2$ in every macro edge).

---

## 2. Inductive Synchronization Proof

We first isolate the port-conservation lemma shared by Levels 2 and 3 (the abstract form of Lu, `arXiv:2611.30110v1`, Lemma 3.1).

**Lemma 2.1 (Abstract port-state conservation).** *Let $\mathcal{U}$ be a set of directed edges with source port $b : \mathcal{U} \to \{0,1\}$, target port $c : \mathcal{U} \to \{0,1\}$, and retained binary payloads. Suppose that whenever $(u_1, u_2, u_3) \in \mathcal{U}^3$ are compatible on their retained payloads and not all identical, we have*
$$b(u_1) + b(u_2) + b(u_3) = 2 \quad \text{or} \quad c(u_1) + c(u_2) + c(u_3) = 1. \tag{2}$$
*Let $W_1, W_2, W_3 \in \mathcal{U}^N$ ($N \ge 1$) be three closed walks ($c(u_i^{(r)}) = b(u_i^{(r+1 \bmod N)})$) that are compatible on all retained payloads and not all identical. Then $s_r := b(u_1^{(r)}) + b(u_2^{(r)}) + b(u_3^{(r)})$ equals a single constant $s \in \{1, 2\}$ for every $r \in \mathbb{Z}_N$.*

*Proof.* At any step $r$ where $(u_1^{(r)}, u_2^{(r)}, u_3^{(r)})$ are not all identical, (2) gives $s_r = 2$ or $s_{r+1} = 1$. If $s_r = 2$ for some $r$, then the target ports at $r-1$ sum to $2$ (mixed), so the three edges at $r-1$ are not all identical; since $s_r = 2 \neq 1$, (2) forces $s_{r-1} = 2$, and induction backward around $\mathbb{Z}_N$ gives $s_t = 2$ for all $t$. Otherwise $s_t \neq 2$ for all $t$. Choosing any step $r$ where the three edges are not all identical forces $s_{r+1} = 1$; mixed source ports at $r+1$ imply the three edges at $r+1$ are not all identical, and since $s_{r+1} = 1 \neq 2$, (2) forces $s_{r+2} = 1$; induction forward around $\mathbb{Z}_N$ gives $s_t = 1$ for all $t$. $\square$

**Lemma 2.2 (Level-2 full-word synchronization — finite exhaustive check).** *If $(M_1, M_2, M_3) \in \mathcal{M}^3$ are compatible on all $6 \cdot 31 = 186$ bits (including $Q_1$), then $M_1 = M_2 = M_3$.*

*Proof (verified exhaustively by both packaged verifiers `checkers/verify_w3a.py` and `checkers/verify_w3a_alt.py`).* Inspect all $27^3 = 19{,}683$ ordered atom triples $(a, b, c) \in \mathcal{A}^3$; exactly $807$ triples are compatible on all $6$ bits. These form the exact transition relation on $(s_1, s_2, s_3) \in \{0,1\}^3$ carrying the unequal flag $\mathbf{1}_{\neg(a=b=c)}$, the blocker flag $\mathbf{1}_{\{\mathrm{typ}(a),\mathrm{typ}(b),\mathrm{typ}(c)\}\cap \mathcal{B}_1 \neq \emptyset}$, and the integer increments $(\Delta S_{\mathrm{lo}}, \Delta S_{\mathrm{hi}})$. Exact dynamic programming over length $L = 31$ from every starting triple $S \in \{0,1\}^3$ verifies:
1. No closed length-$31$ unequal compatible triple contains any blocking atom ($\mathrm{typ} \in \mathcal{B}_1$) in any of the three modules.
2. On every unblocked closed length-$31$ unequal compatible triple, either $\sum_{i=1}^3 S_{\mathrm{lo}}(M_i) \le 0 < 3$ (when $|S| = 1$, where $\max \sum S_{\mathrm{lo}} = 0$) or $\sum_{i=1}^3 S_{\mathrm{hi}}(M_i) \le 0 < 3$ (when $|S| = 2$, where $\max \sum S_{\mathrm{hi}} = 0$; no unequal closed triples exist when $|S| \in \{0, 3\}$).

Since every unblocked admitted module satisfies $S_{\mathrm{lo}}(M_i) \ge 1$ and $S_{\mathrm{hi}}(M_i) \ge 1$ (scores are integers), any admitted triple without blockers must satisfy $\sum S_{\mathrm{lo}} \ge 3$ and $\sum S_{\mathrm{hi}} \ge 3$. Thus no unequal triple in $\mathcal{M}^3$ can be compatible on all $186$ bits. $\square$

**Corollary 2.3 (Level-2 port witness property).** *If $(M_1, M_2, M_3) \in \mathcal{M}^3$ are compatible on the $184$ bits outside $Q_1$ and not all identical, then $b_2(M_1)+b_2(M_2)+b_2(M_3) = 2$ or $c_2(M_1)+c_2(M_2)+c_2(M_3) = 1$.*

*Proof.* By Lemma 2.2, compatibility must fail at a bit in $Q_1 = \{(0,0), (15,0)\}$. Failure at $(0,0)$ means exactly two of the three bits are $1$, i.e., $\sum b_2(M_i) = 2$. Failure at $(15,0)$ means $\sum (1 - c_2(M_i)) = 2$, i.e., $\sum c_2(M_i) = 1$. $\square$

**Lemma 2.4 (Companion-blocker exclusion on persistent mixed states — finite exhaustive check).** *There does not exist a triple $(M_1, M_2, M_3)$ of closed length-$31$ atom walks (even dropping Level-2 admission) that is compatible on the $184$ bits outside $Q_1$, satisfies $b_2(M_1)+b_2(M_2)+b_2(M_3) = c_2(M_1)+c_2(M_2)+c_2(M_3) = s \in \{1, 2\}$, and has at least one $M_i \in \mathcal{B}_2$.*

*Proof.* Verified exhaustively over all $8$ starting atom-state triples and length $L = 31$ by exact reachability on the $6$-bit atom transition graph (relaxing compatibility at bit $0$ on steps $t = 0$ and $t = 15$, and testing the same-axis condition across all three coordinate positions $i \in \{1, 2, 3\}$). Zero such triples exist. $\square$

**Lemma 2.5 (Level-3 full-word synchronization).** *If $(E_1, E_2, E_3) \in \mathcal{E}^3$ are compatible on all $32 \cdot 184$ module-retained bits (i.e., outside $Q_1$, with $Q_2$ still present), then $E_1 = E_2 = E_3$.*

*Proof.* Suppose for contradiction that $(E_1, E_2, E_3)$ are not all identical. By Corollary 2.3 and Lemma 2.1 applied to $\mathcal{U} = \mathcal{M}$ and $N = J = 32$, the source-state sum $s_r = \sum_{i=1}^3 b_2(M_i^{(r)})$ equals a single constant $s \in \{1, 2\}$ for every $r \in \mathbb{Z}_J$. Hence at every step $r$, $\sum b_2(M_i^{(r)}) = \sum c_2(M_i^{(r)}) = s \in \{1, 2\}$. By Lemma 2.4, none of $E_1, E_2, E_3$ contains any module in $\mathcal{B}_2$. Therefore all three macro edges must satisfy the occupancy rule (1).

Summing $k(E_i) = \sum_{r=0}^{J-1} b_2(M_i^{(r)})$ over $i = 1, 2, 3$ gives
$$k(E_1) + k(E_2) + k(E_3) = \sum_{r=0}^{J-1} s_r = s J.$$
- If $s = 1$, then $r_2(E_1)+r_2(E_2)+r_2(E_3) = 1$, so one macro edge starts at $1$ (requiring $3k > J$) and two start at $0$ (requiring $3k \ge J$); summing gives $3(k(E_1)+k(E_2)+k(E_3)) > 3J$, contradicting $sJ = J$. (Specifically for $J = 32$: $k(E_i) \ge 11 \implies \sum k(E_i) \ge 33 > 32$.)
- If $s = 2$, then $r_2(E_1)+r_2(E_2)+r_2(E_3) = 2$, so one macro edge starts at $0$ (requiring $3k < 2J$) and two start at $1$ (requiring $3k \le 2J$); summing gives $3(k(E_1)+k(E_2)+k(E_3)) < 6J$, contradicting $sJ = 2J$. (Specifically for $J = 32$: $k(E_i) \le 21 \implies \sum k(E_i) \le 63 < 64$.)

Both cases are impossible, so $E_1 = E_2 = E_3$. $\square$

**Corollary 2.6 (Level-3 port witness property).** *If $(E_1, E_2, E_3) \in \mathcal{E}^3$ are compatible on the retained physical bits (outside $Q_1$ and $Q_2$) and not all identical, then $B_3(E_1)+B_3(E_2)+B_3(E_3) = 2$ or $C_3(E_1)+C_3(E_2)+C_3(E_3) = 1$.*

*Proof.* Identical to Corollary 2.3, using Lemma 2.5 on the two erased bits of $Q_2 = \{(0, 23, 0), (2, 23, 0)\}$. $\square$

**Theorem 2.7 (Top-level rooted-walk synchronization and injectivity).** *For every integer $n \ge 1$, any three walks $W_1, W_2, W_3 \in \mathcal{W}_n$ whose physical color words $\Phi_n(W_1), \Phi_n(W_2), \Phi_n(W_3)$ are compatible must satisfy $W_1 = W_2 = W_3$. In particular, the map $\Phi_n : \mathcal{W}_n \to \{O, T\}^{(4894 + 992)n}$ is injective.*

*Proof.* Suppose $(W_1, W_2, W_3) \in \mathcal{W}_n^3$ are compatible and not all identical. By Corollary 2.6 and Lemma 2.1 applied to $\mathcal{U} = \mathcal{E}$ and $N = n$, the macro source-state sum $s_q := \sum_{i=1}^3 B_3(E_i^{(q)})$ equals a constant $s \in \{1, 2\}$ for all $q \in \mathbb{Z}_n$. In particular $s_0 \in \{1, 2\}$, contradicting $B_3(E_i^{(0)}) = 0$ (which gives $s_0 = 0$).

For injectivity, if $\Phi_n(W_1) = \Phi_n(W_2)$ for $W_1, W_2 \in \mathcal{W}_n$, then $(W_1, W_1, W_2)$ has coordinate sums in $\{0, 3\}$ everywhere and is therefore compatible; hence $W_1 = W_2$. $\square$

---

## 3. Rooted-Walk Spectral Bound (Flat Analogue of Lu Theorem 4.1)

For formal positive weights $X, Y > 0$, define the $2 \times 2$ macro-edge transfer matrix $K(X, Y)$ indexed by $(B, C) \in \{0, 1\}^2$ by
$$K(X, Y)_{B, C} := \sum_{\substack{E \in \mathcal{E} \\ B_3(E) = B,\ C_3(E) = C}} X^{m_7(E)} (64 + Y)^{4894 - m_7(E)} \cdot 2^{992 - m_1(E)},$$
where $m_7(E)$ (resp. $m_1(E)$) is the number of marked ($1$) positions among the $4{,}894$ retained $7$-dimensional slots (resp. $992$ retained scalar slots) of $E$.

**Theorem 3.1 (Rooted-walk capacity bound).** *Let $X, Y > 0$ be filling prices satisfying the hypothesis of Lu's Proposition 5.2 (`arXiv:2611.30110v1`, Section 5.3): there exists a constant $c > 0$ (independent of $(A, B)$ and slot ordering) such that every record with $A$ marked and $B$ active ordinary $7$-dimensional slots satisfying the cone condition*
$$9B \le 718A, \qquad 6A \le 137B \tag{3}$$
*admits a cap set of size at least $c X^A Y^B$ on its open $7$-dimensional positions. Fix $t > 1$ and set*
$$K_0 := K(X, Y), \qquad K_- := K(X t^{-718}, Y t^{9}), \qquad K_+ := K(X t^{6}, Y t^{-137})$$
*(where the $64$ isolated ordinary points in $64 + Y$ carry no tilt). If all four entries of $K_0$ are strictly positive and $\rho(K_0) > \max\{\rho(K_-), \rho(K_+)\}$, then*
$$\Lambda \ge \rho(K_0)^{1/D}, \qquad D = 35{,}250.$$

*Proof.* Fix $n \ge 1$. Place Lu's two-color $7$-dimensional alphabets $(U, M)$ (`arXiv:2611.30110v1`, Section 5.1 & Appendix B) at each of the $4{,}894 n$ retained $7$-dimensional slots, and the $1$-dimensional scalar slot ($T = \{0\}$, $O = \{-1, +1\}$) at each of the $992 n$ retained scalar slots. By Theorem 2.7, the word family $\Phi_n(\mathcal{W}_n)$ satisfies the exact hypothesis of Lu's Proposition 2.3(1) (flat global gluing synchronization; neither Proposition 2.3(2) scalar deletion nor recursive slot embedding is required) and has zero double-counting between distinct walks in $\mathcal{W}_n$.

Expanding $(K_0^n)_{00}$ counts all **full records** consisting of:
- a rooted closed macro walk $W \in \mathcal{W}_n$ ($B_3(E^{(0)}) = C_3(E^{(n-1)}) = 0$),
- a value in $\{0\}$ (for each $T$ scalar slot) or $\{-1, +1\}$ (for each $O$ scalar slot),
- for each ordinary $7$-dimensional slot of $W$, either one of the $64$ isolated points of $U$ (recorded directly) or an open active-ordinary designation,
- leaving all marked $7$-dimensional slots open,

weighted by $X^A Y^B$, where $A$ is the total number of marked and $B$ is the total number of active ordinary $7$-dimensional slots in the record.

In $(K_-^n)_{00}$, each record's weight is multiplied by $t^{9B - 718A}$, which exceeds $1$ whenever $9B > 718A$; in $(K_+^n)_{00}$, each record's weight is multiplied by $t^{6A - 137B}$, which exceeds $1$ whenever $6A > 137B$. Since $K_-, K_+$ are entrywise nonnegative, the total weight of full records satisfying (3) is at least
$$(K_0^n)_{00} - (K_-^n)_{00} - (K_+^n)_{00}.$$
For each record satisfying (3), fill its $A$ marked and $B$ active ordinary open $7$-dimensional coordinates jointly using Lu's Proposition 5.2, obtaining a cap set of size at least $c X^A Y^B$ in those coordinates.

Take the union of these filled point sets across all in-cone records in $\mathbb{F}_3^{D n}$. Suppose three points $x, y, z$ in this union satisfy $x + y + z = 0$. At every physical slot their projections sum to $0$, so Axiom 1 of Lu's Definition 2.1 (verified for 1D scalars by $0+0\pm 1 \neq 0$, and for 7D slots by $(-M-M) \cap U = \emptyset$) rules out two $T$'s and one $O$ everywhere. By Theorem 2.7, $x, y, z$ arise from the **same** rooted walk $W \in \mathcal{W}_n$. Hence they share the same color at every physical slot. Axiom 2 of Definition 2.1 (and isolation of the $64$ isolated points of $U$) then forces identical scalar values and identical isolated-point choices, so $x, y, z$ share the **same full record**; on the pooled open $7$-dimensional coordinates they lie in the single cap set constructed by Proposition 5.2 and sum to $0$, forcing $x = y = z$. Taking $x = y$ with two realizations of a common point also shows that the filled sets of distinct records are pairwise disjoint. Therefore
$$r_3(D n) \ge c \big((K_0^n)_{00} - (K_-^n)_{00} - (K_+^n)_{00}\big).$$
Since $K_0 > 0$ entrywise, Perron–Frobenius gives $(K_0^n)_{00} / \rho(K_0)^n \to \gamma > 0$ as $n \to \infty$, while $\rho(K_\pm) < \rho(K_0)$ implies $(K_\pm^n)_{00} / \rho(K_0)^n \to 0$ by Gelfand's formula. Taking $(Dn)$-th roots and letting $n \to \infty$ yields $\Lambda \ge \rho(K_0)^{1/D}$. $\square$

---

## 4. Exact Rational Bootstrapping from $z = 2$ and Monotonicity of Table 2 Floors

### 4.1 Seed and monotonicity in $(\eta_b, B_b)$

By the $9$-point paraboloid cap set in $\mathbb{F}_3^3$, $\Lambda \ge 9^{1/3} > 2$, so $z_0 = 2 < \Lambda$ is an unconditional strict seed (Lu, Appendix A.1).

In Lu's Lemma 5.1 and Table 2 (`arXiv:2611.30110v1`, p. 11), the five grouped-node acceptance lower bounds $(\eta_b, B_b)$ for $b \in \{144, 182, 183, 252, 641\}$ satisfy $\eta_b \ge \underline{\eta}_b$ and $B_b \ge \underline{B}_b$, where $\underline{\eta}_b = 313436531305 / 10^{12}$ and $\underline{B}_b$ are the printed $12$-decimal floors in Table 2. Both packaged verifiers use **only** these five printed Table 2 floor pairs $(\underline{\eta}_b, \underline{B}_b)$, requiring no external data files.

**Lemma 4.1 (Validity of Table 2 floors in Lu's eq. (A.1)).** *Fix any $z \in (1, \Lambda)$ and $\beta = z/3$. Suppose positive rationals $(s, v, p, q)$ satisfy Lu's four strict quadratic inequalities (A.1) evaluated at lower bounds $(\underline{\eta}_b, \underline{B}_b) \le (\eta_b, B_b)$:*
1. $h(h - \beta \underline{\eta}_{252} u) < \beta^2 \underline{\eta}_{252} \underline{B}_{252}$ for $u = 251/22$, $h = s^{251}$;
2. $h(h - \beta \underline{\eta}_{641} u) < \beta^2 \underline{\eta}_{641} \underline{B}_{641}$ for $u = 640 / \underline{D}$, $\underline{D} = 12 + 44s$, $h = v^{640}$;
3. $h(h - \beta \underline{\eta}_{144} u) < \beta^2 \underline{\eta}_{144} \underline{B}_{144}$ for $\underline{N} = 48 + 2\underline{D}v$, $\underline{x} = (4+4z)/\underline{N}$, $y = 1/16$, $u = 137\underline{x} + 6y$, $h = p^{137} q^6$;
4. $h(h - \beta \underline{\eta}_{182} u) < \beta^2 \underline{\eta}_{182} \underline{B}_{182}$ for $\underline{U}_0 = \beta \underline{\eta}_{183}(3\underline{x}+180y)$, $\underline{R}_0 = \beta \underline{B}_{183}/\underline{U}_0$, $u = 3\underline{R}_0 + 178y$, $h = p^9 q^{718}/\underline{U}_0^3$.

*Then $(X, Y) = (\underline{N} p, 128 q)$ satisfies the hypothesis of Lu's Proposition 5.2 with the true $(\eta_b, B_b)$.*

*Proof.* For any $h, u, \beta, \eta, B > 0$, the inequality $h(h - \beta \eta u) < \beta^2 \eta B$ is equivalent to $h^2 < \beta \eta (h u + \beta B)$, whose right-hand side is strictly increasing in $\eta$ and $B$. Thus (1) and (2) immediately imply $s^{251} < H_{252}(251/22)$ and $v^{640} < H_{641}(640/\underline{D})$ for the true $(\eta_{252}, B_{252}, \eta_{641}, B_{641})$. Hence $s < F(1/22)$, $\underline{D} = 12 + 44s$ is a valid lower bound on the combined capacity of the two second-level nonzero fibers, $v < F(1/\underline{D})$, and $\underline{N} = 48 + 2\underline{D}v$ is a valid positive lower bound on the combined capacity of the two first-level nonzero fibers of $M$. Holding this certified $\underline{N}$ (and hence $\underline{x} = (4+4z)/\underline{N}$) fixed, (3) gives $p^{137} q^6 < H_{144}(137\underline{x} + 6y)$ at the true $(\eta_{144}, B_{144})$. Finally, for (4), writing $U_0 = \beta \eta_{183}(3\underline{x} + 180y) \ge \underline{U}_0$ and $P = 3\beta B_{183} + 178y U_0$, multiplying $U_0$ into the closed form of $H_{182}(3\beta B_{183}/U_0 + 178y)$ gives
$$U_0^3 H_{182}\!\left(\frac{3\beta B_{183}}{U_0} + 178y\right) = \frac{\beta U_0^2}{2}\Big(\eta_{182} P + \sqrt{\eta_{182}^2 P^2 + 4\eta_{182} B_{182} U_0^2}\Big),$$
which is strictly increasing in each of $U_0$ (hence $\eta_{183}$), $B_{183}$, $\eta_{182}$, and $B_{182}$. Therefore $p^9 q^{718} < \underline{U}_0^3 H_{182}(3\underline{R}_0 + 178y; \underline{\eta}_{182}, \underline{B}_{182}) \le U_0^3 H_{182}(3R_0 + 178y; \eta_{182}, B_{182})$, certifying Proposition 5.2 for $(X, Y) = (\underline{N}p, 128q)$. $\square$

### 4.2 Scaled exact-integer spectral isolation

In `checkers/verify_w3a.py`, fix scale $S = 2^{200}$, normalization $f = 222967 / 100000$, and global scale factor
$$\alpha := S^{J} f^{-D} = 2^{6400} \left(\frac{100000}{222967}\right)^{35250}.$$
Each Level-2 module of dimension $d \in \{1102, 1095\}$ is evaluated at exact outward-rounded prices on the $2^{-140}$ grid and scaled by $S f^{-d}$ with floor rounding for $K_0$ and ceiling rounding for $K_\pm$. Because every module-polynomial coefficient and DP contribution is nonnegative, multiplying $J = 32$ modules yields exact integer $2 \times 2$ matrices satisfying
$$0 < M_{\mathrm{lo}} \le \alpha K_0, \qquad \alpha K_- \le M_{-, \mathrm{hi}}, \qquad \alpha K_+ \le M_{+, \mathrm{hi}}$$
entrywise. By monotonicity of the Perron–Frobenius spectral radius on nonnegative matrices, letting $J_{\mathrm{lo}} := \lfloor \rho(M_{\mathrm{lo}}) \rfloor$ (computed exactly via `math.isqrt` on the discriminant $(a-d)^2 + 4bc$):
- $J_{\mathrm{lo}} \le \rho(M_{\mathrm{lo}}) \le \alpha \rho(K_0)$;
- verifying $J_{\mathrm{lo}} > \max(a_\pm, d_\pm)$ and $(J_{\mathrm{lo}} - a_\pm)(J_{\mathrm{lo}} - d_\pm) > b_\pm c_\pm$ on $M_{\pm, \mathrm{hi}} = \begin{pmatrix} a_\pm & b_\pm \\ c_\pm & d_\pm \end{pmatrix}$ proves $\alpha \rho(K_\pm) \le \rho(M_{\pm, \mathrm{hi}}) < J_{\mathrm{lo}} \le \alpha \rho(K_0)$, hence $\rho(K_\pm) < \rho(K_0)$;
- verifying for an integer $k$ (representing $z_{\mathrm{next}} = k / 10^{12}$) the exact integer inequality
  $$k^D \cdot 2^{6400} \cdot 100000^D < J_{\mathrm{lo}} \cdot (10^{12} \cdot 222967)^D$$
  is equivalent to $(k / 10^{12})^D < \alpha^{-1} J_{\mathrm{lo}} \le \rho(K_0)$, proving $\Lambda \ge \rho(K_0)^{1/D} > k / 10^{12}$.

(`checkers/verify_w3a_alt.py` independently performs the same certification with a distinct normalization $f = 223 / 100$ and scale $S = 10^{48}$.)

Starting from $z_0 = 2$ with $t = 1000001 / 1000000$, five improving rounds strictly establish
$$2 \to 2.229329838184 \to 2.229670656507 \to 2.229671139102 \to 2.229671139786 \to \mathbf{2.229671139787},$$
and a sixth evaluation confirms grid stability at $2.229671139787$ (tilted spectral ratios $\approx 0.136491$ and $\approx 0.838948$, both strictly below $1$).

---

## 5. Exact Scope of Packaged Verification vs. Results Imported from Lu (`arXiv:2611.30110v1`)

**Proved here and machine-checked in this repository (Python 3.9+ stdlib only, zero external data files):**
1. **Primary exact verifier (`checkers/verify_w3a.py`)**: strict integer JSON schema validation (rejecting floats, booleans, duplicate keys, unknown keys, and unproved replacement rates above Lu's Table 2 floors), SHA-256 certificate pin, Level-2 full-word synchronization (Lemma 2.2), Level-3 companion-blocker exclusion (Lemma 2.4), Level-3 occupancy DP (Lemma 2.5), rooted BFS (Theorem 2.7), unpacked exact dict polynomial DP, exact rational verification of Lu's eq. (A.1) from $z = 2$ using Lu's five printed pairs of Table 2 floors, $2^{200}$-scaled outward-rounded integer spectral verification, headline target assertion (`bootstrap_lo >= 2229671139787`), and 16 typed negative controls (including fractional port times, boolean scores, integer-seed exact-rational boundary witnesses, unproved replacement rates, and omitted `blocker_class`).
2. **Second standalone exact verifier (`checkers/verify_w3a_alt.py`)**: an independent standalone implementation using different counting algorithms — exhaustive 64-case $(S, F)$ Level-2 synchronization, matrix-product companion-blocker exclusion ($R^{14}, R^{15}$), algebraic score-decomposition module polynomial DP ($\ell = -1872 + 5616s + 2247\delta$, $u = 6 - 9s$), positive-only macro counting with unweighted macro cardinality checksum mod $10^9 + 7$, and $10^{48}$-scaled ($f = 223/100$) outward-rounded integer spectral verification from $z = 2$.
3. **Small-instance physical color-bitstring brute-force tests (`tests/small_instance_bruteforce.py`)**: on concrete small 3-level sub-instances of `HALF27` (including active `blocker_class = [1, 0, 1, 0]` adding $+72$ macro edges at $J = 3$, a $J = 4$ multi-companion regression case with $1{,}296$ single-companion and $288$ double-companion macro edges, and $J = 3$ start-tie boundaries), materializes every admitted physical color bitstring, verifies strict injectivity, checks all Level-2, Level-3, and top-level $n = 1, 2$ ordered triples, checks exact multivariate polynomial coefficient equality against `verify_w3a.py`, checks that production outward rounding encloses the brute-force matrix, and confirms two negative instances produce genuine physical color-bitstring counterexamples. *(These test color-bitstring synchronization and transfer-matrix weights, not filled ternary cap sets in $\mathbb{F}_3^D$.)*

**Imported from Lu (`arXiv:2611.30110v1`) as proved (not re-proved in this repository):**
- Proposition 2.3(1) (two-color slot flat gluing synchronization, Lu Section 2);
- Section 5.1 & Appendix B (existence and fiber decomposition of the $7$-dimensional alphabets $U, M \subset \mathbb{F}_3^7$);
- Lemma 5.1, Table 2 & Appendix C (existence of the randomized grouped nodes achieving the acceptance bounds in Table 2);
- Proposition 5.2 (cross-layer seven-dimensional filling on the cone $9B \le 718A,\ 6A \le 137B$).
