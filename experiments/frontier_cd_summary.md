# Phase 2 Discovery Report: Frontiers C & D (Euclidean Tensors)

**Scripts & Artifacts (all runtimes $\le 90\,\text{s}$):**
- [frontier_c_quantum.py](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_c_quantum.py) — runtime **27.512s**, outputs [frontier_c_results.json](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_c_results.json)
- [frontier_d_valiant.py](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_d_valiant.py) — runtime **2.421s**, outputs [frontier_d_results.json](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_d_results.json)

**Epistemic Tier Legend:**
- `[T1]` Self-contained unconditional mathematics (finite-dim Euclidean geometry, CAT(0) axioms `(4.3)-(4.4)`, symplectic linear algebra over $\mathbb{F}_3$, Murnaghan–Nakayama / polynomial identities, exact computational witnesses).
- `[T2]` Conditional only on the formalized finite-dim spectral-flat interface (`SpectralFlatLaw.lean` etc.).
- `[T3]` Conditional on OpenAI's unformalized Nov 24 theorems (`Thm 1.1` Hilbert-space prices, `Thm 1.2` spectral flats of every dimension, `Thm 3.1(2)` exact star extension $g_F(w)$, `Thm 3.1(4)` Zariski-closed sublevels, `Prop 8.1` Tripod principle, and `AC-08` `Thm 4.1`/`5.1`/`6.1`/`7.1`).

---

## Frontier C — Quantum Resource Ranks, Exact Star Extension `3.1(2)`, and Qutrit Magic Orbits

### C1. Sanity Calibration & Small Exact Tensors (`[T1]` + `[T3]`)
- **Product / 1-party vanishing (`[T1]`/`[T3]`):** Product states and 1-party tensors have price $H = 0$; $|GHZ_3\rangle = \Delta_3(2)$ on a unit-side equilateral triangle has price $H = 3/2 = 1.5$.
- **Exact SLOCC Equivalence $|CCZ\rangle \cong_{\mathrm{SLOCC}} |GHZ_3\rangle$ (`[T1]`):** With $M = \begin{pmatrix} 1 & 0 \\ 1 & -2^{1/3} \end{pmatrix}$ ($\det M \ne 0$), $(M \otimes M \otimes M)(|000\rangle+|111\rangle) = 2\sqrt{2}|CCZ\rangle$ (verified to error `0.0`). Thus at **every** spectral point $F$, $F(|CCZ\rangle) = F(\Delta_3(2)) = 2$, exact tensor rank $R(|CCZ\rangle) = 2$, and exact stabilizer rank $\chi(|CCZ\rangle) = 2$ (witnessed in `1080` 3-qubit stabilizer states with `recon_err = 1.57e-16`, $F_{\mathrm{stab}} = 9/16 = 0.5625$, extent $\in [1.710, 1.778]$).
- **Exact Stabilizer Rank of $|W_3\rangle$ (`[T1]` surprise vs tensor rank):** Although $|W_3\rangle = \frac{1}{\sqrt{3}}(|100\rangle+|010\rangle+|001\rangle)$ has **product tensor rank $3$**, border rank $2$, asymptotic tensor rank $2$, and asymptotic subrank $2^{h(1/3)} \approx 1.8899$, its **exact stabilizer rank for $n=1$ is $\chi(|W_3\rangle) = 2$** (NOT $3$!), via the entangled Bell+basis decomposition:
  $$|W_3\rangle = \frac{1}{\sqrt{3}}|001\rangle + \sqrt{\frac{2}{3}}\,\frac{|01\rangle+|10\rangle}{\sqrt{2}}\otimes|0\rangle$$
  (verified over all 1080 3-qubit stabilizer states, `recon_err = 1.57e-16`, $F_{\mathrm{stab}} = 0.75$, extent $\in [1.283, 1.333]$). Hence $\chi(|W_3\rangle^{\otimes n}) \le 2^n$ trivially, while postselected Clifford projection $\langle +|_1 \langle +|_2 |W_3\rangle = \frac{1}{\sqrt{5}}(2|0\rangle+|1\rangle)$ yields a 1-qubit magic state with $F_{\mathrm{stab}} = 0.9$ and Bloch angle $\cos\theta = 3/5$ ($e^{i\theta} = (3+4i)/5$, not a root of unity by Niven's theorem), making Clifford+$|W_3\rangle$+postselection dense in $SU(2)^{\otimes m}$ and giving $\chi(|W_3\rangle^{\otimes n}) = 2^{\Omega(n)}$ under `[T3]`.
- **Exact $|T\rangle^{\otimes 3}$ check (`[T1]`):** Over all 1080 3-qubit stabilizer states, $\chi(|T\rangle^{\otimes 3}) = 3$ (`recon_err = 2.42e-16`, $F_{\mathrm{stab}} = 0.621859$, extent $\in [1.547, 1.608]$).

### C2. Reconstruction of `2611.01073` & CAT(0) Fermat–Torricelli Theorem (`[T1]` + `[T3]`)
1. **Unconditional CAT(0) Fermat–Torricelli Bound (`[T1]`):** Using only CAT(0) midpoint/interpolation inequalities `(4.3)-(4.4)` on an equilateral triangle $ABC$ of side $1$ with $m=[A,B]_{1/2}$ and centroid $c=[m,C]_{1/3}$:
   $$0 \le d(p,c)^2 \le \frac{2}{3}\left(\frac{1}{2}x^2+\frac{1}{2}y^2-\frac{1}{4}\right) + \frac{1}{3}z^2 - \frac{2}{9}\cdot\frac{3}{4} = \frac{1}{3}(x^2+y^2+z^2-1) \implies x^2+y^2+z^2 \ge 1 \implies x+y+z \ge \sqrt{3}.$$
   Similarly for a regular tetrahedron of side $1$ ($R_{\text{circ}} = \sqrt{3/8}$), $\sum_{i=1}^4 d(p, v_i)^2 \ge 3/2 \implies \sum_{i=1}^4 d(p,v_i) \ge \sqrt{6} \approx 2.44949$. Verified numerically (`1.7445 >= 1.73205` and `2.4504 >= 2.44949`).
2. **Why `G1` strictly needs `Thm 3.1(2)` + `Thm 3.1(4)` (`[T1]` + `[T3]`):**
   - For any 3-party stabilizer state $|\sigma\rangle$ on $(h,h,h)$ qubits, BFG normal form gives $H_{\mathrm{Euc}}(|\sigma\rangle) = m_{AB}+m_{BC}+m_{CA}+\frac{3}{2}g \le \frac{3}{2}h$.
   - On 40 random 3- and 6-qubit Clifford circuits applied to $|T\rangle^{\otimes n}$, Strassen quantum functionals $F_\theta$ never exceed $1.5h$ (max observed `1.500` at $n=3$, `2.908 < 3.0` at $n=6$), because **every** flattening rank and quantum functional $F_\theta$ on $(\mathbb{C}^{2^h})^{\otimes 3}$ is bounded by $1.5h$. On the Tripod `Prop 8.1` ($a=(1,1,1), D^*=8/3$), 3 EPR pairs already hit $3h$, saturating the upper bound.
   - Only `Thm 3.1(2)` + CAT(0) Fermat–Torricelli gives $g_{F_{\mathrm{Euc}}}(1,1,1) \ge \sqrt{3} > 3/2$ (a strict gap of $(\sqrt{3}-3/2)h \approx 0.23205h$). Because $\{T \in (\mathbb{C}^{2^{h_0}})^{\otimes 3} : H_{\mathrm{Euc}}(T) \le 1.5 h_0\}$ is Zariski closed (`Thm 3.1(4)`), its complement is Euclidean open and dense, so some fixed $c_0$-copy postselected Clifford+$T$ gadget $\Pi_0(|T\rangle^{\otimes c_0}) = T_0$ reaches $H_{\mathrm{Euc}}(T_0) = (1.5+\epsilon)h_0$. Taking $M$-th tensor powers and applying `(2.3)` gives Liu–Zhou's $2^{\Omega(n)}$ bound (and explains why its constant $c = \frac{2\epsilon h_0}{3 c_0}$ is non-explicit).

### C3. Qutrit ($\mathbb{F}_3$) Tripartite Normal Form & Magic Orbits (`[T1]` + `[T3]`, Beats `arXiv:2605.28586`)
1. **Tripartite BFG Normal Form over $\mathbb{F}_3$ (`[T1]`):** Tested constructively across `2000` random Lagrangian subspaces of $\mathbb{F}_3^{2N}$ for $(n_A,n_B,n_C) \in \{(1,1,1), (2,1,1), (2,2,2), (3,2,2)\}$: `2000/2000` factor into local qutrit Cliffords + pairwise EPR$_3$s + GHZ$_3$ triples + local $|0\rangle$s, obeying $H_{\mathrm{Euc}}(|\sigma\rangle)/\log_2 3 = m_{AB}+m_{BC}+m_{CA}+\frac{3}{2}g \le \frac{1}{2}(n_A+n_B+n_C)$ with exact equality attained.
2. **Exact Small-Copy Ranks & Extents over All `12` / `360` / `30,240` Qutrit Stabilizer States (`[T1]`):**
   | Qutrit Orbit | $F_{\mathrm{stab}}(m=1)$ | $\chi(m=1)$ | Extent $(m=1)$ | $\chi(m=2)$ | Extent $(m=2)$ | $\chi(m=3)$ |
   | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
   | Strange $|S_3\rangle$ | $1/2$ | $2$ | $[1.924, 2.000]$ | **$2$** (`err 5.9e-16`) | $[2.886, 3.000]$ | $\in \{3, 4\}$ (`>2`) |
   | Norrell $|N_3\rangle$ | $2/3$ | $2$ | $[1.458, 1.516]$ | **$3$** (`err 4.1e-16`) | $[2.188, 2.274]$ | $\ge 3$ |
   | Hadamard $|H_3\rangle$ ($\pm 1$) | $\frac{1+1/\sqrt{3}}{2} \approx 0.7887$ | $2$ | $[1.220, 1.268]$ | **$3$** (`err 4.3e-16`) | $[1.547, 1.608]$ | $\ge 3$ |
   | $T_3$ (`Howard-Vala` & `CAB`) | $0.7124$ | $3$ | $[1.375, 1.429]$ | **$3$** (`err 4.6e-16`) | $[1.935, 2.011]$ | $\ge 3$ |
   - **Notable `[T1]` findings:**
     * $\chi(|S_3\rangle^{\otimes 2}) = 2$ gives $\chi(|S_3\rangle^{\otimes m}) \le 2^{\lceil m/2\rceil} = 3^{0.31546 m}$ (independently recovering the `2605.28586` upper bound), and shows strict **non-multiplicativity** of qutrit stabilizer extent for $|S_3\rangle$ ($3.0 < 2.0^2 = 4.0$).
     * $\chi(|T_3\rangle^{\otimes 2}) = 3$ (while $\chi(|T_3\rangle) = 3$) yields an explicit upper bound $\chi(|T_3\rangle^{\otimes m}) \le 3^{\lceil m/2 \rceil} = 3^{0.5 m}$.
3. **Exponential Lower Bound for All Four Qutrit Orbits (`[T3]`):** Verified that Clifford+$|M_3\rangle$+postselection escapes finite stabilizer orbits (`12/12` distinct fidelities in 12 gadget steps for all orbits), so the CAT(0) Fermat–Torricelli + `Thm 3.1(2),(4)` + $\mathbb{F}_3$-BFG pipeline upgrades `arXiv:2605.28586`'s $\Omega(m/\log m)$ lower bound to **$3^{\Omega(m)}$** for $|S_3\rangle, |N_3\rangle, |H_3\rangle, |T_3\rangle$.

---

## Frontier D — Valiant Hierarchy (`AC-08`) Lifts: Hypergraph State Sums & Classical Polynomials

### D1. $r$-Uniform Hypergraph State Sums $Z_{H,q}$ (`[T1]` Geometry + Obstruction + `[T3]` Separations)
1. **Exact Orthogonal-Simplex Cut Norm & First-Order Mean-Width Derivative (`[T1]`):**
   Embedding each hyperedge $e$ in an orthogonal $(r-1)$-subspace $V_e$ at centered regular $(r-1)$-simplex vertices of circumradius $1$ gives exact calibration at $r=2$ and for all $r = 2, 3, 4, 5$ (`err < 1e-14`):
   $$\|a_C\|_2^2 = \sum_{e \in E} \frac{s_e (r - s_e)}{r - 1}, \qquad s_e = |e \cap C|,$$
   verified on $STS(7)$ Fano plane (`err 1.78e-15`) and $3\times 3\times 3$ 3D hypergrid (`err 7.11e-15`).
   Exact Gaussian mean width $W(S_{r-1}) = \sqrt{2\pi}\sqrt{\frac{r}{r-1}}\,\mathbb{E}[\max_{1..r} X_j]$ evaluates to:
   - $r=2$: `2.000000` ($r - W = 0$)
   - $r=3$: `2.598076` ($= \frac{3\sqrt{3}}{2}$, $r - W = 0.401924$)
   - $r=4$: `2.979429` ($r - W = 1.020571$)
   - $r=5$: `3.259203` ($r - W = 1.740797$)
   When $s_e$ vertices of $e$ shift by $-t \hat{a}_S$ while $r-s_e$ remain fixed, Danskin symmetry yields the **exact first-order derivative**:
   $$\left.\frac{d}{dt} W(K(t))\right|_{t=0} = -\frac{W(S_{r-1})}{r}\sqrt{\frac{s_e(r-s_e)}{r-1}}$$
   (verified against $250{,}000$-sample common-random-numbers MC finite difference for all $r \in \{2..5\}, 1 \le s \le r-1$ within $\le 0.44\%$).
2. **CRITICAL NO-GO OBSTRUCTION for Naive Hypergraph `Lem 3.2` (`[T1]` + `[T3]`):**
   Because $W(S_{r-1}) < r$ for ALL $r \ge 3$ while our CAT(0) barycenter bound + `Thm 3.1(2)` gives $g_F(1,\dots,1; S_{r-1}) = r$, an **uncut** hyperedge $e \subset V \setminus C$ in a rank-1 cut summand $1_C \otimes V_{V \setminus C}$ does NOT restrict to a shared label $\Delta_e(q)$ and can attain price $r w > W(S_{r-1}) w$. Thus naive orthogonal-simplex `Lemma 3.2` **fails** for general circuits when $r \ge 3$.
3. **Two Clean Positive Resolutions (`[T1]` + `[T3]`):**
   - **2-Edge Selector Projection (`[T1]`):** Substituting $X_{w, \alpha} \leftarrow \tilde{X}_{w, \alpha|_{K(w)}}$ (ignoring dropped hyperedges at vertex $w$ and pinning unselected hyperedges to state $1$) projects $Z_{H,q}$ **exactly** (`err = 0.0` verified on Fano $STS(7) \to P_6$) onto $Z_{G,q}$ for **any** graph $G$ formed by choosing one pair $\{u_e, v_e\} \subset e$ per retained hyperedge. On a random 3-regular 3-uniform hypergraph ($d=24$), a random 2-edge selector preserves balanced cuts ($\min |\partial_G C| = 4$ vs $\min |\partial_H C| = 11$).
   - **Separation from Graph `Theorem 7.1` (`[T1]`):** For unbounded uniformity $r$, the single $r$-edge $H_r = ([r], \{[r]\})$ has **unbounded primal treewidth** $\mathrm{tw}(P(H_r)) = r-1$ and **unbounded component order** $m(H_r) = r$ (which for graphs would force $q^{\Omega(\log r)}$ formulas), yet has a $\Sigma\Pi$ formula of size $O(rq)$ because **incidence treewidth** $\mathrm{tw}(B(H_r)) = 1$ and $\Delta(H_r) = 1$. More generally, tree decomposition on $B(H)$ gives circuit size $O((d+e) q^{\Delta(H)(\mathrm{tw}(B(H))+1)})$, independent of $r$.

### D2. Polynomial Reductions & Variable-Arity Mirage Audit (`[T1]` + `[T3]`)
- **Potts Partition Function:**
  - *Univariate/Bivariate* $Z_{\mathrm{Potts}}(G; q, y)$ (`[T1]` mirage): degree $\le |V|+|E|$ in $(q, y) \implies$ non-uniform circuit size $O((|V|+|E|)^2)$; cannot support `A(f)` slot extraction.
  - *Multivariate Edge-Weighted* $Z_{\mathrm{Potts}}(G'; 3, \{y_e\})$ (`[T1]` + `[T3]`): Explicit 6-vertex 3-coloring + weight-readout gadget ($y_e \in \{-1, X_{v,\alpha}-1\}$) yields $Z_{\mathrm{Potts}}(G'; 3, \{y_e\}) = 6\, Z_{K_2, 2}(X)$ (`err = 3.55e-15`), lifting `Z_{G,q}` circuit lower bounds $N^{\Omega((\log N)^{1/12})}$ to $Z_{\mathrm{Potts}}(G'; 3, \{y_e\})$ over $\mathrm{char}(\mathbb{F}) \notin \{2, 3\}$.
- **Matching Polynomial & Symmetric Matrix Reductions:**
  - *Univariate* $\mu(G; x)$ (`[T1]` mirage): $O(|V|)$ non-uniform circuits.
  - *Multivariate* $M(G; \{y_e\}, \{z_v\})$: Projects to $\mathrm{Haf}(G; \{y_e\})$ at $z_v=0$ ($\mathrm{Perm}_N$ on $K_{N,N}$, inheriting `oai_379_hc_perm_lb` over $\mathrm{char} \ne 2$). Over $\mathbb{F}_2$, symbolic check on $K_4$ confirms $\det(\mathrm{diag}(z_v) + Y_{\mathrm{sym}}) \equiv M(K_4; \{y_e^2\}, \{z_v\}) \pmod 2$ (Frobenius square on edge weights!).
  - *Symmetric Doubling* $S = \begin{pmatrix} 0 & B \\ B^T & 0 \end{pmatrix}$ (`[T1]` + `[T3]`): For the layered ABP matrix $B = I_N + A + z E_{N,1}$ of $Z_{P_d, q}$ ($N = (d-1)q + 2$), verified $\mathrm{Haf}(S) = \mathrm{Perm}(B) = 1 + z Z_{P_d, q}$ (`err = 0.0` at $N=4$, works in **all** characteristics including $\mathbb{F}_2$ for formula LB $N^{\Omega(\log\log N)}$!) and $\det(S) = (-1)^N (\det B)^2$ (`err = 1.67e-16`), giving $N^{\Omega(\log\log N)}$ border formula LB for symmetric $\det(X_{\mathrm{sym}})$ and symmetric $\mathrm{Perm}(X_{\mathrm{sym}})$ outside $\mathrm{char}=2$.
- **Immanants $\mathrm{Imm}_\lambda(X)$ (`[T1]` + `[T3]`):**
  - Exact ABP cycle-type isolation identity: on the layered ABP $B = I_N + A(X) + z E_{N, 1}$ of $Z_{P_d, q}$ (where every $1 \to N$ path has length $d$), every contributing permutation has exact cycle type $(d+1, 1^{N-d-1})$, giving:
    $$\mathrm{Imm}_\lambda(I_N + A(X) + z E_{N,1}) = \dim(\lambda) + z\,\chi_\lambda\big((d+1, 1^{N-d-1})\big)\, Z_{P_d, q}(X).$$
  - Verified to `< 1e-15` across **all 11 partitions** $\lambda \vdash 6$ on $Z_{P_3, 2}$ (nonzero for 8/11 shapes at $k=4$; shapes lacking a $k$-rim-hook such as staircase `[3,2,1]` at $k=4$ become nonzero upon 1-edge ABP padding to $k=5$). Thus over $\mathrm{char} = 0$, every partition family $\lambda \vdash N$ with $\chi_\lambda((k, 1^{N-k})) \ne 0$ for some $k = \Theta((\log N)^{1/3})$ (including `VBP`-easy near-determinants $(2, 1^{N-2}), (m, 1^{N-m})$!) inherits the $N^{\Omega(\log\log N)}$ degree-component border formula lower bound.
