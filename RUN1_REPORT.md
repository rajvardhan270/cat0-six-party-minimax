# Run 1 Synthesis Report — Euclidean Tensor Geometry (Family 379)

*Workspace:* `C:\Users\Dell\.gemini\antigravity\scratch\ai-math-synthesis\euclidean-tensors\`  
*Protected siblings untouched:* `charslice/`, `nonabelian-dft/`, `graph-spectrum/`

---

## 1. Epistemic Quarantine Summary

- **`[T1-Unconditional]`:** Self-contained finite-dimensional metric/`CAT(0)`/Euclidean geometry, algebraic identities, Laplacian PSD minimax bounds, symplectic $\mathbb{F}_3$ checks, and Lean 4 proofs depending strictly on `[propext, Classical.choice, Quot.sound]`.
- **`[T2-Conditional]`:** Downstream statements inside OpenAI's formalized finite-dimensional Euclidean chart / `CAT(0)` Lean interface (`OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean`, `SpectralSpace.lean`, `SpectralDiagonal.lean`, `PlacedLabelCopy.lean`, `PriceOrdinary.lean` — pending human audit per `379.md`).
- **`[T3-Axiomatized-Interface]`:** Statements relying on OpenAI's unformalized Nov 24 theorems (`Thm 1.1` Hilbert-space prices, `Thm 1.2` spectral flats of every dimension, `Thm 3.1(2),(4)` exact star extension & Zariski closedness, `Thm 4.3` Hadamard completion, `Thm 12.1` fixed-motif tensor conversion, `oai_379_omega_nine_fourths` rectangular $\omega(F;a,b,c)$ / `Prop 8.1`, and `AC-08` quantitative Valiant bounds), encapsulated in Lean via `structure EuclideanPriceAxioms`.

---

## 2. Phase 1 — Live Wave & Anti-Scoop Summary

See [LIVE_PULSE.md](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/lit/LIVE_PULSE.md):
- **Scoop exclusions verified:**
  - Exact stabilizer rank $\chi(|T\rangle^{\otimes n}) \ge 2^{cn}$ (unspecified $c>0$): scooped by Liu & Zhou (`2611.01073v1`, Hexagon).
  - Exact & approximate fermionic Gaussian rank $\Omega(1.4^k)$ of $|M\rangle^{\otimes k}$ and border Gaussian rank of definite-parity non-Gaussian states: scooped by Reardon-Smith (`arXiv:2610.03699`) and Wei et al. (`arXiv:2610.02172`).
  - Sum-of-squares multiquadratic composition $\|\beta\|_2+o(1)$, partial-transpose rank of $I$, and noncommutative perm/det circuit LBs: scooped by Sra (`2611.01066v1`, Hexagon).
- **Structural insight verified:** By Fubini's theorem ($W(S) = \sqrt{\pi/2}\,\mathbb{E}[\max_S\langle g,\cdot\rangle - \min_S\langle g,\cdot\rangle]$), on any Euclidean flat a single tensor product of wires/diagonals never beats bipartite max-cut flattening. True breakthroughs live in non-Euclidean `CAT(0)` geometry, sums of terms with varying cuts, and multi-terminal orthogonal-simplex cuts.

---

## 3. Phase 2 — 4-Frontier Experimental Discoveries (All Scripts $\le 90\,\text{s}$)

Full details in [frontier_ab_summary.md](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_ab_summary.md) and [frontier_cd_summary.md](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_cd_summary.md).

1. **Frontier A (`[T1-Unconditional]`): Sharp Minimax Constant on OpenAI's Six-Party Motif** ([frontier_a_subadditivity.py](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_a_subadditivity.py), **64.68 s**)
   - Replicated OpenAI `Lem 12.2` ($31/16 = 1.9375$) across 40,000 random 6-point configs ($\mathbb{R}^5$, CAT(0) trees, $\mathbb{H}^3$, open-book glued 2-flats).
   - **Proved zero CAT(0)-vs-Euclidean gap:** exact minimax constant for every $r > 0$ is $H^*(r) = 1 + \frac{\sqrt{r^2+r+1}}{1+r}$.
   - **At $r = 1/3$:** $H^*(1/3) = \frac{4+\sqrt{13}}{4} \approx 1.901388 < \frac{31}{16}$; rational weights `(2/9, 4/27, 59/135, 71/135)` give **$135/71 \approx 1.901408 < 31/16$**.
   - **Global optimum ($r^* = 1$):** $H^*(1) = \frac{2+\sqrt{3}}{2} \approx 1.866025$ (rational **$28/15 \approx 1.866667$**), matched by an explicit 6-point planar $\mathbb{R}^2$ witness where all 8 supply edges have squared length $8 - 4\sqrt{3}$.
   - **Minimal $k$ classification ($k=4, 5$):** No $k=4$ or $k=5$ Section-13-packable switching motif achieves $H < 2$ (`k=6` is strictly minimal for packable switching), while unconstrained $k=4$ gives $H = 1$ ($r=1$).

2. **Frontier B (`[T1]` + `[T3]`): Odd-Cycle Tripod Bifurcation & Fubini No-Go** ([frontier_b_exponents.py](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_b_exponents.py), **11.15 s**)
   - Confirmed Fubini Euclidean-flat no-go on $K_3, K_4, C_4, C_5, K_4^{(3)}$.
   - **Even vs Odd Cyclic MM:** Even cycles $C_{2m}(n)$ have exact rank $n^{2m}$ (`[T1]`, vs $O(n^{9/4})$ circuits). Odd cycles $C_{2m+1}(n)$ strictly beat bipartite max-cut $2m$ via asymmetric $(2m-1, 1, 1)$ 3-collapse under `[T3]` rectangular $\omega$: $2m + \frac{1}{4(2m-1)}$ (giving **$49/12$** for $C_5$, **$121/20$** for $C_7$).
   - **Cliques & Structured MM:** Odd cliques/hypergraphs $K_5$ ($6.25 > 6$), $K_5^{(3)}$ ($145/16 = 9.0625 > 9$) beat max-cut (`[T3]`), whereas even $K_4, K_6, K_4^{(3)}, K_6^{(3)}$ show zero gap; $U_n, \mathrm{Sym}_n, \mathrm{Skew}_n, \mathrm{Comm}_n$ all have exponent $9/4$ (`[T3]`).

3. **Frontier C (`[T1]` + `[T3]`): Fermat–Torricelli CAT(0) Gap & Qutrit Magic Orbits** ([frontier_c_quantum.py](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_c_quantum.py), **27.51 s**)
   - **Exact small ranks (`[T1]`):** $\chi(|CCZ\rangle) = 2$ ($|CCZ\rangle \cong_{\mathrm{SLOCC}} |GHZ_3\rangle$), $\chi(|W_3\rangle) = 2$ (despite product tensor rank $3$, with Clifford projection giving non-root-of-unity Bloch phase $\cos\theta = 3/5 \implies 2^{\Omega(n)}$ under `[T3]`), qutrit $\chi(|S_3\rangle^{\otimes 2}) = 2$, $\chi(|T_3\rangle^{\otimes 2}) = 3$.
   - **Euclidean vs CAT(0) Fermat–Torricelli:** Euclidean equilateral triangle gives $\sum d(p,v_i)^2 \ge 1$ and $\sum d(p,v_i) \ge \sqrt{3}$, whereas general metric/CAT(0) tripods saturate at $3/4$ and $3/2$. Under `[T3]` `Thm 3.1(2),(4)` + $\mathbb{F}_3$ BFG normal form (2000/2000 trials verified), upgrades `arXiv:2605.28586`'s $\Omega(m/\log m)$ bound to **$3^{\Omega(m)}$** for all 4 qutrit magic orbits.

4. **Frontier D (`[T1]` + `[T3]`): Hypergraph No-Go & Immanant Cycle-Type Identity** ([frontier_d_valiant.py](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_d_valiant.py), **2.42 s**)
   - Proved orthogonal-simplex identity $\|a_C\|_2^2 = \sum_e \frac{s_e(r-s_e)}{r-1}$ and exact first-order mean-width derivative, plus a **sharp no-go** showing naive hypergraph `Lem 3.2` fails for $r \ge 3$ ($W(S_{r-1}) < r = g_F(1,\dots,1; S_{r-1})$).
   - Gave two positive resolutions: 2-edge selector projections (`err = 0.0`) and separating hypergraph incidence treewidth (`tw(B(H_r)) = 1`, $O(rq)$ formulas) from primal treewidth (`tw(P(H_r)) = r-1`).
   - Proved exact ABP cycle-type isolation identity $\mathrm{Imm}_\lambda(I_N + A(X) + z E_{N,1}) = \dim(\lambda) + z\,\chi_\lambda((d+1, 1^{N-d-1}))\,Z_{P_d, q}(X)$ (verified to `< 1e-15` across all 11 partitions of $S_6$) plus multivariate $q=3$ Potts (`err = 3.55e-15`) and symmetric $\mathrm{Haf}/\mathrm{det}$ ($S = \begin{pmatrix}0 & B \\ B^T & 0\end{pmatrix}$) $N^{\Omega(\log\log N)}$ reductions.

---

## 4. Phase 3 — Winner-Take-All Lean 4 Formalization

Per [SELECTION_SCORECARD.md](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/SELECTION_SCORECARD.md), Frontier A (`cat0_six_party_sharp`, rational `135/71 < 31/16`, optimal `(2+√3)/2`, matching inner-product `ℝ²` lower-bound witness, `k=4` packable impossibility, plus `[T1]` Euclidean vs metric Fermat–Torricelli bounds and `[T3]` `EuclideanPriceAxioms` network bridge) was formalized in Lean `4.33.0-rc2` (`Mathlib` rev `51e6992efd06126df61a496bebf8f49482a4e129`):

- **`[T1-Unconditional]` module:** [CATZeroSubadditivity.lean](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/lean/EuclideanTensors/CATZeroSubadditivity.lean)
- **`[T3-Axiomatized-Interface]` module:** [EuclideanPriceBridge.lean](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/lean/EuclideanTensors/EuclideanPriceBridge.lean)
- **Root axiom audit:** [EuclideanTensors.lean](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/lean/EuclideanTensors.lean) built cleanly via [build.ps1](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/lean/build.ps1) (`BUILD_SUCCESS`, exit code `0`, 0 errors, 0 warnings, 0 `sorry`), confirming all 15 theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (with `[T3]` downstream corollaries taking `ax : EuclideanPriceAxioms` explicitly).
