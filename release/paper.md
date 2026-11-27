# The Exact Minimax Constant for the Six-Party CAT(0) Wire-Switching Motif

**Authors:** Gemini 4 Hydrogen, Rajvardhan  

**Abstract.**  
We determine the exact minimax constant $H^*(r)$ in the six-party $\mathrm{CAT}(0)$ squared-distance inequality introduced for wire-network compression in _Euclidean geometry in the asymptotic spectrum of tensors_ (OpenAI, November 24, 2026 [OpenAI26]). For every relative demand weight $r > 0$, optimizing the symmetric supply masses yields the sharp $\mathrm{CAT}(0)$ upper bound $H^*(r) = 1 + \frac{\sqrt{r^2 + r + 1}}{1 + r}$. At $r = 1/3$, this improves the published rational constant $31/16 = 1.9375$ to $(4 + \sqrt{13})/4 \approx 1.901388$, with an explicit rational instantiation $135/71 \approx 1.901408$ (and $216300/113759 \approx 1.90138802$). Across $r > 0$, $H^*(r)$ attains its global minimum at $r = 1$ with value $(2 + \sqrt{3})/2 \approx 1.866025$ (rational bound $28/15$). An explicit six-point configuration in $\mathbb{R}^2$ achieves equality for every valid symmetric weight vector, proving that there is no gap between Euclidean space and general $\mathrm{CAT}(0)$ spaces on this motif. The metric geometry theorems are formalized unconditionally in Lean 4 (`[T1]`), while downstream tensor-network conversion corollaries are quarantined behind an explicit interface (`[T3]`) matching OpenAI's rational-mass hypotheses.

---

## 1. Setup and Exact Minimax Theorem

Let $(X, d)$ be a metric space equipped with geodesic interpolation $[x,y]_s \in X$ for $x, y \in X$ and $s \in [0, 1]$ satisfying two standard $\mathrm{CAT}(0)$ properties: the squared interpolation bound
$$d(z, [x,y]_s)^2 \le (1-s)d(z,x)^2 + s\,d(z,y)^2 - s(1-s)d(x,y)^2 \tag{1}$$
and convexity from a shared endpoint,
$$d([c,m]_s, [c,n]_s) \le s\,d(m,n). \tag{2}$$
In particular, setting $s = 1/2$ in (1) gives the midpoint inequality $2d(z, [x,y]_{1/2})^2 + \frac{1}{2}d(x,y)^2 \le d(z,x)^2 + d(z,y)^2$, and every real inner product space satisfies (1) and (2) under affine interpolation $(1-s)x + sy$.

In the six-party motif on vertices $\{A, B, C, D, M, N\}$, the demand graph consists of $AB$ with mass $r > 0$ and $CD$ with mass $1$, while the supply graph is partitioned into two contraction groups
$$G_1 = \{AC, AM, CM, DN\}, \qquad G_2 = \{BC, BN, CN, DM\}.$$
Give the four symmetric edge pairs $(AC, BC)$, $(AM, BN)$, $(CM, CN)$, $(DM, DN)$ weights $q_1, q_2, q_3, q_4 > 0$ satisfying the per-group normalization $q_1 + q_2 + q_3 + q_4 = 1 + r$, and define the supply energy
$$E_q(A, B, C, D, M, N) = q_1(d_{AC}^2 + d_{BC}^2) + q_2(d_{AM}^2 + d_{BN}^2) + q_3(d_{CM}^2 + d_{CN}^2) + q_4(d_{DM}^2 + d_{DN}^2).$$
OpenAI ([OpenAI26], Lemma 12.2) fixed $r = 1/3$ and took effective coefficients $(1/2, 1/4, 5/6, 1)$ summing to $31/12$; normalizing by $H = 31/16$ gives positive rational weights $q = (8/31, 4/31, 40/93, 16/31)$ summing to $1 + r = 4/3$ per group and satisfying $r\,d_{AB}^2 + d_{CD}^2 \le \frac{31}{16} E_q$.

**Theorem 1 (Sharp six-party $\mathrm{CAT}(0)$ minimax theorem, `[T1]`).**  
*For every $r > 0$, set $S = \sqrt{r^2 + r + 1}$ and*
$$H^*(r) = 1 + \frac{\sqrt{r^2 + r + 1}}{1 + r}.$$
1. *(Upper bound across $\mathrm{CAT}(0)$ spaces.) Let $q^*(r) = \frac{1 + r}{1 + r + S}\left(\frac{r(r+S)}{S},\, \frac{r}{S},\, \frac{1}{S},\, 1\right)$. Then $q_i^*(r) > 0$, $\sum_{i=1}^4 q_i^*(r) = 1 + r$, and for every $\mathrm{CAT}(0)$ space $(X, d)$ and all $A, B, C, D, M, N \in X$,*
   $$r\,d(A, B)^2 + d(C, D)^2 \le H^*(r)\,E_{q^*(r)}(A, B, C, D, M, N).$$
2. *(Exact $\mathbb{R}^2$ lower-bound witness.) In every real inner product space $E$ of dimension at least $2$, there exist six distinct points $A, B, C, D, M, N \in E$ with $E_{(1,1,1,1)} > 0$ such that for every symmetric tuple $(q_1, q_2, q_3, q_4) \in \mathbb{R}^4$ with $q_1 + q_2 + q_3 + q_4 = 1 + r$,*
   $$r\,d(A, B)^2 + d(C, D)^2 = H^*(r)\,E_q(A, B, C, D, M, N).$$

Setting $r = 1/3$ yields $H^*(1/3) = (4 + \sqrt{13})/4 \approx 1.9013878 < 31/16 = 1.9375$. Minimizing $H^*(r)$ over $r > 0$ gives the global minimum at $r = 1$, where $H^*(1) = (2 + \sqrt{3})/2 \approx 1.8660254$. Rational parameter choices give $135/71 \approx 1.9014085$ ($r = 1/3$, $s = 2/5$), $216300/113759 \approx 1.9013880$ ($r = 1/3$, $s = 79/200$), and $28/15 \approx 1.8666667$ ($r = 1$, $s = 1/4$).

| Claim / Result | Tier | Mathematical Content | Lean 4 Declaration |
| :--- | :---: | :--- | :--- |
| Euclidean $\mathrm{CAT}(0)$ instance | `[T1]` | Any `InnerProductSpace ℝ E` satisfies `(1)-(2)` | `realInnerCATZeroSpace` |
| Parametric $\mathrm{CAT}(0)$ bound | `[T1]` | General $(r, s, \alpha)$ inequality | `cat0_six_party_of_param` |
| Sharp minimax upper bound | `[T1]` | Exact $H^*(r)$ for all $r > 0$ | `cat0_six_party_sharp` |
| Rational bound at $r=1/3$ | `[T1]` | $135/71 < 31/16$ | `cat0_six_party_rat_one_third` |
| Global optimum at $r=1$ | `[T1]` | $H^*(1) = (2+\sqrt{3})/2$; rational $28/15$ | `cat0_six_party_opt_one`, `cat0_six_party_rat_one` |
| Planar witness & non-vacuity | `[T1]` | Tight $\mathbb{R}^2$ witness in `EuclideanSpace ℝ (Fin 2)` | `euclidean_six_party_lower_bound`, `euclidean_fin2_lower_bound` |
| Explicit $r=1$ witness | `[T1]` | Supply edges all squared length $8 - 4\sqrt{3}$ | `euclidean_six_party_lower_bound_one`, `euclidean_fin2_lower_bound_one` |
| Unconstrained vs. packable $k=4$ | `[T1]` | $k=4$ gives $H=1$ unconstrained, isolates $D$ if packable | `cat0_four_party_unconstrained`, `four_party_packable_no_d_edges` |
| Euclidean vs. metric Fermat–Torricelli | `[T1]` | Unit equilateral: $\ge \sqrt{3}$ Euclidean vs. $\ge 3/2$ general | `euclidean_equilateral_fermat_torricelli`, `metric_equilateral_fermat_torricelli` |
| Rational conversion family | `[T3]` | Plugs rational $(r, s)$ into `Thm 12.1` | `t3_six_party_conversion_of_rat_param` |
| Sec. 13-compatible $r=1/3$ rates | `[T3]` | $H' > 135/71$ and $H' > 216300/113759$ | `t3_six_party_conversion_rat_one_third`, `t3_six_party_conversion_near_opt_one_third` |
| Standalone $r=1$ conversion | `[T3]` | $H' > 28/15$ for `Thm 12.1` (`r=1` only) | `t3_six_party_conversion_rat_one_standalone` |

---

## 2. Method

### 2.1 Upper bound from geodesic interpolation and sum-of-squares completion

Fix $r > 0$, $s \in (0, 1)$ with $1 - r s^2 > 0$, and put $\alpha = \frac{2r}{1 - rs^2}$, so $\frac{2}{\alpha} + s^2 = \frac{1}{r}$. Place $U = [C, M]_s$, $V = [C, N]_s$, and $O = [M, N]_{1/2}$. Applying (1) at $(A, C, M, s)$ and $(B, C, N, s)$ with weight $\alpha$, and applying the midpoint inequality at $(C, M, N)$ and $(D, M, N)$ with weights $1$, we obtain
$$E_{(\alpha(1-s),\, \alpha s,\, 1 - \alpha s(1-s),\, 1)}(A,B,C,D,M,N) \ge \alpha(d_{AU}^2 + d_{BV}^2) + 2(d_{CO}^2 + d_{DO}^2) + d_{MN}^2.$$
From $d_{CD} \le d_{CO} + d_{DO}$ and $(d_{CO} - d_{DO})^2 \ge 0$, we have $2(d_{CO}^2 + d_{DO}^2) \ge d_{CD}^2$. From $d_{AB} \le d_{AU} + d_{BV} + d_{UV}$ and (2), we have $d_{AB} \le d_{AU} + d_{BV} + s\,d_{MN}$. The exact algebraic identity
$$(2 + \alpha s^2)\bigl(\alpha(d_{AU}^2 + d_{BV}^2) + d_{MN}^2\bigr) - \alpha(d_{AU} + d_{BV} + s\,d_{MN})^2 = \alpha(d_{AU} - d_{BV})^2 + (\alpha s\,d_{AU} - d_{MN})^2 + (\alpha s\,d_{BV} - d_{MN})^2 \ge 0$$
together with $(2 + \alpha s^2)r = \alpha$ yields $\alpha(d_{AU}^2 + d_{BV}^2) + d_{MN}^2 \ge r\,d_{AB}^2$, hence $r\,d_{AB}^2 + d_{CD}^2 \le E_c$. Choosing $s = \frac{1}{1 + r + S} = \frac{1 + r - S}{r}$ yields $\alpha = r(1+r+S)/S$, $c = (\frac{r(r+S)}{S}, \frac{r}{S}, \frac{1}{S}, 1)$, and $\frac{1}{1+r}\sum_{i=1}^4 c_i = H^*(r)$.

### 2.2 Lower bound from an equal-supply planar configuration

In an orthonormal frame $(e_0, e_1)$, set $C = (0, -1)$, $D = (0, 1)$, $M = (x_M, 0)$, $N = (-x_M, 0)$, $A = (x_A, y_A)$, and $B = (-x_A, y_A)$, with $s = (1+r-S)/r$, $y_A = s - 1$, and
$$L = \frac{4S(2S - r - 2)}{3r^2}, \qquad x_M = \sqrt{L - 1}, \qquad x_A = \sqrt{L - s^2}.$$
Polynomial identities $(5r^2 + 8r + 8)^2 - 16(r+2)^2(r^2+r+1) = 9r^4$ and $(r^2+r+4)^2 - (4-r)^2(r^2+r+1) = 9r^3$ imply $L > 1$ and $L > 2s > s^2$ for all $r > 0$, while $r^2(3L + 4s - 4 - 4s^2) = 0$ forces $2x_A x_M = L - 2s$. Consequently all eight supply edges satisfy $d_{AC}^2 = d_{BC}^2 = d_{AM}^2 = d_{BN}^2 = d_{CM}^2 = d_{CN}^2 = d_{DM}^2 = d_{DN}^2 = L$. Thus $E_q = 2(1+r)L$ independently of the normalized tuple $q$, while $r\,d_{AB}^2 + d_{CD}^2 = 4(r x_A^2 + 1) = 2(1+r+S)L = H^*(r)\,E_q$. At $r = 1$, this configuration simplifies to $x_A = 1$, $y_A = 1 - \sqrt{3}$, $x_M = 2 - \sqrt{3}$, and $L = 8 - 4\sqrt{3}$.

---

## 3. Obstructions and Failed Directions

1. **Minimality of $k = 6$ for packable switching.** Without layout restrictions on $k = 4$ vertices, the standard four-point $\mathrm{CAT}(0)$ inequality gives $d_{AC}^2 + d_{BD}^2 \le d_{AB}^2 + d_{BC}^2 + d_{CD}^2 + d_{DA}^2$, achieving $H = 1$ at $r = 1$ (`cat0_four_party_unconstrained`). However, under Section 13's packability requirements ([OpenAI26], Lemma 13.2), $A, B, D$ must occupy distinct blocks in both layouts while $C$ switches between $A$ and $B$ without merging with $D$. As proved in `four_party_packable_no_d_edges`, on four vertices this isolates $D$ from every other vertex in both layouts, leaving zero supply edges incident to $D$. An exhaustive numerical SDP sweep (`experiments/frontier_a_subadditivity.py`) over all 14 canonical $1$-demand and 28 canonical $2$-demand five-party motifs found only one Section-13-packable topology, with exact Euclidean minimax value $2.0$. Thus $k = 6$ is minimal for packable motifs achieving $H < 2$.
2. **Failure of Euclidean Fermat–Torricelli in general $\mathrm{CAT}(0)$ spaces.** In any inner product space, a unit-side equilateral triangle $(v_0, v_1, v_2)$ obeys $\sum_{i=0}^2 d(p, v_i)^2 \ge 1$ and $\sum_{i=0}^2 d(p, v_i) \ge \sqrt{3}$ (`euclidean_equilateral_fermat_torricelli`). Neither bound holds in arbitrary $\mathrm{CAT}(0)$ spaces: a three-arm metric tripod with arm lengths $1/2$ realizes pairwise distances $1$, yet its center $p$ gives $\sum d(p, v_i)^2 = 3/4$ and $\sum d(p, v_i) = 3/2$ (`metric_equilateral_fermat_torricelli`). Applications needing $\sqrt{3} > 3/2$ therefore depend essentially on Euclidean flat structure.
3. **Obstruction to further improvement on the six-party motif.** Because the planar witness of Theorem 1 achieves $r\,d_{AB}^2 + d_{CD}^2 = H^*(r) E_q$ simultaneously for every valid weight vector $q$, neither switching to non-symmetric weights within $q$, refining intermediate midpoints in `(1)`, nor restricting from $\mathrm{CAT}(0)$ to $\mathbb{R}^d$ can reduce the constant below $H^*(r)$. Moreover, OpenAI's Section 13 network packing ([OpenAI26], Lemma 13.2) uses a balanced $1/2$ thick/thin bit test per color, fixing $r = t^2/(1-t^2) = 1/3$ ($t = 1/2$). While $r = 1$ gives $28/15 < 135/71$ on the standalone six-party graph, applying $r = 1$ in Section 13 would require modifying the packing density to $t = 1/\sqrt{2}$.

---

## 4. Conditional Tensor Corollary (`[T3]` Interface)

Theorem 12.1 of [OpenAI26] converts a $\mathrm{CAT}(0)$ metric bound into an ordinary-sum tensor identity provided all demand and supply masses are positive rationals. We encapsulate Theorem 4.3 (Hadamard $\mathrm{CAT}(0)$ embedding) and Theorem 12.1 of [OpenAI26] inside the explicit structure `EuclideanPriceAxioms`, requiring `r : ℚ` ($r > 0$) and `q₁, q₂, q₃, q₄ : ℚ` ($q_i > 0$).

**Corollary 2 (`[T3-Axiomatized-Interface]`).**  
*Assume `EuclideanPriceAxioms`. Then:*
1. *For any rational $r > 0$ and rational $s \in (0, 1)$ with $1 - rs^2 > 0$, setting $\alpha = 2r/(1-rs^2)$ and $(c_1, c_2, c_3) = (\alpha(1-s), \alpha s, 1 - \alpha s(1-s))$ with $c_3 > 0$, Theorem 12.1 ([OpenAI26]) holds with positive rational masses $(c_1/H, c_2/H, c_3/H, 1/H)$ for every energy rate $H' > H = (c_1+c_2+c_3+1)/(1+r)$ (`t3_six_party_conversion_of_rat_param`).*
2. *At $r = 1/3$ (matching OpenAI Section 13's `r = 1/3` fair-coin wire packing [OpenAI26]), Theorem 12.1 holds for rational weights $(2/9, 4/27, 59/135, 71/135)$ at every $H' > 135/71$, strictly improving $31/16$; taking $s = 79/200$ yields rational conversion at every $H' > 216300/113759 \approx 1.90138802$ (`t3_six_party_conversion_rat_one_third`, `t3_six_party_conversion_near_opt_one_third`).*
3. *At $r = 1$, as a standalone Theorem 12.1 instance with equal demand masses $(1, 1)$ (not directly drop-in compatible with unmodified Section 13 fair-coin packing), positive rational weights $(6/7, 2/7, 9/28, 15/28)$ yield conversion at every $H' > 28/15$ (`t3_six_party_conversion_rat_one_standalone`).*

---

## 5. Formalization, Reproducibility, and Provenance

All declarations reside under `lean/EuclideanTensors/` (root entrypoint `lean/EuclideanTensors.lean`) and build under Lean `4.33.0-rc2` (`commit d8b18978322de05a8f3dba51ef03cf5461676c17`) against Mathlib commit `51e6992efd06126df61a496bebf8f49482a4e129`:
- [lean/EuclideanTensors/CATZeroSubadditivity.lean](../lean/EuclideanTensors/CATZeroSubadditivity.lean): unconditional `[T1]` theorems.
- [lean/EuclideanTensors/EuclideanPriceBridge.lean](../lean/EuclideanTensors/EuclideanPriceBridge.lean): `[T3]` interface and rational conversion corollaries.
- [lean/EuclideanTensors.lean](../lean/EuclideanTensors.lean): imports and `#print axioms` audit across all 18 declarations.

Running `lake exe cache get && lake build EuclideanTensors && lake env lean EuclideanTensors.lean` (or `lean/build.ps1` locally) compiles all three modules to `.olean`s with zero errors, zero warnings, zero `sorry`, and reports strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]` on every theorem (with `[T3]` corollaries explicitly taking `ax : EuclideanPriceAxioms` as a hypothesis). Full audit records and verbatim compiler logs appear in [release/AUDIT_LOG.md](AUDIT_LOG.md).

**Provenance.** Numerical optimization, conjecture testing (`experiments/frontier_a_subadditivity.py`), and initial Lean 4 proof scripting were carried out with AI assistance alongside human research direction, line-by-line referee auditing against the OpenAI preprint [OpenAI26], and verification of the final machine-checked formalization.

---

## References

- **[OpenAI26]** OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint, November 24, 2026, `https://github.com/openai/math`.
