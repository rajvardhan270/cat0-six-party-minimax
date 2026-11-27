# Phase 2 Discovery Report — Frontiers A & B

**Scripts & Artifacts (all under `euclidean-tensors/experiments/`):**
- [frontier_a_subadditivity.py](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_a_subadditivity.py) — runtime **64.68 s** ($\le 90\text{ s}$)
- [frontier_a_results.json](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_a_results.json)
- [frontier_b_exponents.py](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_b_exponents.py) — runtime **11.15 s** ($\le 90\text{ s}$)
- [frontier_b_results.json](file:///C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/frontier_b_results.json)

---

## Executive Summary

1. **Frontier A (`[T1-Unconditional]` exact theorem, beats OpenAI Lemma 12.2 `31/16 = 1.9375`):**
   - **Zero CAT(0)-vs-Euclidean gap** on OpenAI's 6-party motif ($V=\{A,B,C,D,M,N\}$, demands $AB$ wt $r$, $CD$ wt $1$, supply groups $G_1=\{AC,AM,CM,DN\}$, $G_2=\{BC,BN,CN,DM\}$).
   - For **every** $r > 0$, the exact minimax constant in **both** Euclidean space $\mathbb{R}^d$ and **all** complete $\mathrm{CAT}(0)$ spaces is identically:
     $$H^*(r) = 1 + \frac{\sqrt{r^2 + r + 1}}{1 + r} = 1 + \sqrt{1 - \frac{r}{(1+r)^2}}.$$
   - At OpenAI's packing value $r = 1/3$ ($t = 1/2$):
     $$H^*(1/3) = \frac{4 + \sqrt{13}}{4} \approx 1.9013878189 < \frac{31}{16} = 1.9375.$$
     Even with **pure rational weights** ($s_1 = 2/5$, $\alpha = 50/71$, $c = (30/71,\, 20/71,\, 59/71,\, 1)$), a 5-line Lemma 4.4 `(4.3)-(4.4)` proof achieves $H = 135/71 \approx 1.90140845$ (plug-and-play replacement in Theorem 12.1 / Lemma 12.2).
   - Minimizing over $r > 0$ (or $t \in (0,1)$ with $r = t^2/(1-t^2)$) gives the **global minimax optimum** at $r^* = 1$ ($t^* = 1/\sqrt{2}$):
     $$H^*(1) = \frac{2 + \sqrt{3}}{2} = 1 + \frac{\sqrt{3}}{2} \approx 1.8660254038$$
     (and rational $s_1 = 1/4$ gives $H = 28/15 \approx 1.866667$).
   - **Exhaustive $k=4, 5$ Classification (`[T1-Unconditional]`):**
     - Under **Section-13 packability** (fixed terminals $A, B, D$ remain separated across layouts $\mathcal{P}_1, \mathcal{P}_2$, and $D$ never merges with $A, B, C$), **no** $k=4$ (`packable=0`) or $k=5$ (`packable=1`, $\min H = 2.000000$) motif achieves $H < 2$ even in Euclidean PSD! OpenAI's $k=6$ is strictly minimal for packable switching.
     - Under **unconstrained** 2-layout switching (where both endpoints of $CD$ may swap between $A$ and $B$), $k=4$ already achieves $H = 1.0$ (at $r=1$) and $H = 1.5$ (at $r=1/3$) via the 4-point CAT(0) quadrilateral inequality `(4.5)` ($G_1=\{01,23\}, G_2=\{03,12\}, D=\{02,13\}$).

2. **Frontier B (`[T1]` Fubini/flattening/upper bounds + `[T3]` tripod/rectangular $\omega$ lower bounds):**
   - **Fubini No-Go Verified (`[T1]`):** On Euclidean flats, $K_3$ gives $2$ ($n^2$), regular tetrahedron $K_4$ gives $6 / 1.824520 = 3.288536 < 4$ (strictly weaker than `2|2` flattening $n^4$, attained on the 1D flat), square $C_4$ gives $4/2 = 2 < 4$ (1D flat $\{1,3\}|\{2,4\}$ gives $4$), and regular pentagon $C_5$ gives $5/2.5 = 2 < 4$ (1D flat gives $4$).
   - **Odd-Order Tripod Bifurcation (`[T3]` via `Prop 8.1` / `379.md` rectangular $\omega$):**
     - **Even cycles $C_{2m}(n)$:** Bipartite alternating cut gives $\widetilde{R}(C_{2m}(n)) = R(C_{2m}(n)) = n^{2m}$ **exact** (while arithmetic circuit size is $O(n^{9/4})$ — a sharp tensor-rank vs circuit gap).
     - **Odd cycles $C_{2m+1}(n)$ ($k=5, 7, 9$):** Alternating independent 3-collapse $S_1=\{1,3,\dots,2m-1\}, S_2=\{2,4,\dots,2m\}, S_3=\{2m+1\}$ reduces $C_{2m+1}(n)$ to $T_{n^{2m-1}, n, n}$, where `Prop 8.1` asymmetric tripod $(a_1, a_2, a_3) = (1, 1, \frac{1}{4m-1})$ gives:
       $$\log_n \widetilde{R}(C_{2m+1}(n)) \ge \omega(F; 2m-1, 1, 1) = 2m + \frac{1}{4(2m-1)} > 2m = \text{max-cut}.$$
       Specifically: **$C_5(n)$ has $\log_n \widetilde{R}(C_5(n)) \ge \frac{49}{12} = 4.083333\dots$** (vs max-cut $4$, and explicit bilinear contraction upper bound $R(T_n)^2 \le n^{9/2} = n^{4.5}$); **$C_7(n)$ has $\ge \frac{121}{20} = 6.05$** (vs max-cut $6$, upper bound $n^{27/4} = n^{6.75}$); **$C_9(n)$ has $\ge \frac{225}{28} \approx 8.035714$** (vs max-cut $8$, upper bound $n^9$).
     - **Cliques $K_k(n)$ & 3-Uniform Hypergraphs $K_k^{(3)}(n)$:** Odd $k$ ($K_5$: $6.25 > 6$; $K_7$: $12.25 > 12$; $K_5^{(3)}$: $145/16 = 9.0625 > 9$; $K_7^{(3)}$: $30.125 > 30$) strictly beat bipartite max-cut via asymmetric $(m, m, 1)$ 3-collapse; **even $k$ ($K_4, K_6, K_4^{(3)}, K_6^{(3)}$) yield zero improvement over bipartite max-cut** (`[T1]`/`[T3]` honest negative result).
     - **Structured MM ($U_n$, $\mathrm{Sym}_n$, $\mathrm{Skew}_n$, $\mathrm{Comm}_n$):** All embed $T_{\lfloor n/3\rfloor}$ or $T_{\lfloor n/2\rfloor}$ as restrictions inside $T_n^{\oplus 2}$, so all share exact asymptotic exponent $9/4$ (`[T3]`).

---

## Detailed Results: Frontier A

### A1. Replication of OpenAI Lemma 12.2 (`31/16 = 1.9375`)
Tested across $10{,}000$ random 6-point configurations per geometry (`r = 1/3`, `c = (1/2, 1/4, 5/6, 1)`):

| Geometry ($N = 10{,}000$) | Max Observed Ratio | Min Slack `(4.4)_U` | Min Slack `(4.4)_V` | Min Slack `(4.3)_C` | Min Slack `(4.3)_D` | Min Slack `UV <= MN/3` | Min Final Slack |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Euclidean $\mathbb{R}^5$ | $1.372190$ | $-1.0\times 10^{-14}$ | $-9.1\times 10^{-15}$ | $-2.0\times 10^{-14}$ | $-2.1\times 10^{-14}$ | $-4.4\times 10^{-16}$ | $5.168369$ |
| $\mathrm{CAT}(0)$ Metric Trees | $1.880931$ | $-2.4\times 10^{-14}$ | $-2.2\times 10^{-14}$ | $-1.2\times 10^{-13}$ | $-6.4\times 10^{-14}$ | $-1.8\times 10^{-15}$ | $0.323399$ |
| Hyperbolic $\mathbb{H}^3$ | $1.475575$ | $2.45\times 10^{-5}$ | $6.30\times 10^{-5}$ | $2.09\times 10^{-4}$ | $1.05\times 10^{-5}$ | $3.07\times 10^{-5}$ | $3.100354$ |
| Open-Book Glued 2-Flats | $1.729797$ | $-9.2\times 10^{-15}$ | $-8.8\times 10^{-15}$ | $-1.7\times 10^{-14}$ | $-2.1\times 10^{-14}$ | $-5.6\times 10^{-16}$ | $0.781744$ |

All intermediate `(4.3)-(4.4)` steps and geodesic convexity `UV <= MN/3` hold within floating-point tolerance ($\sim 10^{-14}$) across all 40,000 configurations.

### A2. Exact Minimax Theorem for OpenAI's 6-Party Motif (`[T1-Unconditional]`)

**Theorem (Sharp Six-Party $\mathrm{CAT}(0)$ Constant).** For every $r > 0$, let
$$s = \frac{1 + r - \sqrt{r^2 + r + 1}}{r} \in (0, 1), \qquad \alpha = \frac{2r}{1 - r s^2},$$
and define positive symmetric coefficients $(c_1, c_2, c_3, c_4) = (\alpha(1-s),\, \alpha s,\, 1 - \alpha s(1-s),\, 1)$ (giving rational masses $q_e = (1+r)\frac{c_e}{c_1+c_2+c_3+c_4}$ summing to $1+r$ per group). Then:
1. **$\mathrm{CAT}(0)$ Upper Bound:** Putting $U = [C, M]_s$, $V = [C, N]_s$, $O = [M, N]_{1/2}$, Equations `(4.3)`–`(4.4)`, geodesic convexity $UV \le s\,MN$, and Cauchy–Schwarz with exact equality $r(2/\alpha + s^2) = 1$ prove that for **every** 6 points in **any** complete $\mathrm{CAT}(0)$ space:
   $$r\,AB^2 + CD^2 \le H^*(r)\sum_{e \in G_1 \cup G_2} q_e d_e^2, \qquad H^*(r) = 1 + \frac{\sqrt{r^2 + r + 1}}{1 + r}.$$
2. **Matching Euclidean $\mathbb{R}^2$ Lower Bound (Zero CAT(0)-vs-Euclidean Gap):**
   By block-diagonalizing $H L_q - L_{\mathrm{dem}}(r) \succeq 0$ under $(A,M)\leftrightarrow(B,N)$ into a $2\times 2$ antisymmetric block and a $3\times 3$ symmetric block, the Euclidean SDP optimum equals $H^*(r)$ identically. Explicitly, there is a single 6-point planar configuration in $\mathbb{R}^2$ ($C=(0,-1), D=(0,1), M=(x_M,0), N=(-x_M,0), A=(x_A, y_A), B=(-x_A, y_A)$) with all four supply pair-sums equal ($AC^2+BC^2 = AM^2+BN^2 = CM^2+CN^2 = DM^2+DN^2$) that attains $(r AB^2 + CD^2) / \sum q_e d_e^2 = H^*(r)$ for **every** valid weight assignment $q$.

| Regime | $H_{\text{OAI}}$ | $H_{\text{Euc}}$ (SDP & Block) | $H_{\text{CAT(0)}}$ (`Lem 4.4`) | Exact Formula | Adversarial Tree / $\mathbb{H}^3$ / Open-Book Max $H$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $r = 1/3$ ($t=1/2$) | $1.93750000$ | $1.90138782$ | $1.90138782$ | $\frac{4 + \sqrt{13}}{4} \approx 1.90138782$ | $1.90138782$ / $1.90138782$ / $1.90138782$ |
| $r^* = 1$ ($t=1/\sqrt{2}$) | — | $1.86602540$ | $1.86602540$ | $\frac{2 + \sqrt{3}}{2} \approx 1.86602540$ | $1.86602540$ / $1.86602540$ / $1.86602540$ |

*Note on the 6-point 4-point relaxation (`cat0_4pt_relax_max_H`):* Optimizing over abstract 6-point distance matrices constrained only by triangle inequalities + 4-point inequalities `(4.5)` (without geodesic midpoints $U, V, O$) gives $1.954491$ at $r=1/3$ and $2.024296$ at $r=1$. This shows that `(4.5)` alone on 6 points is strictly weaker than full $\mathrm{CAT}(0)$ (which guarantees midpoints satisfying `(4.3)`–`(4.4)`).

### A3. $k=4, 5, 7, 8$ Switching Motifs & $H(t)$ Curve
- **$k=4$ (4 1-demand, 4 2-demand canonical motifs):**
  - 1-demand: $\min H_{\text{Euc}} = 2.0$.
  - 2-demand unconstrained: $\min H_{\text{Euc}} = 1.0$ (at $r=1$, the 4-point quadrilateral `G1={01,23}, G2={03,12}, D={02,13}` matching CAT(0) eq `(4.5)`) and $1.5$ at $r=1/3$.
  - 2-demand Section-13-packable: **0** packable motifs exist ($\min H = \infty$).
- **$k=5$ (14 1-demand, 28 2-demand canonical motifs):**
  - 1-demand: $\min H_{\text{Euc}} = 2.0$.
  - 2-demand unconstrained: $\min H_{\text{Euc}} = 1.0$ (at $r=1$, extending the $k=4$ quadrilateral) and $1.5$ at $r=1/3$.
  - 2-demand Section-13-packable: **1** packable motif exists, achieving $\min H_{\text{Euc}} = 2.000000$ (never $< 2$).
- **$k=7, 8$ Symmetric Extensions:** Adding an extra vertex $K$ to $D$'s group ($k=7$) or splitting $AB$ into two parallel demands ($k=8$) yields the exact same Euclidean optimum $1.901388$ at $r=1/3$ and $1.866025$ at $r=1$ (no gain over $k=6$).
- **$H(t)$ Packing Curve ($r = t^2/(1-t^2)$):** Monotonically decreases from $2$ ($t=0$) to the unique minimum $\frac{2+\sqrt{3}}{2} \approx 1.866025$ at $t^* = 1/\sqrt{2} \approx 0.707107$ ($r=1$), then rises again ($1.877268$ at $t=0.8$).

---

## Detailed Results: Frontier B

### B1. Fubini No-Go Sanity Check on Euclidean Flats (`[T1-Unconditional]`)
- `K_3` (equilateral triangle): $W = 1.500000$ (MC $1.49816 \pm 0.00176$) $\implies$ ratio $= 2.000000$ ($=$ max-cut $2$).
- `K_4` (regular tetrahedron): $W = 1.824520$ (MC $1.82382 \pm 0.00175$) $\implies$ ratio $= 3.288536 < 4$ (`2|2` flattening $= 4$; 1D flat optimizer $= 4.00014$).
- `C_4` (unit square): $W = 2.000000$ (MC $1.99868 \pm 0.00239$) $\implies$ ratio $= 2.000000 < 4$ (1D `{1,3}|{2,4}` flat optimizer $= 4.00014$).
- `C_5` (regular pentagon): $W = 2.500000$ (MC $2.49513 \pm 0.00292$) $\implies$ ratio $= 2.000000 < 4$ (1D flat optimizer $= 4.00021$).
- `K_4^{(3)}` (regular tetrahedron): sum of 4 triangle widths $= 6.0 \implies$ ratio $= 3.288536 < 4$ (`2|2` flattening $= 4$).

### B2. Cyclic Matrix Multiplication $C_k(n)$: Exact Tensor Rank vs Tripod Collapse (`[T1]` / `[T3]`)

| Tensor | Max-Cut (`[T1]`) | `Cor 1.3` 3-Collapse (`[T3]`) | `Prop 8.1` / $\omega_{\text{rect}}$ 3-Collapse (`[T3]`) | Optimal 3-Wires & Arms | Tensor-Rank UB (`[T1]`/`[T3]`) | Arithmetic Circuit UB |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| $C_3(n) = T_n$ | $2$ | $9/4 = 2.25$ | $9/4 = 2.250000$ | $(1,1,1),\ [1,1,1]$ | $9/4 = 2.25$ | $9/4$ |
| $C_4(n)$ | $4$ | $4$ | $4.000000$ | $(2,2,0)$ | **$4$ (exact!)** | $9/4$ |
| $C_5(n)$ | $4$ | $4$ | **$49/12 \approx 4.083333$** | $(3,1,1),\ [1,1,1/5]$ | $9/2 = 4.50$ | $9/4$ |
| $C_6(n)$ | $6$ | $6$ | $6.000000$ | $(4,2,0)$ | **$6$ (exact!)** | $9/4$ |
| $C_7(n)$ | $6$ | $6$ | **$121/20 = 6.050000$** | $(5,1,1),\ [1,1,1/9]$ | $27/4 = 6.75$ | $9/4$ |
| $C_8(n)$ | $8$ | $8$ | $8.000000$ | $(6,2,0)$ | **$8$ (exact!)** | $9/4$ |
| $C_9(n)$ | $8$ | $8$ | **$225/28 \approx 8.035714$** | $(7,1,1),\ [1,1,1/13]$ | $9.00$ | $9/4$ |

- **Key negative results on $k$-stars & `Cor 1.3`:**
  - `Cor 1.3` ($\max\{ab,bc,ca,(abc)^{3/4}\}$) **never** beats bipartite max-cut on $C_k$ for $k \ge 4$. Only the asymmetric `Prop 8.1` tripod ($a_1=a_2=1, a_3 = 1/(4m-1)$) / rectangular $\omega(F; 2m-1, 1, 1)$ breaks the $2m$ barrier for odd cycles $C_{2m+1}$.
  - Equal-arm $k$-star hypothetical $D^*_k = k - 1/k$ gives $2k/(k-1/k) \in [2.025, 2.133]$ for $k \ge 4$, far weaker than flattening!
  - Even cycles $C_{2m}(n)$ (balanced or unbalanced) have exact asymptotic rank $n^{\sum a_i}$ from alternating bipartite flattening alone, contrasting sharply with $O(n^{9/4})$ arithmetic circuit complexity.

### B3. Cliques, Structured Matrix Multiplication & Hypergraphs (`[T1]` / `[T3]`)
- **Cliques $K_k(n)$:**
  - **Negative for even $k$:** $K_4$ (`max-cut = 4`, 3-collapse $(2,2,1) \implies \omega(2,2,1)=4$, vertex-peeling UB $5.25$) and $K_6$ (`max-cut = 9`, 3-collapse $= 9$, UB $14.25$) yield **zero gap** over flattening.
  - **Positive $+1/4$ gap for odd $k \ge 5$:** $K_5$ (`max-cut = 6`, $(2,2,1)$ collapse $\implies \omega(4,2,2) = 25/4 = 6.25 > 6$); $K_7$ (`max-cut = 12`, $(3,3,1)$ collapse $\implies \omega(9,3,3) = 12.25 > 12$).
- **3-Uniform Hypergraphs $K_k^{(3)}(n)$:**
  - **Negative for even $k$:** $K_4^{(3)}$ has exact exponent $4$ (`2|2` cut $=$ trivial); $K_6^{(3)}$ gives $18 = \text{max-cut}$ (zero gap).
  - **Positive for odd $k \ge 5$:** $K_5^{(3)}$ under $(2,2,1)$ collapse restricts to $T_{n^4, n, n} \otimes \Delta_3(n^4)$, giving exponent $4 + \omega(4,1,1) = 145/16 = 9.0625 > 9$ (`max-cut`); $K_7^{(3)}$ under $(3,3,1)$ collapse gives $9 + \omega(18,3,3) = 30.125 > 30$ (`max-cut`).
- **Structured MM ($U_n$, $\mathrm{Sym}_n$, $\mathrm{Skew}_n$, $\mathrm{Comm}_n$):**
  - Block embeddings $T_{\lfloor n/3\rfloor} \le_{\text{res}} U_n \le_{\text{res}} T_n$ and $T_{\lfloor n/2\rfloor} \le_{\text{res}} \mathrm{Sym}_n, \mathrm{Skew}_n, \mathrm{Comm}_n \le_{\text{res}} T_n^{\oplus 2}$ force exact asymptotic exponent $\omega_F = 9/4$ (`[T3]`). Exact small-$n$ mode flattening ranks verified in Python (`U_2`: `[3,3,3]`, `U_3`: `[6,6,6]`, `Comm_2`: `[3,3,3]`, `Comm_3`: `[8,8,8]`).

---

## Epistemic Tagging & Next Phase Targets
- **`[T1-Unconditional]`:** Exact closed-form 6-party CAT(0) proof of $H^*(r) = 1 + \frac{\sqrt{r^2+r+1}}{1+r}$ (including $H^*(1/3) = \frac{4+\sqrt{13}}{4}$, rational $135/71 < 31/16$, and global optimum $H^*(1) = \frac{2+\sqrt{3}}{2}$); explicit 2D planar lower-bound witness; exhaustive $k=4, 5$ packability classification; Fubini No-Go checks; $C_{2m}$ exact exponent $= 2m$; explicit odd-$C_{2m+1}$ upper bounds $9m/4$. (Prime candidate for clean Lean 4 formalization in Phase 3!).
- **`[T3-Axiomatized-Interface]`:** Lower bounds on $C_{2m+1}$ ($49/12, 121/20, 225/28$), odd cliques $K_{2m+1}$ ($+1/4$ gap), odd hypergraphs $K_5^{(3)}, K_7^{(3)}$, and structured MM exponents $= 9/4$, which depend on OpenAI's rectangular $\omega(F; a, b, c)$ / `Prop 8.1` (`oai_379_omega_nine_fourths.txt`, `379.md`).
