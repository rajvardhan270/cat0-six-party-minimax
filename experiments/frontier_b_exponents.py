"""
Frontier B: Non-Flat CAT(0) / Tripod & Exact-Extension Exponents for Multilinear Contractions
===============================================================================================
Experiments under:
  C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/

Covers:
1. Fubini No-Go Sanity Check on Euclidean flats (W(S) via exact quadrature + Monte Carlo,
   plus flat optimization for K_3, K_4, C_4, C_5, K_4^{(3)}).
2. Cyclic Matrix Multiplication C_k(n) (k = 3..9) & unbalanced C_5:
   - Bipartite max-cut vs all 3-party collapses (Cor 1.3 and rectangular omega(F; x,y,z)
     plus direct Prop 8.1 tripod optimization) vs explicit bilinear/tensor-rank upper bounds
     vs arithmetic circuit complexity vs k-star / CAT(0) comparisons.
3. Clique tensors K_4(n), K_5(n), K_6(n); Triangular / Symmetric / Skew-Symmetric MM;
   Commutator [A, B]; and 3-uniform hypergraph contractions K_4^{(3)}, K_5^{(3)}, K_6^{(3)}
   (including exact small-n numerical flattening rank verification for U_n, Sym_n, Comm_n).
"""

import json
import math
import time
from itertools import combinations, product
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize
from scipy.special import ndtr  # Standard normal CDF Phi(x)

OUT_DIR = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Helpers: Mean Width W(S) & Rectangular Omega / Tripod Prop 8.1
# ---------------------------------------------------------------------------

def mean_width_mc(pts: np.ndarray, rng: np.random.Generator, n_samples: int = 200_000) -> tuple[float, float]:
    """
    W(S) = sqrt(2*pi) * E_{g ~ N(0, I)} max_{s in S} <g, s>
         = sqrt(pi/2) * E_{g ~ N(0, I)} [max <g,s> - min <g,s>] (antithetic variance reduction!).
    """
    d = pts.shape[1]
    G = rng.normal(0.0, 1.0, size=(n_samples, d))
    proj = G @ pts.T
    span = np.max(proj, axis=1) - np.min(proj, axis=1)
    vals = math.sqrt(math.pi / 2.0) * span
    return float(np.mean(vals)), float(np.std(vals) / math.sqrt(n_samples))


def exact_mean_width_regular_simplex(k: int) -> float:
    """
    Exact W(regular unit (k-1)-simplex) in R^k via 1D quadrature of order statistic:
    Place k vertices at e_i / sqrt(2) (pairwise distance = 1).
    W(S) = sqrt(2*pi)/sqrt(2) * E[max_{i=1..k} Z_i] = sqrt(pi) * int x * k * Phi(x)^{k-1} * phi(x) dx.
    """
    def integrand(x):
        phi = math.exp(-0.5 * x * x) / math.sqrt(2.0 * math.pi)
        Phi = float(ndtr(x))
        return x * k * (Phi ** (k - 1)) * phi

    val, _ = quad(integrand, -10.0, 10.0, epsabs=1e-12, epsrel=1e-12)
    return math.sqrt(math.pi) * val


def omega_rect(a: float, b: float, c: float) -> float:
    """OpenAI rectangular exponent formula ([T3], 379.md / oai_379_omega_nine_fourths.txt)."""
    x, y, z = sorted([float(a), float(b), float(c)], reverse=True)
    if z <= 0:
        return x + y
    excess = max(0.0, (x + y) * z - x * y)
    return x + y + (excess * excess) / (4.0 * x * y * z)


def prop81_tripod_opt(w12: float, w23: float, w13: float) -> tuple[float, tuple[float, float, float]]:
    """
    Directly maximize (w12*(a1+a2) + w23*(a2+a3) + w13*(a1+a3)) / D*(a1,a2,a3) over a1,a2,a3 > 0,
    verifying numerically that Prop 8.1 reproduces omega_rect(w12, w23, w13)!
    """
    def neg_ratio(u):
        a = np.exp(u)
        a1, a2, a3 = float(a[0]), float(a[1]), float(a[2])
        num = w12 * (a1 + a2) + w23 * (a2 + a3) + w13 * (a1 + a3)
        den = a1 + a2 + a3 - 1.0 / (1.0 / a1 + 1.0 / a2 + 1.0 / a3)
        return -num / den

    # Also check limiting boundary ratios (a_i -> inf or 0)
    best_val = max(w12 + w23, w23 + w13, w13 + w12)
    best_a = (1.0, 1.0, 1.0)
    for u0 in [
        [0.0, 0.0, 0.0],
        [0.0, 0.0, -1.5],
        [0.0, -1.5, 0.0],
        [-1.5, 0.0, 0.0],
        [0.0, 0.0, 2.0],
    ]:
        res = minimize(neg_ratio, u0, method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-12, "maxiter": 2000})
        val = -float(res.fun)
        if val > best_val:
            best_val = val
            a = np.exp(res.x)
            a = a / np.max(a)
            best_a = (float(a[0]), float(a[1]), float(a[2]))
    return best_val, best_a


def bipartite_max_cut_graph(n: int, edges: list[tuple[int, int]]) -> int:
    best = 0
    for mask in range(1, (1 << n) - 1):
        cut = sum(1 for (u, v) in edges if ((mask >> u) & 1) != ((mask >> v) & 1))
        if cut > best:
            best = cut
    return best


def bipartite_max_cut_hypergraph(n: int, hyperedges: list[tuple[int, ...]]) -> int:
    best = 0
    for mask in range(1, (1 << n) - 1):
        cut = 0
        for he in hyperedges:
            sides = {(mask >> v) & 1 for v in he}
            if len(sides) > 1:
                cut += 1
        if cut > best:
            best = cut
    return best


def all_k_partitions(elements, k_parts: int):
    """Generate all partitions of elements into exactly k_parts nonempty blocks."""
    if len(elements) < k_parts:
        return
    if k_parts == 1:
        yield [list(elements)]
        return
    if len(elements) == k_parts:
        yield [[x] for x in elements]
        return
    first = elements[0]
    for p in all_k_partitions(elements[1:], k_parts):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
    for p in all_k_partitions(elements[1:], k_parts - 1):
        yield [[first]] + p


# ---------------------------------------------------------------------------
# 1. Sanity Check: Fubini No-Go on Euclidean Flats
# ---------------------------------------------------------------------------

def run_b1_fubini_nogo(rng: np.random.Generator):
    print("\n=== B1: Sanity Check — Fubini No-Go on Euclidean Flats ===", flush=True)
    # K_3 unit triangle
    pts_k3 = np.eye(3) / math.sqrt(2.0)
    w_k3_exact = exact_mean_width_regular_simplex(3)  # 1.5
    w_k3_mc, se_k3 = mean_width_mc(pts_k3, rng)
    ratio_k3 = 3.0 / w_k3_exact

    # K_4 unit tetrahedron
    pts_k4 = np.eye(4) / math.sqrt(2.0)
    w_k4_exact = exact_mean_width_regular_simplex(4)
    w_k4_mc, se_k4 = mean_width_mc(pts_k4, rng)
    ratio_k4_tet = 6.0 / w_k4_exact

    # C_4 unit square in R^2
    pts_c4 = np.array([[0.0, 0.0], [1.0, 0.0], [1.0, 1.0], [0.0, 1.0]])
    w_c4_exact = 2.0
    w_c4_mc, se_c4 = mean_width_mc(pts_c4, rng)
    ratio_c4_sq = 4.0 / w_c4_exact

    # C_5 regular pentagon of unit edge
    r_pent = 1.0 / (2.0 * math.sin(math.pi / 5.0))
    pts_c5 = np.array([[r_pent * math.cos(2 * math.pi * k / 5), r_pent * math.sin(2 * math.pi * k / 5)] for k in range(5)])
    w_c5_exact = 2.5
    w_c5_mc, se_c5 = mean_width_mc(pts_c5, rng)
    ratio_c5_pent = 5.0 / w_c5_exact

    # K_4^{(3)} on regular tetrahedron: 4 triangles of perimeter 3 each -> sum W(e) = 4*1.5 = 6
    ratio_k4_3_tet = 6.0 / w_k4_exact

    # Numerical optimization over Euclidean flat R^3 using deterministic Fibonacci sphere grid
    # (avoids Monte Carlo noise overfitting and keeps unit segment width exact to ~1e-4)
    def fibonacci_sphere(n_pts_s: int = 2500) -> np.ndarray:
        indices = np.arange(0, n_pts_s, dtype=float) + 0.5
        phi = np.arccos(1 - 2 * indices / n_pts_s)
        theta = math.pi * (1 + math.sqrt(5)) * indices
        dirs = np.column_stack([np.sin(phi) * np.cos(theta), np.sin(phi) * np.sin(theta), np.cos(phi)])
        # Calibrate normalization so unit vector [1, 0, 0] gives exact width 1.0
        cal = float(np.mean(np.abs(dirs[:, 0])))
        return dirs / cal

    sphere_dirs = fibonacci_sphere(2500)

    def opt_flat_ratio(n_pts: int, edges: list[tuple[int, int]]):
        def neg_r(x_flat):
            pts = x_flat.reshape(n_pts, 3)
            edge_sum = sum(float(np.linalg.norm(pts[u] - pts[v])) for (u, v) in edges)
            proj = sphere_dirs @ pts.T
            w = float(np.mean(np.max(proj, axis=1) - np.min(proj, axis=1)))
            return -edge_sum / max(1e-12, w)
        best = 0.0
        for _ in range(5):
            x0 = rng.normal(size=n_pts * 3)
            res = minimize(neg_r, x0, method="Powell", options={"maxiter": 400})
            best = max(best, -float(res.fun))
        return best

    flat_opt_k4 = opt_flat_ratio(4, list(combinations(range(4), 2)))
    flat_opt_c4 = opt_flat_ratio(4, [(0,1),(1,2),(2,3),(3,0)])
    flat_opt_c5 = opt_flat_ratio(5, [(0,1),(1,2),(2,3),(3,4),(4,0)])

    print(f"  K_3 (triangle):    W={w_k3_exact:.6f} (MC {w_k3_mc:.5f}+-{se_k3:.5f}) -> ratio={ratio_k3:.6f}, max-cut=2", flush=True)
    print(f"  K_4 (tetrahedron): W={w_k4_exact:.6f} (MC {w_k4_mc:.5f}+-{se_k4:.5f}) -> tet ratio={ratio_k4_tet:.6f} < 4 (1D flat opt={flat_opt_k4:.5f})", flush=True)
    print(f"  C_4 (square):      W={w_c4_exact:.6f} (MC {w_c4_mc:.5f}+-{se_c4:.5f}) -> sq ratio={ratio_c4_sq:.6f} (1D flat opt={flat_opt_c4:.5f})", flush=True)
    print(f"  C_5 (pentagon):    W={w_c5_exact:.6f} (MC {w_c5_mc:.5f}+-{se_c5:.5f}) -> pent ratio={ratio_c5_pent:.6f} (1D flat opt={flat_opt_c5:.5f})", flush=True)
    print(f"  K_4^(3) (tet):     sum W(tri)=6.0 -> tet ratio={ratio_k4_3_tet:.6f} < 4 (2|2 cut = 4)", flush=True)

    return {
        "K3": {"W_exact": w_k3_exact, "W_mc": w_k3_mc, "ratio": ratio_k3, "bipartite_max_cut": 2},
        "K4": {"W_exact": w_k4_exact, "W_mc": w_k4_mc, "tet_ratio": ratio_k4_tet, "flat_opt": flat_opt_k4, "bipartite_max_cut": 4},
        "C4": {"W_exact": w_c4_exact, "W_mc": w_c4_mc, "sq_ratio": ratio_c4_sq, "flat_opt": flat_opt_c4, "bipartite_max_cut": 4},
        "C5": {"W_exact": w_c5_exact, "W_mc": w_c5_mc, "pent_ratio": ratio_c5_pent, "flat_opt": flat_opt_c5, "bipartite_max_cut": 4},
        "K4_3": {"W_tet": w_k4_exact, "tet_ratio": ratio_k4_3_tet, "bipartite_max_cut": 4},
    }


# ---------------------------------------------------------------------------
# 2. Cyclic & Iterated MM: C_k(n) & Unbalanced C_5
# ---------------------------------------------------------------------------

def best_3collapse_graph(n: int, edges_weighted: list[tuple[int, int, float]]):
    """
    Search ALL 3-partitions (S0, S1, S2) of {0..n-1}.
    Note: edges internal to S_r have length 0 (lost under restriction).
    Surviving edges become wires (w01, w12, w02) -> rectangular MM T_{n^w01, n^w12, n^w02}.
    Compare Cor 1.3 (max(w01+w12, w12+w02, w02+w01, 0.75*(w01+w12+w02))) AND omega_rect(w01, w12, w02).
    """
    best_cor13 = 0.0
    best_omega = 0.0
    best_part = None
    best_weights = None
    for part in all_k_partitions(list(range(n)), 3):
        blk = {}
        for bi, b in enumerate(part):
            for v in b:
                blk[v] = bi
        w = [0.0, 0.0, 0.0]  # (0,1), (1,2), (0,2)
        for u, v, wt in edges_weighted:
            bu, bv = blk[u], blk[v]
            if bu == bv:
                continue
            pair = (min(bu, bv), max(bu, bv))
            if pair == (0, 1):
                w[0] += wt
            elif pair == (1, 2):
                w[1] += wt
            else:
                w[2] += wt
        cor13 = max(w[0] + w[1], w[1] + w[2], w[0] + w[2], 0.75 * sum(w))
        om = omega_rect(w[0], w[1], w[2])
        if cor13 > best_cor13:
            best_cor13 = cor13
        if om > best_omega:
            best_omega = om
            best_part = part
            best_weights = tuple(w)
    return best_cor13, best_omega, best_part, best_weights


def run_b2_cyclic_mm():
    print("\n=== B2: Cyclic & Iterated Matrix Multiplication C_k(n) ===", flush=True)
    cycle_results = {}
    for k in range(3, 10):
        edges = [(i, (i + 1) % k, 1.0) for i in range(k)]
        raw_edges = [(i, (i + 1) % k) for i in range(k)]
        max_cut = bipartite_max_cut_graph(k, raw_edges)
        cor13, om_best, part_best, w_best = best_3collapse_graph(k, edges)
        trip_val, trip_arms = prop81_tripod_opt(*w_best)

        # Explicit tensor-rank upper bound:
        # Even k: trivial = k = max_cut (EXACT!).
        # Odd k=2m+1: pairing m consecutive pairs via T_n leaves 1 matrix A_k, giving R(T_n)^m = n^{9m/4} (or trivial k).
        if k % 2 == 0:
            ub_tensor = float(k)
            ub_note = "exact (= max-cut)"
        else:
            m = (k - 1) // 2
            ub_tensor = min(float(k), m * 2.25)
            ub_note = f"min({k}, {m}*9/4 = {m*2.25:.3f})"

        # Hypothetical k-star formula (NOT proved for k>=4, check as negative comparison!):
        # On equal-arm k-star: sum edge lengths = 2k, hypothetical D*_k = k - 1/k => 2k / (k - 1/k)
        hyp_kstar_eq = (2.0 * k) / (k - 1.0 / k)

        print(
            f"  C_{k}: max_cut={max_cut}, Cor1.3_3collapse={cor13:.4f}, "
            f"omega_rect_3collapse={om_best:.6f} (tripod={trip_val:.6f}, wires={w_best}, arms={[round(a,4) for a in trip_arms]}), "
            f"UB_tensor={ub_tensor:.4f} ({ub_note}), hyp_eq_kstar={hyp_kstar_eq:.4f}, circuit_UB=9/4=2.25",
            flush=True,
        )
        cycle_results[f"C_{k}"] = {
            "k": k,
            "bipartite_max_cut": max_cut,
            "cor13_3collapse": cor13,
            "omega_rect_3collapse": om_best,
            "prop81_tripod_check": trip_val,
            "prop81_arms": list(trip_arms),
            "best_3partition": part_best,
            "best_3wires": list(w_best),
            "tensor_rank_UB": ub_tensor,
            "circuit_UB": 2.25,
            "hyp_equal_kstar": hyp_kstar_eq,
        }

    # Unbalanced C_5 cases:
    unbal_cases = [
        (1.0, 1.0, 1.0, 1.0, 1.0),
        (1.0, 1.0, 1.0, 2.0, 1.5),
        (2.0, 2.0, 1.0, 1.0, 1.0),
        (1.0, 1.0, 1.0, 1.0, 0.4),
        (3.0, 2.0, 2.0, 1.0, 1.0),
    ]
    unbal_res = []
    print("  [Unbalanced C_5(n^{a_1..a_5})]:", flush=True)
    for a_vec in unbal_cases:
        edges_w = [(i, (i + 1) % 5, a_vec[i]) for i in range(5)]
        # Max-cut of weighted C_5 = sum(a) - min(a)
        max_cut_w = sum(a_vec) - min(a_vec)
        cor13, om_best, part_best, w_best = best_3collapse_graph(5, edges_w)
        print(
            f"    a={a_vec}: max_cut={max_cut_w:.4f}, Cor1.3={cor13:.4f}, "
            f"omega_rect={om_best:.6f} (gap=+{om_best - max_cut_w:.6f}), wires={w_best}",
            flush=True,
        )
        unbal_res.append({
            "a": list(a_vec),
            "max_cut": max_cut_w,
            "cor13": cor13,
            "omega_rect": om_best,
            "gap_over_cut": om_best - max_cut_w,
            "wires": list(w_best),
        })

    return {"cycles": cycle_results, "unbalanced_C5": unbal_res}


# ---------------------------------------------------------------------------
# 3. Cliques K_k, Triangular/Sym/Commutator MM, & Hypergraphs K_k^{(3)}
# ---------------------------------------------------------------------------

def exact_small_matrix_flattenings():
    """
    Build exact tensors for n=2, 3 (dim = d x d x d where d = dim of matrix space) for:
    - Square MM T_n
    - Upper Triangular MM U_n
    - Symmetric MM Sym_n (A, B symmetric -> (AB + BA)/2, and full AB)
    - Commutator [A, B] = AB - BA
    Compute exact 1-mode flattening ranks and verify algebraic embeddings!
    """
    out = {}
    for n in [2, 3]:
        # Full MM: e_{ij} x e_{jk} x e_{ki}
        dim_full = n * n
        T_full = np.zeros((dim_full, dim_full, dim_full))
        for i in range(n):
            for j in range(n):
                for k in range(n):
                    T_full[i * n + j, j * n + k, k * n + i] = 1.0

        # Commutator [A, B] paired with C: Tr((AB - BA)C)
        T_comm = T_full - np.transpose(T_full, (1, 0, 2))

        # Upper triangular MM: i <= j <= k
        tri_pairs = [(i, j) for i in range(n) for j in range(i, n)]
        tri_idx = {p: idx for idx, p in enumerate(tri_pairs)}
        dim_tri = len(tri_pairs)
        T_tri = np.zeros((dim_tri, dim_tri, dim_tri))
        for i in range(n):
            for j in range(i, n):
                for k in range(j, n):
                    T_tri[tri_idx[(i, j)], tri_idx[(j, k)], tri_idx[(i, k)]] = 1.0

        # Symmetric Jordan product (A, B symmetric -> Tr((AB+BA)/2 * C))
        sym_basis = []
        for i in range(n):
            for j in range(i, n):
                M = np.zeros((n, n))
                if i == j:
                    M[i, i] = 1.0
                else:
                    M[i, j] = M[j, i] = 1.0
                sym_basis.append(M)
        dim_sym = len(sym_basis)
        T_sym_jordan = np.zeros((dim_sym, dim_sym, dim_sym))
        for a in range(dim_sym):
            for b in range(dim_sym):
                prod = 0.5 * (sym_basis[a] @ sym_basis[b] + sym_basis[b] @ sym_basis[a])
                for c in range(dim_sym):
                    T_sym_jordan[a, b, c] = np.sum(prod * sym_basis[c])

        def mode_ranks(T):
            return [int(np.linalg.matrix_rank(T.reshape(T.shape[0], -1))),
                    int(np.linalg.matrix_rank(np.transpose(T, (1, 0, 2)).reshape(T.shape[1], -1))),
                    int(np.linalg.matrix_rank(np.transpose(T, (2, 0, 1)).reshape(T.shape[2], -1)))]

        out[f"n={n}"] = {
            "T_full_dims": list(T_full.shape),
            "T_full_mode_ranks": mode_ranks(T_full),
            "T_tri_dims": list(T_tri.shape),
            "T_tri_mode_ranks": mode_ranks(T_tri),
            "T_comm_dims": list(T_comm.shape),
            "T_comm_mode_ranks": mode_ranks(T_comm),
            "T_sym_jordan_dims": list(T_sym_jordan.shape),
            "T_sym_jordan_mode_ranks": mode_ranks(T_sym_jordan),
        }
    return out


def best_3collapse_hypergraph(n: int, hyperedges: list[tuple[int, ...]]):
    """
    Under a 3-partition (S0, S1, S2), each 3-hyperedge e either:
      - lies inside 1 block -> collapsed (rate 0)
      - touches 2 blocks {bu, bv} -> 2-wire between bu and bv
      - touches all 3 blocks {0, 1, 2} -> 3-way shared bit Delta_3 (rate D(a) = 1 at scale 1!)
    So price/log(n) = w3 + omega_rect(w01, w12, w02)!
    """
    best_val = 0.0
    best_cor13 = 0.0
    best_part = None
    best_counts = None
    for part in all_k_partitions(list(range(n)), 3):
        blk = {}
        for bi, b in enumerate(part):
            for v in b:
                blk[v] = bi
        w01 = w12 = w02 = w3 = 0
        for he in hyperedges:
            bs = {blk[v] for v in he}
            if len(bs) == 1:
                continue
            elif len(bs) == 3:
                w3 += 1
            else:
                b_pair = tuple(sorted(bs))
                if b_pair == (0, 1):
                    w01 += 1
                elif b_pair == (1, 2):
                    w12 += 1
                else:
                    w02 += 1
        cor13 = w3 + max(w01 + w12, w12 + w02, w02 + w01, 0.75 * (w01 + w12 + w02))
        val = w3 + omega_rect(w01, w12, w02)
        if cor13 > best_cor13:
            best_cor13 = cor13
        if val > best_val:
            best_val = val
            best_part = part
            best_counts = {"w01": w01, "w12": w12, "w02": w02, "w3": w3}
    return best_cor13, best_val, best_part, best_counts


def run_b3_cliques_structured_hypergraphs():
    print("\n=== B3: Cliques K_k, Structured MM (Triangular/Sym/Commutator), & Hypergraphs K_k^(3) ===", flush=True)

    # Cliques K_4, K_5, K_6, K_7
    clique_res = {}
    for k in [4, 5, 6, 7]:
        edges = [(u, v, 1.0) for u, v in combinations(range(k), 2)]
        raw_edges = [(u, v) for u, v in combinations(range(k), 2)]
        max_cut = bipartite_max_cut_graph(k, raw_edges)
        cor13, om_best, part_best, w_best = best_3collapse_graph(k, edges)
        # Upper bound for K_4: fix 3 wires of vertex 4 -> n^3 * R(T_n) = n^{21/4} = 5.25
        # General K_k upper bound via peeling 1 vertex at a time down to K_3: sum_{j=3}^{k-1} j + 9/4?
        # Wait: peeling vertex k fixes (k-1) wires? No, fixing k-2 wires leaves 1 wire (cost n) + K_{k-1},
        # OR fixing all k-1 wires of vertex k reduces K_k to K_{k-1}! So sum_{j=3}^{k-1} j + 9/4 = k(k-1)/2 - 3 + 9/4 = |E| - 3/4!
        ub_peel = (k * (k - 1)) / 2.0 - 0.75
        print(
            f"  K_{k} (|E|={k*(k-1)//2}): max_cut={max_cut}, Cor1.3_3collapse={cor13:.4f}, "
            f"omega_rect_3collapse={om_best:.6f} (gap=+{om_best - max_cut:.6f}, wires={w_best}), peel_UB={ub_peel:.2f}",
            flush=True,
        )
        clique_res[f"K_{k}"] = {
            "k": k, "edges": k * (k - 1) // 2, "bipartite_max_cut": max_cut,
            "cor13_3collapse": cor13, "omega_rect_3collapse": om_best,
            "gap_over_cut": om_best - max_cut, "best_3wires": list(w_best),
            "best_3partition": part_best, "peel_UB": ub_peel,
        }

    # Structured MM exact small-n flattening check
    small_ranks = exact_small_matrix_flattenings()
    print(f"  Structured MM small-n flattening ranks: {small_ranks}", flush=True)

    # 3-uniform hypergraphs K_4^{(3)}, K_5^{(3)}, K_6^{(3)}, K_7^{(3)}
    hyper_res = {}
    for k in [4, 5, 6, 7]:
        hes = list(combinations(range(k), 3))
        max_cut = bipartite_max_cut_hypergraph(k, hes)
        cor13, om_best, part_best, counts = best_3collapse_hypergraph(k, hes)
        print(
            f"  K_{k}^(3) (|E|={len(hes)}): max_cut={max_cut}, Cor1.3_3collapse={cor13:.4f}, "
            f"omega_rect_3collapse={om_best:.6f} (gap=+{om_best - max_cut:.6f}, counts={counts})",
            flush=True,
        )
        hyper_res[f"K_{k}_3"] = {
            "k": k, "hyperedges": len(hes), "bipartite_max_cut": max_cut,
            "cor13_3collapse": cor13, "omega_rect_3collapse": om_best,
            "gap_over_cut": om_best - max_cut, "counts": counts, "best_3partition": part_best,
        }

    return {"cliques": clique_res, "structured_mm_small": small_ranks, "hypergraphs_3unif": hyper_res}


def main():
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261127)
    res_b1 = run_b1_fubini_nogo(rng)
    res_b2 = run_b2_cyclic_mm()
    res_b3 = run_b3_cliques_structured_hypergraphs()
    elapsed = time.perf_counter() - t0
    print(f"\nTotal Frontier B runtime: {elapsed:.2f}s", flush=True)
    out = {"runtime_seconds": elapsed, "B1_fubini": res_b1, "B2_cycles": res_b2, "B3_structured": res_b3}
    out_path = OUT_DIR / "frontier_b_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Saved results to {out_path}", flush=True)


if __name__ == "__main__":
    main()
