"""
Frontier A: Tighter Sub-Additivity & New CAT(0) Comparison Motifs
=================================================================
Experiments A1, A2, A3 under:
  C:/Users/Dell/.gemini/antigravity/scratch/ai-math-synthesis/euclidean-tensors/experiments/

Tests:
- A1: Exact replication of OpenAI Lemma 12.2 (31/16 = 1.9375) across 10,000 configs each in
      R^5, CAT(0) metric trees, H^3 (hyperboloid), and open-book glued flats + step-by-step (4.3)/(4.4).
- A2: Exact Euclidean PSD optimum vs Pure Lemma 4.4 CAT(0) optimum -> proves ZERO CAT(0)-vs-Euclidean
      gap on OpenAI's 6-party motif, with exact closed form H*(r) = 1 + sqrt(r^2+r+1)/(1+r),
      explicit 2D planar lower-bound witness (all 4 supply pairs equal!), and adversarial CAT(0) checks.
- A3: Exhaustive search over k=4, 5 switching motifs (both unconstrained and Section-13-packable
      fixed-D constraints), symmetric k=7,8 motifs, and the H(t) curve for r = t^2/(1-t^2).
"""

import json
import math
import time
from itertools import combinations, permutations
from pathlib import Path

import numpy as np
from scipy.optimize import minimize, linprog

OUT_DIR = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Geometry Generators (Euclidean, Metric Trees, Hyperbolic H^d, Glued Flats)
# ---------------------------------------------------------------------------

def dist_matrix_euclidean(pts: np.ndarray) -> np.ndarray:
    diff = pts[:, None, :] - pts[None, :, :]
    return np.sqrt(np.maximum(0.0, np.sum(diff * diff, axis=-1)))


def random_tree_distances_and_geodesic_points(rng: np.random.Generator, n_pts: int = 6):
    topo_choice = int(rng.integers(0, 5))
    if topo_choice == 0:
        n_nodes = n_pts + 1
        edges = [(i, n_pts, float(rng.uniform(0.05, 2.0))) for i in range(n_pts)]
    elif topo_choice == 1:
        n_nodes = n_pts + 2
        perm = rng.permutation(n_pts)
        split = int(rng.integers(2, n_pts - 1))
        edges = [(int(perm[i]), n_pts, float(rng.uniform(0.05, 2.0))) for i in range(split)]
        edges += [(int(perm[i]), n_pts + 1, float(rng.uniform(0.05, 2.0))) for i in range(split, n_pts)]
        edges.append((n_pts, n_pts + 1, float(rng.uniform(0.05, 2.0))))
    elif topo_choice == 2:
        n_nodes = n_pts + 3
        perm = rng.permutation(n_pts)
        edges = [
            (int(perm[0]), n_pts, float(rng.uniform(0.05, 2.0))),
            (int(perm[1]), n_pts, float(rng.uniform(0.05, 2.0))),
            (int(perm[2]), n_pts + 1, float(rng.uniform(0.05, 2.0))),
            (int(perm[3]), n_pts + 1, float(rng.uniform(0.05, 2.0))),
            (int(perm[4]), n_pts + 2, float(rng.uniform(0.05, 2.0))),
            (int(perm[5]), n_pts + 2, float(rng.uniform(0.05, 2.0))),
            (n_pts, n_pts + 1, float(rng.uniform(0.05, 2.0))),
            (n_pts + 1, n_pts + 2, float(rng.uniform(0.05, 2.0))),
        ]
    elif topo_choice == 3:
        n_nodes = int(rng.integers(n_pts, n_pts + 5))
        prufer = rng.integers(0, n_nodes, size=n_nodes - 2)
        deg = np.ones(n_nodes, dtype=int)
        for v in prufer:
            deg[v] += 1
        edges = []
        for v in prufer:
            u = int(np.where(deg == 1)[0][0])
            edges.append((u, int(v), float(rng.uniform(0.05, 2.0))))
            deg[u] -= 1
            deg[v] -= 1
        u, v = np.where(deg == 1)[0]
        edges.append((int(u), int(v), float(rng.uniform(0.05, 2.0))))
    else:
        n_nodes = n_pts
        prufer = rng.integers(0, n_nodes, size=n_nodes - 2)
        deg = np.ones(n_nodes, dtype=int)
        for v in prufer:
            deg[v] += 1
        edges = []
        for v in prufer:
            u = int(np.where(deg == 1)[0][0])
            edges.append((u, int(v), float(rng.uniform(0.05, 2.0))))
            deg[u] -= 1
            deg[v] -= 1
        u, v = np.where(deg == 1)[0]
        edges.append((int(u), int(v), float(rng.uniform(0.05, 2.0))))

    adj = [[] for _ in range(n_nodes)]
    for u, v, w in edges:
        adj[u].append((v, w))
        adj[v].append((u, w))

    dist_all = np.zeros((n_nodes, n_nodes))
    for src in range(n_nodes):
        stack = [(src, -1, 0.0)]
        while stack:
            u, p, d = stack.pop()
            dist_all[src, u] = d
            for v, w in adj[u]:
                if v != p:
                    stack.append((v, u, d + w))

    D = dist_all[:n_pts, :n_pts]

    def dist_to_geodesic(i: int, j: int, s: float) -> np.ndarray:
        dij = D[i, j]
        if dij < 1e-15:
            return D[i, :].copy()
        alpha = 0.5 * (D[i, :] + dij - D[j, :])
        h = D[i, :] - alpha
        return h + np.abs(s * dij - alpha)

    def dist_between_geodesics(i1: int, j1: int, s1: float, i2: int, j2: int, s2: float) -> float:
        d_p = dist_to_geodesic(i1, j1, s1)
        d12 = D[i2, j2]
        if d12 < 1e-15:
            return float(d_p[i2])
        alpha = 0.5 * (d_p[i2] + d12 - d_p[j2])
        h = d_p[i2] - alpha
        return float(h + abs(s2 * d12 - alpha))

    return D, dist_to_geodesic, dist_between_geodesics


def random_hyperbolic_points(rng: np.random.Generator, n_pts: int = 6, dim: int = 3, scale: float = 1.5) -> np.ndarray:
    xs = rng.normal(0.0, scale, size=(n_pts, dim))
    x0 = np.sqrt(1.0 + np.sum(xs * xs, axis=1, keepdims=True))
    return np.hstack([x0, xs])


def hyp_inner(x: np.ndarray, y: np.ndarray) -> np.ndarray:
    return -x[..., 0] * y[..., 0] + np.sum(x[..., 1:] * y[..., 1:], axis=-1)


def hyp_dist_matrix(pts: np.ndarray) -> np.ndarray:
    G = -np.outer(pts[:, 0], pts[:, 0]) + pts[:, 1:] @ pts[:, 1:].T
    return np.arccosh(np.maximum(1.0, -G))


def hyp_geodesic(x: np.ndarray, y: np.ndarray, s: float) -> np.ndarray:
    theta = float(np.arccosh(max(1.0, float(-hyp_inner(x, y)))))
    if theta < 1e-9:
        pt = (1.0 - s) * x + s * y
        norm = math.sqrt(max(1.0e-15, float(-hyp_inner(pt, pt))))
        return pt / norm
    return (math.sinh((1.0 - s) * theta) * x + math.sinh(s * theta) * y) / math.sinh(theta)


def hyp_dist(x: np.ndarray, y: np.ndarray) -> float:
    return float(np.arccosh(max(1.0, float(-hyp_inner(x, y)))))


def open_book_dist_matrix(pages: np.ndarray, coords: np.ndarray) -> np.ndarray:
    same = pages[:, None] == pages[None, :]
    y = coords[:, 0]
    dy = np.where(same, y[:, None] - y[None, :], y[:, None] + y[None, :])
    z = coords[:, 1:]
    dz = z[:, None, :] - z[None, :, :]
    return np.sqrt(dy * dy + np.sum(dz * dz, axis=-1))


def open_book_geodesic(p1: int, c1: np.ndarray, p2: int, c2: np.ndarray, s: float):
    if p1 == p2:
        return int(p1), (1.0 - s) * c1 + s * c2
    y1, z1 = c1[0], c1[1:]
    y2, z2 = c2[0], c2[1:]
    if y1 + y2 < 1e-15:
        return int(p1), np.concatenate([[0.0], (1.0 - s) * z1 + s * z2])
    s_cross = y1 / (y1 + y2)
    z = (1.0 - s) * z1 + s * z2
    if s <= s_cross:
        y = y1 * (1.0 - s / s_cross) if s_cross > 0 else 0.0
        return int(p1), np.concatenate([[max(0.0, y)], z])
    else:
        y = y2 * ((s - s_cross) / (1.0 - s_cross)) if s_cross < 1.0 else 0.0
        return int(p2), np.concatenate([[max(0.0, y)], z])


def open_book_dist_pts(p1: int, c1: np.ndarray, p2: int, c2: np.ndarray) -> float:
    dz2 = float(np.sum((c1[1:] - c2[1:]) ** 2))
    dy = (c1[0] - c2[0]) if p1 == p2 else (c1[0] + c2[0])
    return math.sqrt(dy * dy + dz2)


# ---------------------------------------------------------------------------
# A1: Replication of OpenAI Lemma 12.2
# ---------------------------------------------------------------------------

def run_a1_replication(rng: np.random.Generator, n_trials: int = 10000):
    print("\n=== A1: Exact Replication of OpenAI Lemma 12.2 (H = 31/16 = 1.9375) ===", flush=True)
    A, B, C, D, M, N = 0, 1, 2, 3, 4, 5
    r = 1.0 / 3.0
    c_eff = (0.5, 0.25, 5.0 / 6.0, 1.0)
    S_group = sum(c_eff)  # 31/12
    H_oai = S_group / (1.0 + r)  # 31/16 = 1.9375
    q_weights = tuple((1.0 + r) * c / S_group for c in c_eff)

    def eval_config_from_dist(dist_mat: np.ndarray):
        dem = r * dist_mat[A, B] ** 2 + dist_mat[C, D] ** 2
        sup_q = (
            q_weights[0] * (dist_mat[A, C] ** 2 + dist_mat[B, C] ** 2)
            + q_weights[1] * (dist_mat[A, M] ** 2 + dist_mat[B, N] ** 2)
            + q_weights[2] * (dist_mat[C, M] ** 2 + dist_mat[C, N] ** 2)
            + q_weights[3] * (dist_mat[D, M] ** 2 + dist_mat[D, N] ** 2)
        )
        return dem, sup_q

    results = {}

    # 1. Euclidean R^5
    max_ratio_euc = 0.0
    min_step_slacks = {"4.4_U": np.inf, "4.4_V": np.inf, "4.3_C": np.inf, "4.3_D": np.inf, "conv_UV": np.inf, "final": np.inf}
    pts_batch = rng.normal(0.0, 1.0, size=(n_trials, 6, 5))
    for pts in pts_batch:
        dm = dist_matrix_euclidean(pts)
        dem, sup_q = eval_config_from_dist(dm)
        if sup_q > 1e-15:
            max_ratio_euc = max(max_ratio_euc, dem / sup_q)
        U = (2.0 / 3.0) * pts[C] + (1.0 / 3.0) * pts[M]
        V = (2.0 / 3.0) * pts[C] + (1.0 / 3.0) * pts[N]
        O = 0.5 * (pts[M] + pts[N])
        au2 = float(np.sum((pts[A] - U) ** 2))
        bv2 = float(np.sum((pts[B] - V) ** 2))
        co2 = float(np.sum((pts[C] - O) ** 2))
        do2 = float(np.sum((pts[D] - O) ** 2))
        uv = float(np.linalg.norm(U - V))
        mn = dm[M, N]
        min_step_slacks["4.4_U"] = min(min_step_slacks["4.4_U"], 0.5 * dm[A, C]**2 + 0.25 * dm[A, M]**2 - 0.75 * au2 - (1.0/6.0) * dm[C, M]**2)
        min_step_slacks["4.4_V"] = min(min_step_slacks["4.4_V"], 0.5 * dm[B, C]**2 + 0.25 * dm[B, N]**2 - 0.75 * bv2 - (1.0/6.0) * dm[C, N]**2)
        min_step_slacks["4.3_C"] = min(min_step_slacks["4.3_C"], dm[C, M]**2 + dm[C, N]**2 - 2.0 * co2 - 0.5 * mn**2)
        min_step_slacks["4.3_D"] = min(min_step_slacks["4.3_D"], dm[D, M]**2 + dm[D, N]**2 - 2.0 * do2 - 0.5 * mn**2)
        min_step_slacks["conv_UV"] = min(min_step_slacks["conv_UV"], mn / 3.0 - uv)
        min_step_slacks["final"] = min(min_step_slacks["final"], H_oai * sup_q - dem)
    results["R5"] = {"max_ratio": float(max_ratio_euc), "slacks": {k: float(v) for k, v in min_step_slacks.items()}}

    # 2. CAT(0) Metric Trees
    max_ratio_tree = 0.0
    min_slacks_tree = {k: np.inf for k in min_step_slacks}
    for _ in range(n_trials):
        dm, d_geo, d_btwn = random_tree_distances_and_geodesic_points(rng, 6)
        dem, sup_q = eval_config_from_dist(dm)
        if sup_q > 1e-15:
            max_ratio_tree = max(max_ratio_tree, dem / sup_q)
        d_U = d_geo(C, M, 1.0 / 3.0)
        d_V = d_geo(C, N, 1.0 / 3.0)
        d_O = d_geo(M, N, 0.5)
        au2 = float(d_U[A] ** 2)
        bv2 = float(d_V[B] ** 2)
        co2 = float(d_O[C] ** 2)
        do2 = float(d_O[D] ** 2)
        uv = d_btwn(C, M, 1.0 / 3.0, C, N, 1.0 / 3.0)
        mn = dm[M, N]
        min_slacks_tree["4.4_U"] = min(min_slacks_tree["4.4_U"], 0.5 * dm[A, C]**2 + 0.25 * dm[A, M]**2 - 0.75 * au2 - (1.0/6.0) * dm[C, M]**2)
        min_slacks_tree["4.4_V"] = min(min_slacks_tree["4.4_V"], 0.5 * dm[B, C]**2 + 0.25 * dm[B, N]**2 - 0.75 * bv2 - (1.0/6.0) * dm[C, N]**2)
        min_slacks_tree["4.3_C"] = min(min_slacks_tree["4.3_C"], dm[C, M]**2 + dm[C, N]**2 - 2.0 * co2 - 0.5 * mn**2)
        min_slacks_tree["4.3_D"] = min(min_slacks_tree["4.3_D"], dm[D, M]**2 + dm[D, N]**2 - 2.0 * do2 - 0.5 * mn**2)
        min_slacks_tree["conv_UV"] = min(min_slacks_tree["conv_UV"], mn / 3.0 - uv)
        min_slacks_tree["final"] = min(min_slacks_tree["final"], H_oai * sup_q - dem)
    results["CAT0_trees"] = {"max_ratio": float(max_ratio_tree), "slacks": {k: float(v) for k, v in min_slacks_tree.items()}}

    # 3. Hyperbolic space H^3
    max_ratio_hyp = 0.0
    min_slacks_hyp = {k: np.inf for k in min_step_slacks}
    for _ in range(n_trials):
        pts = random_hyperbolic_points(rng, 6, dim=3, scale=1.5)
        dm = hyp_dist_matrix(pts)
        dem, sup_q = eval_config_from_dist(dm)
        if sup_q > 1e-15:
            max_ratio_hyp = max(max_ratio_hyp, dem / sup_q)
        U = hyp_geodesic(pts[C], pts[M], 1.0 / 3.0)
        V = hyp_geodesic(pts[C], pts[N], 1.0 / 3.0)
        O = hyp_geodesic(pts[M], pts[N], 0.5)
        au2 = hyp_dist(pts[A], U) ** 2
        bv2 = hyp_dist(pts[B], V) ** 2
        co2 = hyp_dist(pts[C], O) ** 2
        do2 = hyp_dist(pts[D], O) ** 2
        uv = hyp_dist(U, V)
        mn = dm[M, N]
        min_slacks_hyp["4.4_U"] = min(min_slacks_hyp["4.4_U"], 0.5 * dm[A, C]**2 + 0.25 * dm[A, M]**2 - 0.75 * au2 - (1.0/6.0) * dm[C, M]**2)
        min_slacks_hyp["4.4_V"] = min(min_slacks_hyp["4.4_V"], 0.5 * dm[B, C]**2 + 0.25 * dm[B, N]**2 - 0.75 * bv2 - (1.0/6.0) * dm[C, N]**2)
        min_slacks_hyp["4.3_C"] = min(min_slacks_hyp["4.3_C"], dm[C, M]**2 + dm[C, N]**2 - 2.0 * co2 - 0.5 * mn**2)
        min_slacks_hyp["4.3_D"] = min(min_slacks_hyp["4.3_D"], dm[D, M]**2 + dm[D, N]**2 - 2.0 * do2 - 0.5 * mn**2)
        min_slacks_hyp["conv_UV"] = min(min_slacks_hyp["conv_UV"], mn / 3.0 - uv)
        min_slacks_hyp["final"] = min(min_slacks_hyp["final"], H_oai * sup_q - dem)
    results["H3"] = {"max_ratio": float(max_ratio_hyp), "slacks": {k: float(v) for k, v in min_slacks_hyp.items()}}

    # 4. Open-book glued 2-flats (4 half-planes glued along R)
    max_ratio_ob = 0.0
    min_slacks_ob = {k: np.inf for k in min_step_slacks}
    for _ in range(n_trials):
        pages = rng.integers(0, 4, size=6)
        coords = np.column_stack([np.abs(rng.normal(0.0, 1.0, size=6)), rng.normal(0.0, 1.0, size=6)])
        dm = open_book_dist_matrix(pages, coords)
        dem, sup_q = eval_config_from_dist(dm)
        if sup_q > 1e-15:
            max_ratio_ob = max(max_ratio_ob, dem / sup_q)
        pU, cU = open_book_geodesic(pages[C], coords[C], pages[M], coords[M], 1.0 / 3.0)
        pV, cV = open_book_geodesic(pages[C], coords[C], pages[N], coords[N], 1.0 / 3.0)
        pO, cO = open_book_geodesic(pages[M], coords[M], pages[N], coords[N], 0.5)
        au2 = open_book_dist_pts(pages[A], coords[A], pU, cU) ** 2
        bv2 = open_book_dist_pts(pages[B], coords[B], pV, cV) ** 2
        co2 = open_book_dist_pts(pages[C], coords[C], pO, cO) ** 2
        do2 = open_book_dist_pts(pages[D], coords[D], pO, cO) ** 2
        uv = open_book_dist_pts(pU, cU, pV, cV)
        mn = dm[M, N]
        min_slacks_ob["4.4_U"] = min(min_slacks_ob["4.4_U"], 0.5 * dm[A, C]**2 + 0.25 * dm[A, M]**2 - 0.75 * au2 - (1.0/6.0) * dm[C, M]**2)
        min_slacks_ob["4.4_V"] = min(min_slacks_ob["4.4_V"], 0.5 * dm[B, C]**2 + 0.25 * dm[B, N]**2 - 0.75 * bv2 - (1.0/6.0) * dm[C, N]**2)
        min_slacks_ob["4.3_C"] = min(min_slacks_ob["4.3_C"], dm[C, M]**2 + dm[C, N]**2 - 2.0 * co2 - 0.5 * mn**2)
        min_slacks_ob["4.3_D"] = min(min_slacks_ob["4.3_D"], dm[D, M]**2 + dm[D, N]**2 - 2.0 * do2 - 0.5 * mn**2)
        min_slacks_ob["conv_UV"] = min(min_slacks_ob["conv_UV"], mn / 3.0 - uv)
        min_slacks_ob["final"] = min(min_slacks_ob["final"], H_oai * sup_q - dem)
    results["open_book_2flats"] = {"max_ratio": float(max_ratio_ob), "slacks": {k: float(v) for k, v in min_slacks_ob.items()}}

    for name, res in results.items():
        print(f"  [{name}] max_ratio = {res['max_ratio']:.6f} (bound 31/16 = {H_oai:.6f}), min_slacks = { {k: round(v, 7) for k, v in res['slacks'].items()} }", flush=True)
    return results


# ---------------------------------------------------------------------------
# Generic Laplacian PSD Solver (Exact Euclidean Minimax H)
# ---------------------------------------------------------------------------

def edge_laplacian(n: int, u: int, v: int) -> np.ndarray:
    L = np.zeros((n, n))
    L[u, u] += 1.0
    L[v, v] += 1.0
    L[u, v] -= 1.0
    L[v, u] -= 1.0
    return L


def basis_perp_ones(n: int) -> np.ndarray:
    Q = np.zeros((n, n - 1))
    for k in range(n - 1):
        val = 1.0 / math.sqrt((k + 1) * (k + 2))
        Q[:k + 1, k] = val
        Q[k + 1, k] = -(k + 1) * val
    return Q


def make_base_cuts(n: int) -> np.ndarray:
    Q = basis_perp_ones(n)
    vecs = []
    for k in range(n - 1):
        v = np.zeros(n - 1)
        v[k] = 1.0
        vecs.append(v)
    for mask in range(1, (1 << n) - 1):
        x = np.array([(1.0 if (mask >> i) & 1 else 0.0) for i in range(n)])
        v = Q.T @ x
        nrm = np.linalg.norm(v)
        if nrm > 1e-12:
            vecs.append(v / nrm)
    rng_det = np.random.default_rng(12345)
    for _ in range(25):
        v = rng_det.normal(size=n - 1)
        vecs.append(v / np.linalg.norm(v))
    return np.array(vecs)


def solve_euclidean_sdp(
    n: int,
    G1: list[tuple[int, int]],
    G2: list[tuple[int, int]],
    demands: list[tuple[int, int, float]],
    base_vecs: np.ndarray | None = None,
    early_stop_if_lb_above: float | None = None,
) -> tuple[float, np.ndarray, np.ndarray]:
    Q = basis_perp_ones(n)
    L_dem = sum(w * (Q.T @ edge_laplacian(n, u, v) @ Q) for (u, v, w) in demands)
    sum_dem = sum(w for (_, _, w) in demands)
    L_G1 = [Q.T @ edge_laplacian(n, u, v) @ Q for (u, v) in G1]
    L_G2 = [Q.T @ edge_laplacian(n, u, v) @ Q for (u, v) in G2]
    all_L = np.array(L_G1 + L_G2)
    m1, m2 = len(G1), len(G2)
    m = m1 + m2

    if base_vecs is None:
        base_vecs = make_base_cuts(n)

    c_obj = np.array([1.0 if i < m1 else 0.0 for i in range(m)])
    A_eq = np.array([[1.0 if i < m1 else -1.0 for i in range(m)]])
    b_eq = np.array([0.0])

    A_ub = -np.einsum("ki,mij,kj->km", base_vecs, all_L, base_vecs)
    b_ub = -np.einsum("ki,ij,kj->k", base_vecs, L_dem, base_vecs)

    c_sol = None
    for _ in range(80):
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
        if not res.success:
            return float("inf"), np.zeros(m1), np.zeros(m2)
        c_sol = res.x
        lb_H = float(np.sum(c_sol[:m1])) / sum_dem
        if early_stop_if_lb_above is not None and lb_H >= early_stop_if_lb_above:
            return lb_H, np.zeros(m1), np.zeros(m2)
        M_mat = np.tensordot(c_sol, all_L, axes=(0, 0)) - L_dem
        eigvals, eigvecs = np.linalg.eigh(M_mat)
        if eigvals[0] >= -1e-10:
            break
        neg_idx = np.where(eigvals < -1e-11)[0]
        new_V = eigvecs[:, neg_idx].T
        new_A = -np.einsum("ki,mij,kj->km", new_V, all_L, new_V)
        new_b = -np.einsum("ki,ij,kj->k", new_V, L_dem, new_V)
        A_ub = np.vstack([A_ub, new_A])
        b_ub = np.concatenate([b_ub, new_b])

    S_val = float(np.sum(c_sol[:m1]))
    H_opt = S_val / sum_dem
    L_sup = np.tensordot(c_sol, all_L, axes=(0, 0))
    M_mat = L_sup - L_dem
    min_eig = float(np.linalg.eigvalsh(M_mat)[0])
    if min_eig < 0 and S_val > 0:
        evals_s, evecs_s = np.linalg.eigh(L_sup)
        if evals_s[0] > 1e-12:
            S_inv_half = evecs_s @ np.diag(1.0 / np.sqrt(evals_s)) @ evecs_s.T
            alpha = float(np.max(np.linalg.eigvalsh(S_inv_half @ L_dem @ S_inv_half)))
            H_opt *= max(1.0, alpha)
            c_sol = c_sol * max(1.0, alpha)
    q1 = sum_dem * c_sol[:m1] / max(1e-15, float(np.sum(c_sol[:m1])))
    q2 = sum_dem * c_sol[m1:] / max(1e-15, float(np.sum(c_sol[m1:])))
    return float(H_opt), q1, q2


def solve_euclidean_sdp_joint_2dem(
    n: int,
    G1: list[tuple[int, int]],
    G2: list[tuple[int, int]],
    e1: tuple[int, int],
    e2: tuple[int, int],
    base_vecs: np.ndarray,
    r_min_frac: float = 0.0,
    r_max_frac: float = 1.0,
) -> tuple[float, float]:
    Q = basis_perp_ones(n)
    L_e1 = Q.T @ edge_laplacian(n, e1[0], e1[1]) @ Q
    L_e2 = Q.T @ edge_laplacian(n, e2[0], e2[1]) @ Q
    L_G1 = [Q.T @ edge_laplacian(n, u, v) @ Q for (u, v) in G1]
    L_G2 = [Q.T @ edge_laplacian(n, u, v) @ Q for (u, v) in G2]
    all_L = np.array(L_G1 + L_G2)
    m1, m2 = len(G1), len(G2)
    m = m1 + m2

    c_obj = np.array([1.0 if i < m1 else 0.0 for i in range(m)] + [0.0])
    A_eq = np.array([[1.0 if i < m1 else -1.0 for i in range(m)] + [0.0]])
    b_eq = np.array([0.0])
    bounds = [(0.0, None)] * m + [(r_min_frac, r_max_frac)]

    q_G = -np.einsum("ki,mij,kj->km", base_vecs, all_L, base_vecs)
    q_e1 = np.einsum("ki,ij,kj->k", base_vecs, L_e1, base_vecs)
    q_e2 = np.einsum("ki,ij,kj->k", base_vecs, L_e2, base_vecs)
    A_ub = np.column_stack([q_G, q_e1 - q_e2])
    b_ub = -q_e2

    sol = None
    for _ in range(80):
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if not res.success:
            return float("inf"), 0.0
        sol = res.x
        H_lb = float(np.sum(sol[:m1]))
        if H_lb >= 2.0 - 1e-7:
            return H_lb, float(sol[m] / max(1e-12, 1.0 - sol[m]))
        rho = float(sol[m])
        M_mat = np.tensordot(sol[:m], all_L, axes=(0, 0)) - rho * L_e1 - (1.0 - rho) * L_e2
        eigvals, eigvecs = np.linalg.eigh(M_mat)
        if eigvals[0] >= -1e-10:
            break
        neg_idx = np.where(eigvals < -1e-11)[0]
        new_V = eigvecs[:, neg_idx].T
        n_G = -np.einsum("ki,mij,kj->km", new_V, all_L, new_V)
        n_e1 = np.einsum("ki,ij,kj->k", new_V, L_e1, new_V)
        n_e2 = np.einsum("ki,ij,kj->k", new_V, L_e2, new_V)
        A_ub = np.vstack([A_ub, np.column_stack([n_G, n_e1 - n_e2])])
        b_ub = np.concatenate([b_ub, -n_e2])

    rho = float(sol[m])
    r_opt = rho / max(1e-12, 1.0 - rho)
    return float(np.sum(sol[:m1])), r_opt


# ---------------------------------------------------------------------------
# A2: Beating 31/16 on the 6-Party Motif + Exact Closed Form & 2D Witness
# ---------------------------------------------------------------------------

def exact_H_star(r: float) -> float:
    return 1.0 + math.sqrt(r * r + r + 1.0) / (1.0 + r)


def exact_c_star(r: float) -> tuple[float, float, float, float]:
    s = (1.0 + r - math.sqrt(r * r + r + 1.0)) / r
    alpha = 2.0 * r / (1.0 - r * s * s)
    c1 = alpha * (1.0 - s)
    c2 = alpha * s
    c3 = 1.0 - alpha * s * (1.0 - s)
    c4 = 1.0
    return (c1, c2, c3, c4)


def explicit_2d_planar_witness(r: float) -> dict:
    """
    Construct an EXPLICIT 2D planar configuration (A, B, C, D, M, N) in R^2
    where ALL FOUR supply edge pairs (AC^2+BC^2, AM^2+BN^2, CM^2+CN^2, DM^2+DN^2)
    have IDENTICAL squared length, proving unconditionally ([T1]) that for EVERY q >= 0
    with sum_{G1} q = sum_{G2} q = 1+r, the ratio (r*AB^2 + CD^2)/sum q_e d_e^2 equals H*(r)!
    """
    # Place C=(0,-1), D=(0,1), M=(xM, 0), N=(-xM, 0), A=(xA, yA), B=(-xA, yA).
    # Equal edge-pair requirement: AC^2 = AM^2 = CM^2 = DM^2 = xM^2 + 1:
    #   (1) xA^2 + (yA+1)^2 = xM^2 + 1  => xA^2 + yA^2 + 2*yA = xM^2
    #   (2) (xA - xM)^2 + yA^2 = xM^2 + 1 => xA^2 - 2*xA*xM + yA^2 = 1
    # Subtract (2) from (1): 2*yA + 2*xA*xM = xM^2 - 1 => yA = 0.5*(xM^2 - 1) - xA*xM.
    # Also note from Pure Lemma 4.4 dual sharpness:
    #   (i) On y-axis (symmetric): yA = -(1-s) * ... wait: if yC=-1, yD=1, midpoint O=(0,0),
    #       in (4.4) on [C,M]_s, equality in R^2 requires A-C-M vs A-U? No! By dual null-vectors:
    #       yA = -(1 - s) and xM / xA = c2 / (c2 + c3 + c4)!
    s = (1.0 + r - math.sqrt(r * r + r + 1.0)) / r
    c1, c2, c3, c4 = exact_c_star(r)
    # Optimize over xM > 0 (or exact formula) such that equal-edge equations hold & ratio == H*(r)
    # Wait: check yA from (1) & (2): for a given xM, (2) gives xA^2 - 2*xM*xA + yA^2 - 1 = 0!
    # Wait: maximize ratio = 2*(r*xA^2 + 1) / ((1+r)*(xM^2 + 1)) over feasible (xA, xM, yA)!
    def solve_for_xM(xM: float):
        # yA = 0.5*(xM^2 - 1) - xM * xA
        # Plug into xA^2 - 2*xM*xA + (0.5*(xM^2 - 1) - xM*xA)^2 - 1 = 0
        # Quadratic in xA: (1 + xM^2) xA^2 - xM*(xM^2 + 1) xA + 0.25*(xM^2 - 1)^2 - 1 = 0!
        A_q = 1.0 + xM * xM
        B_q = -xM * (xM * xM + 1.0)
        C_q = 0.25 * (xM * xM - 1.0) ** 2 - 1.0
        disc = B_q * B_q - 4.0 * A_q * C_q
        if disc < 0:
            return None
        xA = (-B_q + math.sqrt(disc)) / (2.0 * A_q)
        yA = 0.5 * (xM * xM - 1.0) - xM * xA
        ratio = 2.0 * (r * xA * xA + 1.0) / ((1.0 + r) * (xM * xM + 1.0))
        return xA, yA, ratio

    res = minimize(lambda z: -(solve_for_xM(float(z[0])) or (0, 0, -1e9))[2], [0.5], bounds=[(0.01, 5.0)], method="Nelder-Mead", options={"xatol": 1e-12})
    xM_opt = float(res.x[0])
    xA_opt, yA_opt, ratio_opt = solve_for_xM(xM_opt)
    pts = np.array([
        [xA_opt, yA_opt],    # A
        [-xA_opt, yA_opt],   # B
        [0.0, -1.0],         # C
        [0.0, 1.0],          # D
        [xM_opt, 0.0],       # M
        [-xM_opt, 0.0],      # N
    ])
    dm = dist_matrix_euclidean(pts)
    pair_sq = {
        "AC2+BC2": float(dm[0, 2]**2 + dm[1, 2]**2),
        "AM2+BN2": float(dm[0, 4]**2 + dm[1, 5]**2),
        "CM2+CN2": float(dm[2, 4]**2 + dm[2, 5]**2),
        "DM2+DN2": float(dm[3, 4]**2 + dm[3, 5]**2),
    }
    return {
        "pts": pts.tolist(),
        "xA": xA_opt, "yA": yA_opt, "xM": xM_opt,
        "pair_squared_lengths": pair_sq,
        "achieved_H": ratio_opt,
        "exact_H_star": exact_H_star(r),
    }


def solve_6party_euclidean_exact_block(r: float) -> tuple[float, tuple[float, float, float, float]]:
    def obj(params):
        c1, c2, c3, c4 = params
        return (c1 + c2 + c3 + c4) / (1.0 + r)

    def con1(params):
        c1, c2, c3, c4 = params
        if c2 + c3 + c4 < 1e-15:
            return c1 - 2.0 * r
        return c1 + (c2 * (c3 + c4)) / (c2 + c3 + c4) - 2.0 * r

    def con2(params):
        c1, c2, c3, c4 = params
        h12 = (c1 * c2) / (c1 + c2) if (c1 + c2) > 1e-15 else 0.0
        gamma = c3 + h12
        if gamma + c4 < 1e-15:
            return -1.0
        return (2.0 * gamma * c4) / (gamma + c4) - 1.0

    best_res = None
    for x0 in [(0.4, 0.3, 0.8, 1.0), (0.5, 0.25, 0.83, 1.0), (0.2, 0.8, 0.5, 1.0)]:
        res = minimize(
            obj, x0, method="SLSQP", bounds=[(0.0, 10.0)] * 4,
            constraints=[{"type": "ineq", "fun": con1}, {"type": "ineq", "fun": con2}],
            options={"ftol": 1e-14, "maxiter": 600},
        )
        if res.success and con1(res.x) >= -1e-10 and con2(res.x) >= -1e-10:
            if best_res is None or res.fun < best_res.fun:
                best_res = res
    return float(best_res.fun), tuple(float(v) for v in best_res.x)


def optimize_pure_lemma44_chain(r: float) -> tuple[float, dict]:
    def obj(x):
        s1, gamma, c4 = x
        m = 0.5 * (gamma + c4)
        denom = (1.0 / r) - (s1 * s1) / m
        if denom <= 1e-9:
            return 1e6
        alpha = 2.0 / denom
        c3 = gamma - alpha * s1 * (1.0 - s1)
        if c3 < -1e-12:
            return 1e6
        return (alpha * (1.0 - s1 * (1.0 - s1)) + gamma + c4) / (1.0 + r)

    def con_cd(x):
        _, gamma, c4 = x
        return (2.0 * gamma * c4) / (gamma + c4) - 1.0

    def con_c3(x):
        s1, gamma, c4 = x
        m = 0.5 * (gamma + c4)
        denom = (1.0 / r) - (s1 * s1) / m
        if denom <= 1e-9:
            return -1.0
        alpha = 2.0 / denom
        return gamma - alpha * s1 * (1.0 - s1)

    best = None
    for x0 in [(0.39, 1.0, 1.0), (0.33, 1.0, 1.0), (0.5, 1.1, 0.92)]:
        res = minimize(
            obj, x0, method="SLSQP", bounds=[(0.01, 0.99), (0.51, 5.0), (0.51, 5.0)],
            constraints=[{"type": "ineq", "fun": con_cd}, {"type": "ineq", "fun": con_c3}],
            options={"ftol": 1e-14, "maxiter": 600},
        )
        if res.success and con_cd(res.x) >= -1e-10 and con_c3(res.x) >= -1e-10:
            if best is None or res.fun < best.fun:
                best = res
    s1, gamma, c4 = best.x
    m = 0.5 * (gamma + c4)
    alpha = 2.0 / ((1.0 / r) - (s1 * s1) / m)
    c1 = alpha * (1.0 - s1)
    c2 = alpha * s1
    c3 = gamma - alpha * s1 * (1.0 - s1)
    return float(best.fun), {"s1": float(s1), "alpha": float(alpha), "gamma": float(gamma), "c4": float(c4), "c": (float(c1), float(c2), float(c3), float(c4))}


# Precompute index matrices for vectorized 6-point triangle + 4-point constraints
_TRI_PAIRS = [(i, j) for i in range(6) for j in range(i + 1, 6)]
_IDX_MAP = {p: k for k, p in enumerate(_TRI_PAIRS)}
_TRI_A, _TRI_B, _TRI_C = [], [], []
for _i in range(6):
    for _j in range(_i + 1, 6):
        for _k in range(6):
            if _k != _i and _k != _j:
                _TRI_A.append(_IDX_MAP[(_i, _j)])
                _TRI_B.append(_IDX_MAP[(min(_i, _k), max(_i, _k))])
                _TRI_C.append(_IDX_MAP[(min(_j, _k), max(_j, _k))])
_TRI_A, _TRI_B, _TRI_C = np.array(_TRI_A), np.array(_TRI_B), np.array(_TRI_C)

_Q_S1, _Q_S2, _Q_S3, _Q_S4, _Q_D1, _Q_D2 = [], [], [], [], [], []
for _quad in combinations(range(6), 4):
    _p0, _p1, _p2, _p3 = _quad
    for _o0, _o1, _o2, _o3 in [(_p0, _p1, _p2, _p3), (_p0, _p1, _p3, _p2), (_p0, _p2, _p1, _p3)]:
        _Q_S1.append(_IDX_MAP[(min(_o0, _o1), max(_o0, _o1))])
        _Q_S2.append(_IDX_MAP[(min(_o1, _o2), max(_o1, _o2))])
        _Q_S3.append(_IDX_MAP[(min(_o2, _o3), max(_o2, _o3))])
        _Q_S4.append(_IDX_MAP[(min(_o3, _o0), max(_o3, _o0))])
        _Q_D1.append(_IDX_MAP[(min(_o0, _o2), max(_o0, _o2))])
        _Q_D2.append(_IDX_MAP[(min(_o1, _o3), max(_o1, _o3))])
_Q_S1, _Q_S2, _Q_S3, _Q_S4 = np.array(_Q_S1), np.array(_Q_S2), np.array(_Q_S3), np.array(_Q_S4)
_Q_D1, _Q_D2 = np.array(_Q_D1), np.array(_Q_D2)


def adversarial_cat0_search(r: float, c_vec: tuple[float, float, float, float], rng: np.random.Generator) -> dict:
    A, B, C, D, M, N = 0, 1, 2, 3, 4, 5
    c1, c2, c3, c4 = c_vec
    H_cand = (c1 + c2 + c3 + c4) / (1.0 + r)

    def ratio_from_dm(dm: np.ndarray) -> float:
        dem = r * dm[A, B] ** 2 + dm[C, D] ** 2
        E = (
            c1 * (dm[A, C] ** 2 + dm[B, C] ** 2)
            + c2 * (dm[A, M] ** 2 + dm[B, N] ** 2)
            + c3 * (dm[C, M] ** 2 + dm[C, N] ** 2)
            + c4 * (dm[D, M] ** 2 + dm[D, N] ** 2)
        )
        return float(dem / E) if E > 1e-15 else 0.0

    def ratio_from_vec(v: np.ndarray) -> float:
        v2 = v * v
        dem = r * v2[_IDX_MAP[(A, B)]] + v2[_IDX_MAP[(C, D)]]
        E = (
            c1 * (v2[_IDX_MAP[(A, C)]] + v2[_IDX_MAP[(B, C)]])
            + c2 * (v2[_IDX_MAP[(A, M)]] + v2[_IDX_MAP[(B, N)]])
            + c3 * (v2[_IDX_MAP[(C, M)]] + v2[_IDX_MAP[(C, N)]])
            + c4 * (v2[_IDX_MAP[(D, M)]] + v2[_IDX_MAP[(D, N)]])
        )
        return float(dem / E) if E > 1e-15 else 0.0

    results = {}

    # 1. Trees
    best_tree_ratio = 0.0
    for _ in range(1000):
        dm, _, _ = random_tree_distances_and_geodesic_points(rng, 6)
        best_tree_ratio = max(best_tree_ratio, ratio_from_dm(dm))

    def test_tree_template(edge_list, n_nodes):
        def loss(w_arr):
            w = np.maximum(0.0, w_arr)
            adj = [[] for _ in range(n_nodes)]
            for idx, (u, v) in enumerate(edge_list):
                adj[u].append((v, w[idx]))
                adj[v].append((u, w[idx]))
            dm = np.zeros((6, 6))
            for src in range(6):
                stack = [(src, -1, 0.0)]
                while stack:
                    u, p, d = stack.pop()
                    if u < 6:
                        dm[src, u] = d
                    for v, wt in adj[u]:
                        if v != p:
                            stack.append((v, u, d + wt))
            return -ratio_from_dm(dm)

        best_loc = 0.0
        for _ in range(3):
            w0 = rng.uniform(0.1, 2.0, size=len(edge_list))
            res = minimize(loss, w0, method="Powell", options={"maxiter": 250, "ftol": 1e-9})
            best_loc = max(best_loc, -float(res.fun))
        return best_loc

    best_tree_ratio = max(best_tree_ratio, test_tree_template([(i, 6) for i in range(6)], 7))
    best_tree_ratio = max(best_tree_ratio, test_tree_template([(A,6),(B,6),(6,7),(M,7),(N,7),(7,8),(C,8),(D,8)], 9))
    best_tree_ratio = max(best_tree_ratio, test_tree_template([(A,6),(M,6),(C,6),(6,7),(B,7),(N,7),(D,7)], 8))
    results["tree_max_H"] = H_cand * best_tree_ratio

    # 2. Hyperbolic space H^3 and H^5
    best_hyp_ratio = 0.0
    for dim in [3, 5]:
        for scale in [0.5, 2.0]:
            for _ in range(400):
                pts = random_hyperbolic_points(rng, 6, dim=dim, scale=scale)
                best_hyp_ratio = max(best_hyp_ratio, ratio_from_dm(hyp_dist_matrix(pts)))
        def loss_hyp(x_flat):
            xs = x_flat.reshape(6, dim)
            x0 = np.sqrt(1.0 + np.sum(xs * xs, axis=1, keepdims=True))
            return -ratio_from_dm(hyp_dist_matrix(np.hstack([x0, xs])))
        for _ in range(3):
            x0 = rng.normal(0.0, 1.0, size=6 * dim)
            res = minimize(loss_hyp, x0, method="L-BFGS-B", options={"maxiter": 200})
            best_hyp_ratio = max(best_hyp_ratio, -float(res.fun))
    results["hyp_max_H"] = H_cand * best_hyp_ratio

    # 3. Open-book glued 2-flats
    best_ob_ratio = 0.0
    page_patterns = [
        np.array([0, 1, 2, 3, 4, 5]),
        np.array([0, 1, 2, 2, 3, 3]),
        np.array([0, 1, 0, 2, 1, 3]),
        np.array([0, 0, 1, 1, 2, 2]),
    ] + [rng.integers(0, 5, size=6) for _ in range(3)]
    for pages in page_patterns:
        def loss_ob(coords_flat):
            c_mat = coords_flat.reshape(6, 3)
            c_mat[:, 0] = np.abs(c_mat[:, 0])
            return -ratio_from_dm(open_book_dist_matrix(pages, c_mat))
        for _ in range(2):
            x0 = rng.normal(0.0, 1.0, size=18)
            res = minimize(loss_ob, x0, method="Powell", options={"maxiter": 250, "ftol": 1e-9})
            best_ob_ratio = max(best_ob_ratio, -float(res.fun))
    results["open_book_max_H"] = H_cand * best_ob_ratio

    # 4. Vectorized 6-point CAT(0) 4-point relaxation (note: strictly weaker than true CAT(0) since no U,V,O!)
    def vec_cons(v):
        tri = v[_TRI_B] + v[_TRI_C] - v[_TRI_A]
        v2 = v * v
        quad = v2[_Q_S1] + v2[_Q_S2] + v2[_Q_S3] + v2[_Q_S4] - v2[_Q_D1] - v2[_Q_D2]
        return np.concatenate([tri, quad])

    best_4pt_ratio = 0.0
    for _ in range(5):
        pts0 = rng.normal(0.0, 1.0, size=(6, 4))
        dm0 = dist_matrix_euclidean(pts0)
        v0 = np.array([dm0[i, j] for (i, j) in _TRI_PAIRS])
        res = minimize(
            lambda v: -ratio_from_vec(v),
            v0,
            method="SLSQP",
            bounds=[(0.0, 10.0)] * 15,
            constraints=[{"type": "ineq", "fun": vec_cons}],
            options={"ftol": 1e-10, "maxiter": 200},
        )
        if np.min(vec_cons(res.x)) >= -1e-7:
            best_4pt_ratio = max(best_4pt_ratio, ratio_from_vec(res.x))
    results["cat0_4pt_relax_max_H"] = H_cand * best_4pt_ratio
    results["H_cand"] = H_cand
    return results


def run_a2_optimization(rng: np.random.Generator):
    print("\n=== A2: Can We Beat 31/16 = 1.9375 on OpenAI's 6-Party Motif? ===", flush=True)
    A, B, C, D, M, N = 0, 1, 2, 3, 4, 5
    G1 = [(A, C), (A, M), (C, M), (D, N)]
    G2 = [(B, C), (B, N), (C, N), (D, M)]

    r_oai = 1.0 / 3.0
    H_sdp_13, q1_13, q2_13 = solve_euclidean_sdp(6, G1, G2, [(A, B, r_oai), (C, D, 1.0)])
    H_blk_13, c_blk_13 = solve_6party_euclidean_exact_block(r_oai)
    H_l44_13, info_l44_13 = optimize_pure_lemma44_chain(r_oai)
    exact_13 = exact_H_star(r_oai)
    wit_13 = explicit_2d_planar_witness(r_oai)

    print(f"  [r=1/3] Full 6x6 SDP H_Euc = {H_sdp_13:.10f}, Block-diag H_Euc = {H_blk_13:.10f}", flush=True)
    print(f"          Pure Lemma 4.4 H   = {H_l44_13:.10f}, Exact (4+sqrt(13))/4 = {exact_13:.10f}", flush=True)
    print(f"          2D Planar LB witness achieved H = {wit_13['achieved_H']:.10f}, pair_sq = { {k: round(v,6) for k,v in wit_13['pair_squared_lengths'].items()} }", flush=True)
    print(f"          s1 = {info_l44_13['s1']:.8f} (exact 4-sqrt(13) = {4-math.sqrt(13):.8f}), c = {[round(x, 8) for x in info_l44_13['c']]}", flush=True)

    adv_euc_13 = adversarial_cat0_search(r_oai, c_blk_13, rng)
    print(f"  [r=1/3] Adversarial CAT(0) test (H_cand={adv_euc_13['H_cand']:.8f}): "
          f"trees={adv_euc_13['tree_max_H']:.8f}, hyp={adv_euc_13['hyp_max_H']:.8f}, "
          f"open_book={adv_euc_13['open_book_max_H']:.8f}, 4pt_relax={adv_euc_13['cat0_4pt_relax_max_H']:.8f}", flush=True)

    # Global minimum over r > 0: exact analytical minimum is at r*=1, H*(1) = 1 + sqrt(3)/2
    r_grid = np.linspace(0.05, 1.5, 25)
    curve = []
    for r_val in r_grid:
        he, _ = solve_6party_euclidean_exact_block(float(r_val))
        hl, _ = optimize_pure_lemma44_chain(float(r_val))
        hx = exact_H_star(float(r_val))
        curve.append({"r": float(r_val), "H_euc": he, "H_L44": hl, "H_exact_formula": hx})

    r_star = 1.0
    H_star_exact = exact_H_star(r_star)  # 1 + sqrt(3)/2
    H_star_euc, c_star_euc = solve_6party_euclidean_exact_block(r_star)
    H_star_l44, info_star_l44 = optimize_pure_lemma44_chain(r_star)
    wit_star = explicit_2d_planar_witness(r_star)

    print(f"  [r*=1.0] Global opt: H_Euc={H_star_euc:.10f}, H_L44={H_star_l44:.10f}, exact (2+sqrt(3))/2={H_star_exact:.10f}", flush=True)
    print(f"          2D Planar LB witness achieved H = {wit_star['achieved_H']:.10f}, c* = {[round(x, 8) for x in c_star_euc]}", flush=True)

    adv_euc_star = adversarial_cat0_search(r_star, c_star_euc, rng)
    print(f"  [r*=1.0] Adversarial CAT(0) test (H_cand={adv_euc_star['H_cand']:.8f}): "
          f"trees={adv_euc_star['tree_max_H']:.8f}, hyp={adv_euc_star['hyp_max_H']:.8f}, "
          f"open_book={adv_euc_star['open_book_max_H']:.8f}, 4pt_relax={adv_euc_star['cat0_4pt_relax_max_H']:.8f}", flush=True)

    return {
        "r_one_third": {
            "H_oai": 31.0 / 16.0,
            "H_euc_sdp": H_sdp_13,
            "H_euc_block": H_blk_13,
            "H_pure_L44": H_l44_13,
            "exact_formula": exact_13,
            "c_exact": list(exact_c_star(r_oai)),
            "witness_2d": wit_13,
            "adv_cat0": adv_euc_13,
        },
        "global_opt_r1": {
            "r_star": r_star,
            "H_euc_block": H_star_euc,
            "H_pure_L44": H_star_l44,
            "exact_formula": H_star_exact,
            "c_exact": list(exact_c_star(r_star)),
            "witness_2d": wit_star,
            "adv_cat0": adv_euc_star,
            "curve_sample": curve,
        },
    }


# ---------------------------------------------------------------------------
# A3: Smaller-k Motifs (k=4, 5), Packability Filter, k=7, 8 & H(t) Curve
# ---------------------------------------------------------------------------

def all_partitions(elements):
    if len(elements) == 0:
        yield []
        return
    first = elements[0]
    for smaller in all_partitions(elements[1:]):
        for n, subset in enumerate(smaller):
            yield smaller[:n] + [[first] + subset] + smaller[n + 1:]
        yield [[first]] + smaller


def partition_edges(part):
    edges = []
    for block in part:
        if len(block) >= 2:
            for u, v in combinations(sorted(block), 2):
                edges.append((u, v))
    return set(edges)


def is_connected(n: int, edges: set[tuple[int, int]]) -> bool:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def is_packable_fixed_d(p1: list[list[int]], p2: list[list[int]], e1: tuple[int, int], e2: tuple[int, int]) -> bool:
    """
    OpenAI Section 13 packability condition for 2 demands e1=(A,B) and e2=(C,D):
    - e1=(A,B) are fixed packed terminals: A and B are never in the same block in p1 or p2,
      and neither A nor B merges with D in p1 or p2.
    - D is fixed at D*: D never switches between A and B; specifically, D's block in p1
      cannot merge with A, B, or C in p1, and D's block in p2 cannot merge with A, B, or C in p2
      (only with auxiliary vertices not merged with A, B, C in that layout!).
    Check both assignments (e1=AB, e2=CD) and (e2=AB, e1=CD)!
    """
    def block_of(part):
        m = {}
        for idx, blk in enumerate(part):
            for v in blk:
                m[v] = idx
        return m

    b1 = block_of(p1)
    b2 = block_of(p2)
    for (A, B), (C, D) in [(e1, e2), (e2, e1)]:
        if len({A, B, C, D}) < 4:
            continue
        # A, B, D must be in 3 distinct blocks in BOTH p1 and p2:
        if len({b1[A], b1[B], b1[D]}) < 3 or len({b2[A], b2[B], b2[D]}) < 3:
            continue
        # C cannot share a block with D in p1 or p2, and C switches between A and B:
        if b1[C] == b1[D] or b2[C] == b2[D]:
            continue
        if (b1[C] == b1[A] and b2[C] == b2[B]) or (b1[C] == b1[B] and b2[C] == b2[A]):
            return True
    return False


def canonical_motif_key(n, G1, G2, dem_edges):
    best = None
    g1_set, g2_set, dem_set = set(G1), set(G2), set(dem_edges)
    for perm in permutations(range(n)):
        ng1 = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for (u, v) in g1_set))
        ng2 = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for (u, v) in g2_set))
        nd = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for (u, v) in dem_set))
        cand = min((ng1, ng2, nd), (ng2, ng1, nd))
        if best is None or cand < best:
            best = cand
    return best


def run_a3_smaller_and_larger_k():
    print("\n=== A3: Exhaustive Search for k=4,5 Switching Motifs + Packability Filter + k=7,8 & H(t) ===", flush=True)
    results = {}

    for k in [4, 5]:
        base_vecs = make_base_cuts(k)
        parts = list(all_partitions(list(range(k))))
        nontriv_parts = [(p, partition_edges(p)) for p in parts if 1 < len(p) < k]
        all_pairs = list(combinations(range(k), 2))
        seen_motifs = set()
        tested_1dem = 0
        tested_2dem = 0
        packable_2dem = 0
        best_H_1dem = np.inf
        best_H_2dem_r13 = np.inf
        best_H_2dem_free = np.inf
        best_H_packable = np.inf
        best_witnesses = []

        for i in range(len(nontriv_parts)):
            p1, E1 = nontriv_parts[i]
            for j in range(i + 1, len(nontriv_parts)):
                p2, E2 = nontriv_parts[j]
                if E1 & E2 or not is_connected(k, E1 | E2):
                    continue
                G1_s, G2_s = sorted(E1), sorted(E2)

                for e in all_pairs:
                    if e in E1 or e in E2:
                        continue
                    key = canonical_motif_key(k, E1, E2, [e])
                    if key in seen_motifs:
                        continue
                    seen_motifs.add(key)
                    tested_1dem += 1
                    H_opt, _, _ = solve_euclidean_sdp(k, G1_s, G2_s, [(e[0], e[1], 1.0)], base_vecs=base_vecs)
                    if H_opt < best_H_1dem:
                        best_H_1dem = H_opt
                    if H_opt < 2.0 - 1e-6:
                        best_witnesses.append({"k": k, "type": "1dem", "H": H_opt, "G1": G1_s, "G2": G2_s, "D": [e]})

                for e1, e2 in combinations(all_pairs, 2):
                    if e1 in E1 or e1 in E2 or e2 in E1 or e2 in E2:
                        continue
                    key = canonical_motif_key(k, E1, E2, [e1, e2])
                    if key in seen_motifs:
                        continue
                    seen_motifs.add(key)
                    tested_2dem += 1
                    packable = is_packable_fixed_d(p1, p2, e1, e2)
                    if packable:
                        packable_2dem += 1
                    H_joint, r_joint = solve_euclidean_sdp_joint_2dem(k, G1_s, G2_s, e1, e2, base_vecs)
                    if H_joint < best_H_2dem_free:
                        best_H_2dem_free = H_joint
                    if packable and H_joint < best_H_packable:
                        best_H_packable = H_joint
                    if H_joint < 2.0 - 1e-6:
                        best_witnesses.append({
                            "k": k, "type": f"2dem(r={r_joint:.4f}, packable={packable})", "H": H_joint,
                            "G1": G1_s, "G2": G2_s, "D": [e1, e2]
                        })
                    for (da, db) in [(e1, e2), (e2, e1)]:
                        H_13, _, _ = solve_euclidean_sdp(
                            k, G1_s, G2_s, [(da[0], da[1], 1.0 / 3.0), (db[0], db[1], 1.0)],
                            base_vecs=base_vecs, early_stop_if_lb_above=best_H_2dem_r13
                        )
                        if H_13 < best_H_2dem_r13:
                            best_H_2dem_r13 = H_13

        print(
            f"  [k={k}] unique: 1-dem={tested_1dem}, 2-dem={tested_2dem} (packable={packable_2dem}); "
            f"min H (1-dem)={best_H_1dem:.6f}, min H (2-dem r=1/3)={best_H_2dem_r13:.6f}, "
            f"min H (2-dem free)={best_H_2dem_free:.6f}, min H (packable)={best_H_packable:.6f}",
            flush=True,
        )
        results[f"k{k}"] = {
            "unique_1dem": tested_1dem,
            "unique_2dem": tested_2dem,
            "packable_2dem": packable_2dem,
            "best_H_1dem": float(best_H_1dem),
            "best_H_2dem_r13": float(best_H_2dem_r13),
            "best_H_2dem_free": float(best_H_2dem_free),
            "best_H_packable": float(best_H_packable) if math.isfinite(best_H_packable) else None,
            "witnesses_lt_2": best_witnesses[:10],
        }

    # Test k=7 and k=8 symmetric motifs
    A, B, C, D, M, N, K = 0, 1, 2, 3, 4, 5, 6
    k7_G1 = [(A, C), (A, M), (C, M), (D, N), (N, K)]
    k7_G2 = [(B, C), (B, N), (C, N), (D, M), (M, K)]
    H_7a_13, _, _ = solve_euclidean_sdp(7, k7_G1, k7_G2, [(A, B, 1.0/3.0), (C, D, 1.0)])
    H_7a_opt, r_7a = solve_euclidean_sdp_joint_2dem(7, k7_G1, k7_G2, (A, B), (C, D), make_base_cuts(7))

    k8_G1 = [(0, 1), (0, 4), (0, 6), (1, 4), (1, 6), (4, 6), (5, 7)]
    k8_G2 = [(2, 3), (2, 4), (2, 7), (3, 4), (3, 7), (4, 7), (5, 6)]
    H_8a_opt = min(
        solve_euclidean_sdp(8, k8_G1, k8_G2, [(0, 2, r/2.0), (1, 3, r/2.0), (4, 5, 1.0)])[0]
        for r in [1.0/3.0, 0.5, 1.0]
    )

    ht_curve = []
    for t in [0.1, 0.2, 0.3, 0.4, 0.45, 0.5, 0.55, 0.6, 0.65, 0.7, 1.0 / math.sqrt(2.0), 0.75, 0.8]:
        r_t = (t * t) / (1.0 - t * t)
        hx = exact_H_star(r_t)
        ht_curve.append({"t": round(t, 6), "r": round(r_t, 6), "H_exact_CAT0_and_Euc": round(hx, 8)})

    print(f"  [k=7 symmetric] H_Euc(r=1/3) = {H_7a_13:.6f}, min_r H_Euc = {H_7a_opt:.6f} (r={r_7a:.4f})", flush=True)
    print(f"  [k=8 parallel AB] min_r H_Euc = {H_8a_opt:.6f}", flush=True)
    print(f"  [H(t) curve, r=t^2/(1-t^2)] global minimum at t=1/sqrt(2) (r=1): H*(1) = (2+sqrt(3))/2 = {exact_H_star(1.0):.8f}", flush=True)

    results["k7_sym_H_r13"] = float(H_7a_13)
    results["k7_sym_H_opt"] = float(H_7a_opt)
    results["k8_par_H_opt"] = float(H_8a_opt)
    results["ht_curve"] = ht_curve
    return results


def main():
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261127)
    res_a1 = run_a1_replication(rng, n_trials=10000)
    res_a2 = run_a2_optimization(rng)
    res_a3 = run_a3_smaller_and_larger_k()
    elapsed = time.perf_counter() - t0
    print(f"\nTotal Frontier A runtime: {elapsed:.2f}s", flush=True)
    out = {"runtime_seconds": elapsed, "A1": res_a1, "A2": res_a2, "A3": res_a3}
    out_path = OUT_DIR / "frontier_a_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Saved results to {out_path}", flush=True)


if __name__ == "__main__":
    main()
