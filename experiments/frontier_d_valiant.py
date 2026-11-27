"""
Frontier D Discovery Probes: Valiant Hierarchy (AC-08) Lifts:
- D1: r-Uniform Hypergraph State Sums Z_{H,q} via Regular Simplex Orthogonal-Axis Embedding,
      Gaussian Mean-Width Perturbation, Uncut-Edge Obstruction, Selector Projection,
      and Primal vs Incidence Treewidth Separation.
- D2: Matching Polynomial, Potts Partition Function (3-coloring gadget + univariate mirage),
      Immanants Imm_lambda(X) via exact ABP cycle-type isolation, and Symmetric Perm/Hafnian/Det.
Runtime target: <= 90s.
"""
import json
import time
import math
import itertools
from pathlib import Path
import numpy as np
from scipy import integrate
from scipy.stats import norm as sp_norm

OUT_DIR = Path(r"C:\Users\Dell\.gemini\antigravity\scratch\ai-math-synthesis\euclidean-tensors\experiments")
OUT_JSON = OUT_DIR / "frontier_d_results.json"


# =============================================================================
# D1: Simplex Geometry & Gaussian Mean-Width Perturbation
# =============================================================================
def regular_simplex_vertices(r: int) -> np.ndarray:
    """
    Construct centered regular (r-1)-simplex of circumradius 1 in R^{r-1}:
    ||v_j||_2 = 1, sum_j v_j = 0, <v_j, v_k> = -1/(r-1).
    """
    # Take centered vertices of standard simplex in R^r, project onto orthogonal complement of 1 via Helmert matrix
    H = np.zeros((r - 1, r), dtype=np.float64)
    for i in range(r - 1):
        k = i + 1
        val = 1.0 / math.sqrt(k * (k + 1))
        H[i, :k] = val
        H[i, k] = -k * val
    # Now H has orthonormal rows orthogonal to 1_r. Columns of H are centered vertices in R^{r-1}
    # of norm sqrt((r-1)/r). Rescale to unit norm:
    V = H.T * math.sqrt(r / (r - 1.0))
    return V  # shape (r, r-1)


def exact_mean_width_regular_simplex(r: int) -> float:
    """
    Exact W(S_{r-1}) = sqrt(2*pi) * sqrt(r/(r-1)) * E[max_{1..r} X_j] for iid N(0,1).
    """
    def integrand(x):
        # E[max] = r * integral x * phi(x) * Phi(x)^{r-1} dx
        return x * sp_norm.pdf(x) * (sp_norm.cdf(x) ** (r - 1))

    val, _ = integrate.quad(integrand, -12.0, 12.0, epsabs=1e-13, epsrel=1e-13)
    emax = r * val
    return math.sqrt(2.0 * math.pi) * math.sqrt(r / (r - 1.0)) * emax


def verify_d1_simplex_and_perturbation():
    rng = np.random.default_rng(2026)
    simplex_checks = {}
    G_mc = rng.normal(size=(250000, 5))  # reuse slices up to r-1 <= 4

    for r in [2, 3, 4, 5]:
        V = regular_simplex_vertices(r)  # (r, r-1)
        norms = np.linalg.norm(V, axis=1)
        gram = V @ V.T
        expected_off = -1.0 / (r - 1.0)
        off_err = float(np.max(np.abs(gram - (np.eye(r) * (1.0 - expected_off) + expected_off))))
        sum_err = float(np.linalg.norm(np.sum(V, axis=0)))

        W_exact = exact_mean_width_regular_simplex(r)
        G = G_mc[:, : r - 1]  # (N, r-1)
        proj = G @ V.T  # (N, r)
        W_mc = float(math.sqrt(2.0 * math.pi) * np.mean(np.max(proj, axis=1)))

        cut_tests = {}
        t_step = 1e-4
        for s in range(1, r):
            S_idx = list(range(s))
            a_S = np.sum(V[S_idx], axis=0)
            norm_sq = float(np.dot(a_S, a_S))
            expected_norm_sq = s * (r - s) / (r - 1.0)
            norm_a = math.sqrt(norm_sq)
            a_hat = a_S / norm_a

            # Perturbed simplex K(t): vertices in S move by -t * a_hat, others fixed
            V_pert = V.copy()
            V_pert[S_idx] -= t_step * a_hat[None, :]
            proj_pert = G @ V_pert.T
            # Common random numbers finite difference!
            W_pert_mc = float(math.sqrt(2.0 * math.pi) * np.mean(np.max(proj_pert, axis=1)))
            fd_deriv = (W_pert_mc - W_mc) / t_step
            exact_deriv = -(W_exact / r) * norm_a

            # Also check negative direction +t * a_hat -> +|deriv|, and check 2nd-order Taylor check at t=0.05
            t2 = 0.05
            V_pert2 = V.copy()
            V_pert2[S_idx] -= t2 * a_hat[None, :]
            W_pert2_mc = float(math.sqrt(2.0 * math.pi) * np.mean(np.max(G @ V_pert2.T, axis=1)))
            quad_rem = (W_pert2_mc - W_mc) - t2 * exact_deriv

            cut_tests[f"s={s}"] = {
                "aS_norm_sq": round(norm_sq, 12),
                "expected_s(r-s)/(r-1)": round(expected_norm_sq, 12),
                "fd_deriv_t1e-4": round(fd_deriv, 6),
                "exact_deriv": round(exact_deriv, 6),
                "deriv_rel_err": abs(fd_deriv - exact_deriv) / abs(exact_deriv),
                "quad_rem_t0.05": round(quad_rem, 6),
            }

        simplex_checks[f"r={r}"] = {
            "norm_err": float(np.max(np.abs(norms - 1.0))),
            "gram_err": off_err,
            "centroid_err": sum_err,
            "W_exact": W_exact,
            "W_mc": W_mc,
            "W_rel_err": abs(W_mc - W_exact) / W_exact,
            "gap_r_minus_W": r - W_exact,
            "cut_tests": cut_tests,
        }

    # Verify hypergraph ||a_C||_2^2 = sum_e s_e(r - s_e)/(r - 1) on STS(7) Fano plane and 3x3x3 3D grid
    fano_edges = [(0,1,3), (1,2,4), (2,3,5), (3,4,6), (4,5,0), (5,6,1), (6,0,2)]
    def check_hypergraph_cut_norm(n_verts, edges, r):
        V_sim = regular_simplex_vertices(r)
        # Embed terminals in R^{len(edges) * (r-1)}
        dim = len(edges) * (r - 1)
        a_v = np.zeros((n_verts, dim), dtype=np.float64)
        for e_idx, e in enumerate(edges):
            sl = slice(e_idx * (r - 1), (e_idx + 1) * (r - 1))
            for pos, v in enumerate(e):
                a_v[v, sl] += V_sim[pos]
        max_err = 0.0
        for trial in range(50):
            C = set(rng.choice(n_verts, size=int(rng.integers(1, n_verts)), replace=False).tolist())
            a_C = np.sum(a_v[list(C)], axis=0)
            lhs = float(np.dot(a_C, a_C))
            rhs = sum((len(set(e) & C) * (r - len(set(e) & C))) / (r - 1.0) for e in edges)
            max_err = max(max_err, abs(lhs - rhs))
        return max_err

    # 3-uniform 3x3x3 hypergrid: edges along x, y, z lines (each size 3!)
    grid3_edges = []
    def idx3(x, y, z): return 9 * x + 3 * y + z
    for a in range(3):
        for b in range(3):
            grid3_edges.append((idx3(0, a, b), idx3(1, a, b), idx3(2, a, b)))
            grid3_edges.append((idx3(a, 0, b), idx3(a, 1, b), idx3(a, 2, b)))
            grid3_edges.append((idx3(a, b, 0), idx3(a, b, 1), idx3(a, b, 2)))

    fano_err = check_hypergraph_cut_norm(7, fano_edges, 3)
    grid3_err = check_hypergraph_cut_norm(27, grid3_edges, 3)

    # Verify exact polynomial projection of Z_{H,q} to a 2-edge selector Z_{G,q} on Fano STS(7)
    # Keep a cycle/subgraph G on 7 vertices using 5 edges from Fano, pinning the other 2 edges to state 1!
    q_test = 3
    kept_edges = [0, 1, 2, 3, 4]  # edges (0,1,3)->{0,1}, (1,2,4)->{1,2}, (2,3,5)->{2,3}, (3,4,6)->{3,4}, (4,5,0)->{4,5}
    selector_pairs = {0: (0, 1), 1: (1, 2), 2: (2, 3), 3: (3, 4), 4: (4, 5)}  # a 5-edge path 0-1-2-3-4-5 (6 vertices)
    # Vertex incident edge list for Fano:
    vert_edges = {v: [ei for ei, e in enumerate(fano_edges) if v in e] for v in range(7)}
    # Build random tables for G (path 0-1-2-3-4-5 + isolated vertex 6)
    G_tables = {}
    for v in range(7):
        kept_v = [ei for ei in vert_edges[v] if ei in selector_pairs and v in selector_pairs[ei]]
        G_tables[v] = rng.normal(size=(q_test,) * len(kept_v))

    # Map G_tables into H_tables via pure variable-and-zero substitution:
    H_tables = {}
    for v in range(7):
        inc = vert_edges[v]
        kept_pos = [pos for pos, ei in enumerate(inc) if ei in selector_pairs and v in selector_pairs[ei]]
        drop_pin_pos = [pos for pos, ei in enumerate(inc) if ei not in selector_pairs]
        tbl = np.zeros((q_test,) * len(inc), dtype=np.float64)
        for alpha in itertools.product(range(q_test), repeat=len(inc)):
            # Pin dropped edges (not in kept_edges) to state 0
            if any(alpha[p] != 0 for p in drop_pin_pos):
                tbl[alpha] = 0.0
            else:
                g_idx = tuple(alpha[p] for p in kept_pos)
                tbl[alpha] = G_tables[v][g_idx]
        H_tables[v] = tbl

    # Evaluate Z_{H, q}(H_tables) directly
    z_H_val = 0.0
    for a in itertools.product(range(q_test), repeat=len(fano_edges)):
        prod = 1.0
        for v in range(7):
            v_idx = tuple(a[ei] for ei in vert_edges[v])
            prod *= H_tables[v][v_idx]
        z_H_val += prod

    # Evaluate Z_{G, q}(G_tables) directly
    z_G_val = 0.0
    for a_sel in itertools.product(range(q_test), repeat=len(kept_edges)):
        prod = 1.0
        for v in range(7):
            kept_v = [ei for ei in vert_edges[v] if ei in selector_pairs and v in selector_pairs[ei]]
            g_idx = tuple(a_sel[kept_edges.index(ei)] for ei in kept_v)
            prod *= G_tables[v][g_idx]
        z_G_val += prod

    proj_err = abs(z_H_val - z_G_val)

    # Check random 2-edge selector expansion on a random 3-regular 3-uniform hypergraph (d=24, e=24)
    # Build random 3-uniform 3-regular hypergraph via 3 random permutations on 24 vertices (Wait: 24 edges, each vertex deg 3)
    d_exp = 24
    p1 = np.arange(d_exp)
    p2 = rng.permutation(d_exp)
    p3 = rng.permutation(d_exp)
    # Actually 3-regular 3-uniform: 3*24/3 = 24 hyperedges; ensure distinct vertices in each edge by pairing 3 matchings?
    # Simplest: random 3*d_exp half-edges partitioned into d_exp triples, check cut expansion
    half = np.repeat(np.arange(d_exp), 3)
    rng.shuffle(half)
    rand_edges = [tuple(half[3 * i : 3 * i + 3].tolist()) for i in range(d_exp)]
    # Pick random 2-edge selector from each edge
    sel_edges = [tuple(rng.choice(e, size=2, replace=False).tolist()) for e in rand_edges]
    # Check min balanced cut (8 <= |C| <= 12) over 1000 sampled balanced cuts
    min_h_cut = 10**9
    min_g_cut = 10**9
    for _ in range(1000):
        sz = int(rng.integers(8, 13))
        C = set(rng.choice(d_exp, size=sz, replace=False).tolist())
        h_cut = sum(1 for e in rand_edges if 0 < len(set(e) & C) < 3)
        g_cut = sum(1 for u, v in sel_edges if (u in C) != (v in C))
        min_h_cut = min(min_h_cut, h_cut)
        min_g_cut = min(min_g_cut, g_cut)

    return {
        "simplex_and_perturbation": simplex_checks,
        "fano_cut_norm_err": fano_err,
        "grid3_cut_norm_err": grid3_err,
        "selector_projection_Fano_to_P6_err": proj_err,
        "expander_d24_min_balanced_hypercut": int(min_h_cut),
        "expander_d24_min_balanced_selector_cut": int(min_g_cut),
        "primal_vs_incidence_tw_separation": {
            "family": "Single r-uniform hyperedge H_r = ([r], {[r]})",
            "Delta_H": 1,
            "inc_treewidth": 1,
            "primal_treewidth": "r - 1 (unbounded)",
            "component_order": "r (unbounded)",
            "exact_formula_size": "O(r * q) -- strictly separates hypergraphs from graph Thm 7.1 when r is unbounded!",
        },
    }


# =============================================================================
# D2: Potts, Matching/Hafnian, Immanants, Symmetric Matrix Reductions
# =============================================================================
def all_partitions(n: int):
    """Generate all partitions of n in descending order."""
    def gen(rem, max_part):
        if rem == 0:
            yield ()
            return
        for p in range(min(rem, max_part), 0, -1):
            for rest in gen(rem - p, p):
                yield (p,) + rest
    return list(gen(n, n))


def murnaghan_nakayama_char(lam: tuple, mu: tuple) -> int:
    """
    Compute exact S_n irreducible character chi_lam(mu) via Murnaghan-Nakayama rule.
    lam, mu are partitions of n.
    """
    memo = {}
    def mn(shape, parts):
        shape = tuple(x for x in shape if x > 0)
        if not parts:
            return 1 if not shape else 0
        key = (shape, parts)
        if key in memo:
            return memo[key]
        k = parts[0]
        rest = parts[1:]
        # Find all border strips (rim hooks) of size k in Young diagram `shape`
        # Using beta-numbers / Frobenius-style or direct rim representation:
        # Rim cells: {(r, c) in shape : (r+1, c+1) not in shape}
        # Better: standard beta-sequence! For shape of len L, beta_i = shape_i + L - i (i=0..L-1).
        # Removing a rim hook of size k corresponds to replacing beta_i with beta_i - k (provided >= 0 and not already in beta)!
        # Wait: ensure L >= sum(shape) or pad with zeros? Actually pad shape with 1 zero at end? No, pad up to k zeros if needed!
        # Wait: removing a rim hook CAN remove a single row? If k <= L_padded, beta_i - k must be >= 0!
        # Pad shape with k zeros so every valid rim hook stays >= 0:
        L = len(shape) + k
        padded = list(shape) + [0] * k
        betas = [padded[i] + (L - 1 - i) for i in range(L)]
        beta_set = set(betas)
        total = 0
        for i in range(len(shape)):
            b = betas[i]
            target = b - k
            if target >= 0 and target not in beta_set:
                # Valid rim hook! Height = number of elements of betas strictly between target and b
                ht = sum(1 for x in betas if target < x < b)
                new_betas = sorted([target if idx == i else betas[idx] for idx in range(L)], reverse=True)
                new_shape = tuple(new_betas[j] - (L - 1 - j) for j in range(L))
                total += ((-1) ** ht) * mn(new_shape, rest)
        memo[key] = total
        return total

    return mn(lam, mu)


def cycle_type(perm: tuple) -> tuple:
    n = len(perm)
    seen = [False] * n
    cycles = []
    for i in range(n):
        if not seen[i]:
            cur = i
            ln = 0
            while not seen[cur]:
                seen[cur] = True
                cur = perm[cur]
                ln += 1
            cycles.append(ln)
    cycles.sort(reverse=True)
    return tuple(cycles)


def immanant_brute(M: np.ndarray, lam: tuple) -> float:
    n = M.shape[0]
    # Cache character values by cycle type
    chi_cache = {}
    tot = 0.0
    for perm in itertools.permutations(range(n)):
        ct = cycle_type(perm)
        if ct not in chi_cache:
            chi_cache[ct] = murnaghan_nakayama_char(lam, ct)
        c = chi_cache[ct]
        if c != 0:
            prod = 1.0
            for i in range(n):
                prod *= M[i, perm[i]]
            tot += c * prod
    return tot


def permanent_brute(M: np.ndarray) -> float:
    n = M.shape[0]
    tot = 0.0
    for perm in itertools.permutations(range(n)):
        prod = 1.0
        for i in range(n):
            prod *= M[i, perm[i]]
        tot += prod
    return tot


def hafnian_brute(S: np.ndarray) -> float:
    """Exact Hafnian of symmetric matrix S of even side 2m."""
    n = S.shape[0]
    assert n % 2 == 0
    def rec(avail):
        if not avail:
            return 1.0
        first = avail[0]
        rest = avail[1:]
        s = 0.0
        for idx, partner in enumerate(rest):
            val = S[first, partner]
            if val != 0.0:
                sub = rest[:idx] + rest[idx + 1:]
                s += val * rec(sub)
        return s
    return rec(tuple(range(n)))


def run_frontier_d():
    t0 = time.perf_counter()
    results = {}

    # 1. D1 Hypergraphs
    results["D1_hypergraphs"] = verify_d1_simplex_and_perturbation()

    # 2. D2.1 Multivariate Potts q=3 Gadget Simulation of Z_{K_2, 2}
    # Target: Z_{K_2, 2}(X, Y) = sum_{a in {0,1}} X_a Y_a = X_0 Y_0 + X_1 Y_1.
    # Build explicit 3-coloring gadget (q=3 colors {0, 1, 2}):
    # Base K_3 palette: vertices c0, c1, c2 with y = -1 edges (c0,c1), (c1,c2), (c2,c0) => 3! = 6 assignments.
    # Edge variable a in {0, 1}: represent state a=0 vs a=1 by a vertex v_a with y=-1 edge to c2!
    # Wait: if v_a has y=-1 to c2, then sigma(v_a) != sigma(c2), so sigma(v_a) in {sigma(c0), sigma(c1)}!
    # That is a EXACT 2-state Boolean choice!
    # Now we want indicator vertices:
    # - u_0 has color sigma(c0) iff sigma(v_a) == sigma(c0)? Wait: v_a ITSELF has color sigma(c0) iff a=0!
    #   Add weight edge (v_a, c0) with y = X_0 - 1, and (v_a, c1) with y = X_1 - 1,
    #   WAIT: if (v_a, c0) has y = X_0 - 1 and (v_a, c1) has y = X_1 - 1, then when v_a == c0 it gets X_0,
    #   when v_a == c1 it gets X_1!
    #   And for Y: add (v_a, c0) weight Y_0? No, single edge can't have two weights, so add a copy vertex v'_a
    #   constrained to sigma(v'_a) == sigma(v_a) (via two intermediate vertices or simply share v_a with TWO edges?
    #   Wait: in simple graph Potts, attach a duplicate vertex w_a with y=-1 to c2 and y=-1 to an inverter z_a
    #   where z_a also has y=-1 to c2 and y=-1 to v_a!
    #   Check: sigma(v_a) in {c0,c1}, sigma(z_a) in {c0,c1} with z_a != v_a => z_a is the NOT of v_a!
    #   And sigma(w_a) in {c0,c1} with w_a != z_a => w_a == v_a!
    #   Then attach (v_a, c0) with y=X_0-1, (v_a, c1) with y=X_1-1, (w_a, c0) with y=Y_0-1, (w_a, c1) with y=Y_1-1!)
    # Check: 6 vertices (c0, c1, c2, v_a, z_a, w_a)! Let's test Z_Potts(G_gadget; 3, {y_e}) == 6*(X_0 Y_0 + X_1 Y_1)!
    rng = np.random.default_rng(77)
    X_vals = rng.normal(size=2)
    Y_vals = rng.normal(size=2)
    # Edges on vertices 0:c0, 1:c1, 2:c2, 3:v_a, 4:z_a, 5:w_a
    potts_edges = [
        (0, 1, -1.0), (1, 2, -1.0), (0, 2, -1.0),  # palette K_3
        (3, 2, -1.0), (4, 2, -1.0), (5, 2, -1.0),  # restrict v_a, z_a, w_a to {c0, c1}
        (3, 4, -1.0), (4, 5, -1.0),                # v_a != z_a != w_a => w_a == v_a
        (3, 0, X_vals[0] - 1.0), (3, 1, X_vals[1] - 1.0),
        (5, 0, Y_vals[0] - 1.0), (5, 1, Y_vals[1] - 1.0),
    ]
    z_potts = 0.0
    for sig in itertools.product(range(3), repeat=6):
        w_term = 1.0
        for u, v, ye in potts_edges:
            if sig[u] == sig[v]:
                w_term *= (1.0 + ye)
                if w_term == 0.0:
                    break
        z_potts += w_term
    expected_potts = 6.0 * (X_vals[0] * Y_vals[0] + X_vals[1] * Y_vals[1])
    potts_gadget_err = abs(z_potts - expected_potts)

    # 3. D2.2 Matching Polynomial M(K_4; {y_e}, {z_v}) mod 2 vs det(diag(z) + Y) mod 2
    # Test on integer-valued symbolic substitutions over F_2 (and random integers mod 2)
    z_int = rng.integers(0, 2, size=4)
    # Use prime variables? Let's test as polynomial at random points in GF(2^4) or symbolic degree check over Z vs F_2!
    # Better: check coefficient-by-coefficient on K_4!
    # On K_4, det(diag(z_0..3) + Y_sym) mod 2 vs M(K_4; {y_e^2}, {z_v}) mod 2!
    # Wait: test with polynomials over Z/2Z at random points in F_16 (char 2, x^2 != x)!
    # Even simpler: represent F_16 or just expand symbolically in Python dict of monomials over F_2!
    def poly_mul_f2(A, B):
        out = {}
        for ma, ca in A.items():
            for mb, cb in B.items():
                m = tuple(a + b for a, b in zip(ma, mb))
                out[m] = (out.get(m, 0) ^ (ca & cb))
        return {k: v for k, v in out.items() if v}

    def poly_add_f2(A, B):
        out = dict(A)
        for m, c in B.items():
            out[m] = out.get(m, 0) ^ c
        return {k: v for k, v in out.items() if v}

    # Variables: z0,z1,z2,z3 (0..3), y01,y02,y03,y12,y13,y23 (4..9) -> 10 vars
    def var_poly(idx, deg=1):
        m = [0] * 10
        m[idx] = deg
        return {tuple(m): 1}

    edge_map = {(0,1): 4, (0,2): 5, (0,3): 6, (1,2): 7, (1,3): 8, (2,3): 9}
    # Compute det(diag(z) + Y) mod 2 symbolically
    mat_S = [[None] * 4 for _ in range(4)]
    for i in range(4):
        mat_S[i][i] = var_poly(i, 1)
        for j in range(i + 1, 4):
            p = var_poly(edge_map[(i, j)], 1)
            mat_S[i][j] = p
            mat_S[j][i] = p
    det_f2 = {}
    for perm in itertools.permutations(range(4)):
        term = {(0,) * 10: 1}
        for i in range(4):
            term = poly_mul_f2(term, mat_S[i][perm[i]])
        det_f2 = poly_add_f2(det_f2, term)

    # Compute M(K_4; {y_e^2}, {z_v}) mod 2 directly
    # Matchings on 4 vertices: empty (1), single edge (6), two disjoint edges (3)
    M_sq_f2 = {}
    # 0 edges
    t0_m = {(0,) * 10: 1}
    for v in range(4):
        t0_m = poly_mul_f2(t0_m, var_poly(v, 1))
    M_sq_f2 = poly_add_f2(M_sq_f2, t0_m)
    # 1 edge
    for (u, v), eidx in edge_map.items():
        term = var_poly(eidx, 2)
        for w in range(4):
            if w != u and w != v:
                term = poly_mul_f2(term, var_poly(w, 1))
        M_sq_f2 = poly_add_f2(M_sq_f2, term)
    # 2 edges
    for (e1, e2) in [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]:
        term = poly_mul_f2(var_poly(edge_map[e1], 2), var_poly(edge_map[e2], 2))
        M_sq_f2 = poly_add_f2(M_sq_f2, term)

    det_eq_Msq_f2 = (det_f2 == M_sq_f2)

    # 4. D2.3 Immanants & Symmetric Perm/Hafnian/Det on Z_{P_3, 2}
    # Z_{P_3, 2} = sum_{i,j in {0,1}} x_i Y_{ij} z_j
    # Layered ABP: vertex 0 (source), layer1={1,2}, layer2={3,4}, vertex 5 (sink). N = 6.
    x_vec = rng.normal(size=2)
    Y_mat = rng.normal(size=(2, 2))
    z_vec = rng.normal(size=2)
    target_ZP3 = float(x_vec @ Y_mat @ z_vec)

    A_abp = np.zeros((6, 6), dtype=np.float64)
    A_abp[0, 1:3] = x_vec
    A_abp[1:3, 3:5] = Y_mat
    A_abp[3:5, 5] = z_vec
    z_param = 0.37  # test variable z
    B_mat = np.eye(6) + A_abp + z_param * np.eye(6)[[5]].T @ np.eye(6)[[0]]  # I + A + z E_{5,0}
    # Check perm(B) == 1 + z_param * target_ZP3
    perm_B = permanent_brute(B_mat)
    perm_err = abs(perm_B - (1.0 + z_param * target_ZP3))

    # Symmetric matrix S = [[0, B], [B^T, 0]] of size 12x12:
    # Check det(S) == (-1)^6 * det(B)^2 and Haf(S) == Perm(B) (on N=4 small example for fast exact Hafnian!)
    # Use Z_{P_2, 2} = sum_i x_i y_i -> layered ABP N=4 (0 -> {1,2} -> 3)
    x2 = rng.normal(size=2)
    y2 = rng.normal(size=2)
    target_ZP2 = float(np.dot(x2, y2))
    A4 = np.zeros((4, 4), dtype=np.float64)
    A4[0, 1:3] = x2
    A4[1:3, 3] = y2
    B4 = np.eye(4) + A4 + z_param * np.eye(4)[[3]].T @ np.eye(4)[[0]]
    S8 = np.block([[np.zeros((4, 4)), B4], [B4.T, np.zeros((4, 4))]])
    haf_S8 = hafnian_brute(S8)
    perm_B4 = permanent_brute(B4)
    det_S8 = float(np.linalg.det(S8))
    det_B4 = float(np.linalg.det(B4))
    haf_perm_err = abs(haf_S8 - perm_B4)
    sym_det_err = abs(det_S8 - (det_B4 ** 2))  # (-1)^4 = +1

    # Check ALL 11 partitions of N=6 for Imm_lam(B_mat) == dim(lam) + z * chi_lam((4,1,1)) * Z_{P_3,2}!
    parts6 = all_partitions(6)
    imm_checks = []
    for lam in parts6:
        dim_lam = murnaghan_nakayama_char(lam, (1,) * 6)
        chi_cyc4 = murnaghan_nakayama_char(lam, (4, 1, 1))
        imm_val = immanant_brute(B_mat, lam)
        pred = dim_lam + z_param * chi_cyc4 * target_ZP3
        err = abs(imm_val - pred)
        assert err < 1e-11
        imm_checks.append({
            "lambda": list(lam),
            "dim": dim_lam,
            "chi_(4,1,1)": chi_cyc4,
            "nonzero_projection": chi_cyc4 != 0,
            "identity_err": err,
        })

    # Scan partitions of N = 7, 8 for nonvanishing chi_lam((k, 1^{N-k})) for k = 4, 5
    nonvanishing_summary = {}
    for N in [5, 6, 7, 8]:
        ps = all_partitions(N)
        for k in [4, 5]:
            if k > N:
                continue
            ct = (k,) + (1,) * (N - k)
            nz = [list(lam) for lam in ps if murnaghan_nakayama_char(lam, ct) != 0]
            nonvanishing_summary[f"N={N}_k={k}"] = {
                "total_partitions": len(ps),
                "nonvanishing_count": len(nz),
                "vanishing_shapes": [list(lam) for lam in ps if murnaghan_nakayama_char(lam, ct) == 0],
            }

    results["D2_polynomial_reductions"] = {
        "Potts_q3_gadget_Z_K2_2_err": potts_gadget_err,
        "Matching_K4_char2_det_equals_M_sq": det_eq_Msq_f2,
        "ABP_Perm_B6_ZP3_err": perm_err,
        "Symmetric_Haf_S8_equals_Perm_B4_err": haf_perm_err,
        "Symmetric_Det_S8_equals_Det_B4_sq_err": sym_det_err,
        "Immanant_N6_ZP3_2_all_11_partitions": imm_checks,
        "Immanant_nonvanishing_cycle_scan": nonvanishing_summary,
    }

    elapsed = time.perf_counter() - t0
    results["runtime_seconds"] = round(elapsed, 3)

    OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Frontier D completed in {elapsed:.3f}s")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    run_frontier_d()
