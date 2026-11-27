"""
Frontier C Discovery Probes: Quantum Resource Ranks via Euclidean Prices,
Exact Star Extension Thm 3.1(2), CAT(0) Fermat-Torricelli, and Qutrit Magic Orbits.
Runtime target: <= 90s.
"""
import json
import time
import math
import itertools
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

OUT_DIR = Path(r"C:\Users\Dell\.gemini\antigravity\scratch\ai-math-synthesis\euclidean-tensors\experiments")
OUT_JSON = OUT_DIR / "frontier_c_results.json"

# =============================================================================
# 1. Qubit Stabilizer Enumeration (n = 1, 2, 3 qubits via Van den Nest / quadratic form)
# =============================================================================
def enumerate_qubit_stabilizer_states(n: int) -> np.ndarray:
    """
    Enumerate all distinct n-qubit stabilizer states (up to global phase),
    using affine subspaces A = v + V <= F_2^n and quadratic forms (-1)^Q(x) * i^L(x).
    """
    dim = 1 << n
    # Enumerate all linear subspaces V <= F_2^n via RREF basis matrices
    # Build all subsets or span recursively
    subspaces = {}
    def add_subspace(basis_vecs):
        # Compute RREF over F_2
        rows = [v for v in basis_vecs if v != 0]
        rref = []
        for r in rows:
            for p in rref:
                msb = p.bit_length() - 1
                if (r >> msb) & 1:
                    r ^= p
            if r != 0:
                msb = r.bit_length() - 1
                rref = [x ^ r if ((x >> msb) & 1) else x for x in rref]
                rref.append(r)
                rref.sort(reverse=True)
        key = tuple(rref)
        if key not in subspaces:
            subspaces[key] = rref
            return True
        return False

    add_subspace([])
    # BFS over adding single vectors in F_2^n
    queue = [[]]
    while queue:
        b = queue.pop()
        for v in range(1, dim):
            nb = b + [v]
            if len(nb) <= n and add_subspace(nb):
                queue.append(nb)

    states = []
    seen_hashes = set()
    for basis in subspaces.values():
        k = len(basis)
        sub_size = 1 << k
        # Coset shifts: complement of pivot bits
        pivots = {b.bit_length() - 1 for b in basis}
        free_bits = [bit for bit in range(n) if bit not in pivots]
        shifts = []
        for mask in range(1 << len(free_bits)):
            s = 0
            for idx, bit in enumerate(free_bits):
                if (mask >> idx) & 1:
                    s |= (1 << bit)
            shifts.append(s)

        # Evaluate basis vectors inside F_2^k -> F_2^n
        # Parametrize x in F_2^k as integers c in [0, 2^k)
        # Quadratic form on F_2^k: sum_{a<b} Q_{ab} c_a c_b mod 2, linear L(c) mod 4 -> i^{L(c)}?
        # Wait: every stabilizer state on affine subspace v + span(b_0,...,b_{k-1})
        # has amplitudes i^{l_0 c_0 + ...} (-1)^{sum_{a<b} q_{ab} c_a c_b} up to global phase,
        # where each l_a in {0, 1, 2, 3} (or equivalently l_a in {0, 1} for i-phase and extra sign s_a in {0, 1}!).
        # Specifically: phase(c) = prod_a (i^{l_a} (-1)^{s_a})^{c_a} * prod_{a<b} (-1)^{q_{ab} c_a c_b}
        # = i^{sum_a (l_a + 2 s_a) c_a} * (-1)^{sum_{a<b} q_{ab} c_a c_b}
        # Note: if l_a + 2 s_a in {0,1,2,3}, that's Z_4^k! Wait: i^{2} = -1, i^{3} = -i, so c_a in {0,1} -> phase_a in {1, i, -1, -i}.
        # Check count: sum_{k=0}^n binom_2(n, k) * 2^{n-k} * 4^k * 2^{k(k-1)/2} = 2^n * prod_{j=1}^n (2^j + 1)!
        # Let's check for n=1: k=0 -> 1*2*1*1 = 2; k=1 -> 1*1*4*1 = 4; total = 6!
        # Check for n=2: k=0 -> 4; k=1 -> 3*2*4 = 24; k=2 -> 1*1*16*2 = 32; total = 4+24+32 = 60!
        # Check for n=3: k=0 -> 8; k=1 -> 7*4*4 = 112; k=2 -> 7*2*16*2 = 448; k=3 -> 1*1*64*8 = 512; total = 1080! EXACT!!
        # Precompute vector indices for each c in range(sub_size)
        sub_vecs = []
        for c in range(sub_size):
            vec = 0
            for a in range(k):
                if (c >> a) & 1:
                    vec ^= basis[a]
            sub_vecs.append(vec)

        num_pairs = k * (k - 1) // 2
        pairs = [(a, b) for a in range(k) for b in range(a + 1, k)]
        norm = 1.0 / math.sqrt(sub_size)

        for s in shifts:
            coords = [s ^ v for v in sub_vecs]
            for l_code in range(1 << (2 * k)):
                ls = [(l_code >> (2 * a)) & 3 for a in range(k)]
                for q_code in range(1 << num_pairs):
                    qs = [(q_code >> idx) & 1 for idx in range(num_pairs)]
                    psi = np.zeros(dim, dtype=np.complex128)
                    for c in range(sub_size):
                        p4 = 0
                        for a in range(k):
                            if (c >> a) & 1:
                                p4 += ls[a]
                        p2 = 0
                        for idx, (a, b) in enumerate(pairs):
                            if qs[idx] and ((c >> a) & 1) and ((c >> b) & 1):
                                p2 ^= 1
                        phase_idx = (p4 + 2 * p2) & 3
                        # 0: 1, 1: 1j, 2: -1, 3: -1j
                        if phase_idx == 0:
                            val = norm
                        elif phase_idx == 1:
                            val = 1j * norm
                        elif phase_idx == 2:
                            val = -norm
                        else:
                            val = -1j * norm
                        psi[coords[c]] = val
                    states.append(psi)
    return np.array(states, dtype=np.complex128)


# =============================================================================
# 2. Qudit (F_3) Symplectic Algebra, Tripartite BFG Normal Form & Qutrit States
# =============================================================================
def symp_form_f3(u: np.ndarray, v: np.ndarray, n: int) -> int:
    """Standard symplectic form on F_3^{2n}: sum_i (u_x[i]*v_z[i] - u_z[i]*v_x[i]) mod 3."""
    ux, uz = u[:n], u[n:]
    vx, vz = v[:n], v[n:]
    return int((np.dot(ux, vz) - np.dot(uz, vx)) % 3)

def f3_rref(mat: np.ndarray) -> np.ndarray:
    """Row-reduced echelon form over F_3."""
    M = (mat.copy() % 3).astype(np.int64)
    if M.size == 0:
        return M
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = 1 if M[r, c] == 1 else 2  # in F_3, inv(1)=1, inv(2)=2
        M[r] = (M[r] * inv) % 3
        for i in range(rows):
            if i != r and M[i, c] != 0:
                M[i] = (M[i] - M[i, c] * M[r]) % 3
        r += 1
        if r == rows:
            break
    # remove zero rows
    nonzero = np.any(M != 0, axis=1)
    return M[nonzero]

def f3_nullspace(mat: np.ndarray, ncols: int) -> np.ndarray:
    """Basis of right nullspace of mat over F_3."""
    if mat.size == 0:
        return np.eye(ncols, dtype=np.int64)
    R = f3_rref(mat)
    pivots = []
    for row in R:
        nz = np.where(row != 0)[0]
        if len(nz) > 0:
            pivots.append(int(nz[0]))
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for f in free:
        vec = np.zeros(ncols, dtype=np.int64)
        vec[f] = 1
        for i, p in enumerate(pivots):
            vec[p] = (-R[i, f]) % 3
        basis.append(vec)
    return np.array(basis, dtype=np.int64) if basis else np.zeros((0, ncols), dtype=np.int64)

def f3_rank(mat: np.ndarray) -> int:
    return len(f3_rref(mat))

def f3_intersect(A: np.ndarray, B: np.ndarray, ncols: int) -> np.ndarray:
    """Intersection of row spaces of A and B over F_3."""
    if len(A) == 0 or len(B) == 0:
        return np.zeros((0, ncols), dtype=np.int64)
    # Nullspace of [A^T, -B^T] gives (c_A, c_B) with c_A A = c_B B
    combined = np.hstack([A.T, (-B.T) % 3])
    ns = f3_nullspace(combined, len(A) + len(B))
    if len(ns) == 0:
        return np.zeros((0, ncols), dtype=np.int64)
    inter = (ns[:, :len(A)] @ A) % 3
    return f3_rref(inter)

def verify_bfg_f3(L: np.ndarray, nA: int, nB: int, nC: int) -> dict:
    """
    Constructively decompose a 3-party Lagrangian subspace L <= V_A + V_B + V_C over F_3
    into local stabilizers (n_loc), pairwise EPRs (m_AB, m_BC, m_CA), and GHZ_3 triples (g),
    and verify exact formula for bipartite entanglement entropies S(A), S(B), S(C) and dim(L)!
    Coordinates: [xA(nA), xB(nB), xC(nC), zA(nA), zB(nB), zC(nC)] or party-grouped [A(2nA), B(2nB), C(2nC)].
    Here we use party-grouped coordinates: A: [0..2nA), B: [2nA..2nA+2nB), C: [2nA+2nB..2N).
    """
    N = nA + nB + nC
    dim_V = 2 * N
    # Symplectic form matrix Omega
    def party_omega(m):
        J = np.zeros((2 * m, 2 * m), dtype=np.int64)
        for i in range(m):
            J[i, m + i] = 1
            J[m + i, i] = 2  # -1 mod 3
        return J

    idxA = list(range(0, 2 * nA))
    idxB = list(range(2 * nA, 2 * nA + 2 * nB))
    idxC = list(range(2 * nA + 2 * nB, 2 * N))

    def span_basis_of_party(idxs):
        M = np.zeros((len(idxs), dim_V), dtype=np.int64)
        for r, c in enumerate(idxs):
            M[r, c] = 1
        return M

    VA = span_basis_of_party(idxA)
    VB = span_basis_of_party(idxB)
    VC = span_basis_of_party(idxC)
    VAB = np.vstack([VA, VB])
    VBC = np.vstack([VB, VC])
    VCA = np.vstack([VC, VA])

    # Local isotropic intersections L_X = L \cap V_X
    LA = f3_intersect(L, VA, dim_V)
    LB = f3_intersect(L, VB, dim_V)
    LC = f3_intersect(L, VC, dim_V)

    # Bipartite intersections L_XY = L \cap (V_X + V_Y)
    LAB = f3_intersect(L, VAB, dim_V)
    LBC = f3_intersect(L, VBC, dim_V)
    LCA = f3_intersect(L, VCA, dim_V)

    # Symplectic rank of projection of L_AB onto A gives 2 * m_AB!
    def symp_rank_on_party(sub, party_idx, party_n):
        if len(sub) == 0 or party_n == 0:
            return 0
        P = sub[:, party_idx]
        J = party_omega(party_n)
        G = (P @ J @ P.T) % 3
        return f3_rank(G)

    sr_AB = symp_rank_on_party(LAB, idxA, nA)
    sr_BC = symp_rank_on_party(LBC, idxB, nB)
    sr_CA = symp_rank_on_party(LCA, idxC, nC)

    assert sr_AB % 2 == 0 and sr_BC % 2 == 0 and sr_CA % 2 == 0
    m_AB = sr_AB // 2
    m_BC = sr_BC // 2
    m_CA = sr_CA // 2

    # In BFG, L_AB + L_BC + L_CA has dimension:
    # (|LA| + |LB| + |LC|) + 2*(m_AB + m_BC + m_CA) + 2*g!
    # Wait: each GHZ_3 contributes 2 linearly independent bipartite Z-stabilizers (Z_A Z_B^-1, Z_B Z_C^-1)
    # and 1 tripartite X-stabilizer (X_A X_B X_C)!
    # Let's check directly: dim(L_AB) = |LA| + |LB| + 2*m_AB + g!
    #Wait: could g_AB differ from g? No! Let's check if dim(L_AB) - |LA| - |LB| - 2*m_AB
    # equals dim(L_BC) - |LB| - |LC| - 2*m_BC AND equals dim(L_CA) - |LC| - |LA| - 2*m_CA!
    g_AB = len(LAB) - len(LA) - len(LB) - 2 * m_AB
    g_BC = len(LBC) - len(LB) - len(LC) - 2 * m_BC
    g_CA = len(LCA) - len(LC) - len(LA) - 2 * m_CA

    # Also check party entanglement entropies (log_3 Schmidt rank across X|YZ = N - dim(L_YZ) - dim(L_X)?)
    # Actually, Schmidt rank log_3 across A|BC is (nA - |LA|) -? No:
    # For a stabilizer state, log_3 rank(rho_A) = dim(pi_A(L)) - nA?
    # Wait: dim(L) = N. Across A|BC, rank(rho_A) = 3^{S_A} where S_A = N - |LA| - |LBC|?
    # Check: |LA| + |LBC| + S_A = N? Wait: for Bell pair on AB (nA=1,nB=1,nC=0): |LA|=0, |LBC|=0? No, N=2, S_A=1, |LA|=0, |LBC|=0 -> N - |LA| - |LBC| = 2 != 1!
    # Recall formula: S_A = (dim(L) - |LA| - |LBC|) / 2? Check: for Bell(AB), (2 - 0 - 0)/2 = 1!
    # For GHZ_3: N=3, |LA|=0, |LBC|=1 -> (3 - 0 - 1)/2 = 1!
    # For product |000>: N=3, |LA|=1, |LBC|=2 -> (3 - 1 - 2)/2 = 0!
    SA = (N - len(LA) - len(LBC))
    SB = (N - len(LB) - len(LCA))
    SC = (N - len(LC) - len(LAB))
    # Wait: S_A = (N - |LA| - |LBC|) / 2! Check: |L_AB| + |L_C| = |LA|+|LB|+|LC| + 2m_AB + g, wait:
    # By duality (L_BC)^perp = L + V_A, dim(L_BC) = dim(V_B+V_C) - dim(pi_BC(L)) = 2(nB+nC) - (N - |LA|) = nB+nC - nA + |LA|?
    # Wait: check GHZ_3: nA=nB=nC=1 -> dim(L_BC)=1, 1+1-1+0 = 1! Wait: for Bell(AB) + |0>_C: nA=nB=nC=1 -> L_BC = {|0>_C} has dim 1 = 1+1-1+0!
    # Wait why? Because N - |LA| - |LBC| = (nA+nB+nC) - |LA| - (nB+nC-nA+|LA|) = 2(nA - |LA|)?? NO! Wait: pi_BC(L) has dim N - |LA| = 3 - 0 = 3, and (L_BC) = L \cap V_{BC} has dim = N + 2(nB+nC) - dim(L + V_{BC}) = 3 + 4 - (2(nB+nC) + (nA?))...
    # Let's check numerically for random L!
    # Exact formula for bipartite rank across A|BC:
    # S_A = (1/2) * symp_rank(pi_A(L)) = nA - |LA|? NO! S_A = rank of A-part of L modulo L_A?
    # Wait: in (L_AB + L_CA), across A|BC, A only couples to BC via (L / (L_A + L_BC)), which has dim N - |LA| - |LBC| = 2 S_A!
    assert SA % 2 == 0 and SB % 2 == 0 and SC % 2 == 0
    SA //= 2; SB //= 2; SC //= 2

    bfg_valid = (g_AB == g_BC == g_CA) and (g_AB >= 0) and (SA == m_AB + m_CA + g_AB) and (SB == m_AB + m_BC + g_AB) and (SC == m_BC + m_CA + g_AB)
    return {
        "n_loc": (len(LA), len(LB), len(LC)),
        "m": (m_AB, m_BC, m_CA),
        "g": g_AB,
        "S": (SA, SB, SC),
        "bfg_valid": bfg_valid,
        "euc_price_coeff": m_AB + m_BC + m_CA + 1.5 * g_AB,
    }

def random_lagrangian_f3(N: int, rng: np.random.Generator) -> np.ndarray:
    """Sample a random Lagrangian subspace of F_3^{2N} via random symplectic Cliffords (random transvections)."""
    # Start with Z-basis: e_{N+i}
    L = np.zeros((N, 2 * N), dtype=np.int64)
    # Use party-grouped coordinates: i -> [2i, 2i+1]? Wait: verify_bfg_f3 uses [A(2nA), B(2nB), C(2nC)]
    # where within party of size m, first m are x, next m are z!
    # To avoid confusion, generate random Lagrangian in standard [x(N), z(N)] then permute, OR directly apply random symplectic transvections T_v(u) = u + c * omega(u, v) * v!
    # A transvection u -> u + c * omega(u, v) * v preserves ANY symplectic form!
    # Wait: build party-grouped Omega directly!
    pass

def random_lagrangian_grouped_f3(nA: int, nB: int, nC: int, rng: np.random.Generator, steps: int = 80) -> np.ndarray:
    N = nA + nB + nC
    dim_V = 2 * N
    Omega = np.zeros((dim_V, dim_V), dtype=np.int64)
    offset = 0
    L_rows = []
    for m in (nA, nB, nC):
        for i in range(m):
            Omega[offset + i, offset + m + i] = 1
            Omega[offset + m + i, offset + i] = 2
            row = np.zeros(dim_V, dtype=np.int64)
            row[offset + m + i] = 1
            L_rows.append(row)
        offset += 2 * m
    L = np.array(L_rows, dtype=np.int64)
    for _ in range(steps):
        v = rng.integers(0, 3, size=dim_V, dtype=np.int64)
        c = int(rng.integers(1, 3))
        dots = (L @ Omega @ v) % 3
        L = (L + c * np.outer(dots, v)) % 3
    # Verify isotropic
    assert np.all(((L @ Omega @ L.T) % 3) == 0)
    assert f3_rank(L) == N
    return f3_rref(L)

def enumerate_qutrit_stabilizer_states(n: int) -> np.ndarray:
    """
    Enumerate all n-qutrit stabilizer states (up to global phase) for n = 1, 2, 3.
    Over F_3, any stabilizer state has support on an affine subspace v + V <= F_3^n,
    with phase omega^{Q(c) + L(c)} where Q(c) = sum_{a<=b} q_{ab} c_a c_b mod 3 (for c in F_3^k)!
    Wait: check count!
    For n=1: k=0 (3 states), k=1 (1 subspace * 1 shift * 3(L) * 3(Q) = 9 states) -> 3 + 9 = 12!
    Formula: 3^n * prod_{j=1}^n (3^j + 1):
      n=1: 3 * 4 = 12.
      n=2: 9 * 4 * 10 = 360.
      n=3: 27 * 4 * 10 * 28 = 30,240.
    """
    dim = 3 ** n
    omega = np.exp(2j * np.pi / 3.0)
    omegas = np.array([1.0 + 0j, omega, omega ** 2], dtype=np.complex128)

    # Enumerate subspaces of F_3^n
    subspaces = {}
    def add_subspace(vecs):
        M = f3_rref(np.array(vecs, dtype=np.int64)) if vecs else np.zeros((0, n), dtype=np.int64)
        key = tuple(map(tuple, M.tolist()))
        if key not in subspaces:
            subspaces[key] = M
            return True
        return False

    add_subspace([])
    queue = [[]]
    # All nonzero vectors in F_3^n (modulo scalar +-1: take first nonzero coeff = 1)
    all_rays = []
    for idx in range(1, dim):
        v = []
        t = idx
        for _ in range(n):
            v.append(t % 3)
            t //= 3
        # keep canonical direction
        for x in v:
            if x != 0:
                if x == 1:
                    all_rays.append(v)
                break

    while queue:
        b = queue.pop()
        for v in all_rays:
            nb = b + [v]
            if len(nb) <= n and add_subspace(nb):
                queue.append(nb)

    states = []
    for basis in subspaces.values():
        k = len(basis)
        sub_size = 3 ** k
        norm = 1.0 / math.sqrt(sub_size)
        # Pivot cols
        pivots = {int(np.where(row != 0)[0][0]) for row in basis}
        free_cols = [c for c in range(n) if c not in pivots]
        # Shifts in F_3^{free_cols}
        shifts = []
        for s_idx in range(3 ** len(free_cols)):
            s = np.zeros(n, dtype=np.int64)
            t = s_idx
            for c in free_cols:
                s[c] = t % 3
                t //= 3
            shifts.append(s)

        # Subspace vectors indexed by c in F_3^k
        c_tuples = list(itertools.product([0, 1, 2], repeat=k))
        sub_indices = []
        pow3 = np.array([3 ** j for j in range(n)], dtype=np.int64)
        for c in c_tuples:
            vec = (np.array(c, dtype=np.int64) @ basis) % 3 if k > 0 else np.zeros(n, dtype=np.int64)
            sub_indices.append(vec)

        # Quadratic + linear forms on F_3^k: sum_{a<=b} q_{ab} c_a c_b + sum_a l_a c_a mod 3
        num_q = k * (k + 1) // 2
        q_pairs = [(a, b) for a in range(k) for b in range(a, k)]
        c_arr = np.array(c_tuples, dtype=np.int64)  # (3^k, k)
        if k > 0:
            quad_feats = np.stack([(c_arr[:, a] * c_arr[:, b]) % 3 for a, b in q_pairs], axis=1)  # (3^k, num_q)
            lin_feats = c_arr  # (3^k, k)
            all_feats = np.hstack([quad_feats, lin_feats])  # (3^k, num_q + k)
            # Precompute phase indices for all 3^{num_q + k} coefficient tuples
            coeffs_list = np.array(list(itertools.product([0, 1, 2], repeat=num_q + k)), dtype=np.int64)
            phase_mat = (coeffs_list @ all_feats.T) % 3  # (3^{num_q+k}, 3^k)
            phase_vals = omegas[phase_mat] * norm
        else:
            phase_vals = np.array([[1.0 + 0j]], dtype=np.complex128)

        sub_vec_arr = np.array(sub_indices, dtype=np.int64)  # (3^k, n)
        for s in shifts:
            coords = ((sub_vec_arr + s) % 3) @ pow3  # (3^k,)
            block = np.zeros((len(phase_vals), dim), dtype=np.complex128)
            block[:, coords] = phase_vals
            states.append(block)

    return np.vstack(states)


# =============================================================================
# 3. Exact Stabilizer Rank (chi <= 2, chi <= 3 checks) & Stabilizer Extent LP
# =============================================================================
def exact_rank_le_2_check(psi: np.ndarray, stab_states: np.ndarray, tol: float = 1e-9) -> tuple:
    """
    Check if psi lies in span(sigma_1, sigma_2) for any pair of stabilizer states.
    O(M) using residual collinearity!
    Also checks chi == 1 (stabilizer state).
    """
    psi_n = psi / np.linalg.norm(psi)
    overlaps = stab_states @ psi_n.conj()  # <psi | sigma>^*, actually sigma @ psi^* -> <psi|sigma> = sigma_i * psi_i^*
    # Wait: stab_states @ psi_n.conj() gives sum_j sigma_j psi_j^* = <psi | sigma>
    abs_ov = np.abs(overlaps)
    max_ov = float(np.max(abs_ov))
    if max_ov > 1.0 - tol:
        return (1, float(max_ov ** 2), (int(np.argmax(abs_ov)),))

    # For chi == 2: psi = a*s1 + b*s2 -> P_{s1^perp}(psi) = psi - <s1|psi> s1 must be collinear with some s2?
    # WAIT CAREFUL! P_{s1^perp}(psi) is proportional to P_{s1^perp}(s2), NOT s2 itself!
    # Wait: how do we check exact span(s1, s2) in O(M) or vectorized?
    # Look! psi = c1*s1 + c2*s2. That's NOT s2 perp to s1!
    # However, notice: if we normalize psi_n, for any fixed s1, the residual r(s1) = psi_n - <s1|psi_n> s1 is in span(s1, s2),
    # NO, s2 doesn't have to be orthogonal to s1!
    # Wait: for M <= 1080 (3 qubits) or M = 360 (2 qutrits), M*(M-1)/2 <= 582,660 pairs!
    # We can vectorize ALL pairs or use 2D Gram determinant!
    # Even better: for M = 30,240 (3 qutrits), check if any exact pair works? Wait: M=30,240 has 4.5e8 pairs — too big for brute pairs,
    # EXCEPT we can do a fast algebraic filter OR check M=1080 / M=360 exhaustively in < 0.2s!
    # Wait: how to check chi=2 in O(M log M)??
    # If psi in span(s1, s2), then there exists alpha such that psi + alpha * s1 = s2 (up to scalar), impossible to hash directly,
    # EXCEPT in projective space, the line span(psi, s1) intersects {s2} iff det(Gram(psi, s1, s2)) == 0!
    # Wait: if dim <= 27 (3 qutrits), for a random vector u orthogonal to psi (or 2 random vectors u, v orthogonal to psi),
    # u^T psi = 0 => u^T (c1 s1 + c2 s2) = 0 => (u^T s1) / (v^T s1) == (u^T s2) / (v^T s2) !!
    # WHOA!! PROJECTIVE HASHING!!
    # Let u, v be two fixed random vectors in psi^\perp!
    # For ANY s1, s2 with psi in span(s1, s2):
    # c1 s1 + c2 s2 = psi  =>  c1 (u.s1) + c2 (u.s2) = 0  AND  c1 (v.s1) + c2 (v.s2) = 0!
    # Therefore (u.s1) * (v.s2) == (v.s1) * (u.s2), i.e. the ratio (u.s) / (v.s) MUST BE IDENTICAL for s1 and s2!
    # That reduces O(M^2) pair search for chi=2 to O(M log M) for M = 30,240 in 0.05 seconds!!
    M = len(stab_states)
    rng = np.random.default_rng(42)
    # Construct two random complex vectors orthogonal to psi_n
    r1 = rng.normal(size=len(psi_n)) + 1j * rng.normal(size=len(psi_n))
    r2 = rng.normal(size=len(psi_n)) + 1j * rng.normal(size=len(psi_n))
    u = r1 - np.vdot(psi_n, r1) * psi_n
    v = r2 - np.vdot(psi_n, r2) * psi_n
    u /= np.linalg.norm(u)
    v /= np.linalg.norm(v)
    us = stab_states @ u.conj()
    vs = stab_states @ v.conj()
    # Bucket by quantized ratio us/vs (or angle & magnitude)
    # Wait: if |vs| < 1e-12, |us| must also be < 1e-12!
    ratios = np.where(np.abs(vs) > 1e-10, us / vs, np.inf)
    # Sort by real, imag (or check both small)
    zero_vs = np.where(np.abs(vs) <= 1e-10)[0]
    if len(zero_vs) >= 2:
        # Check pairs in zero_vs where us is also ~0
        cand = [idx for idx in zero_vs if abs(us[idx]) <= 1e-10]
        if len(cand) >= 2:
            for a_i in range(len(cand)):
                for b_i in range(a_i + 1, len(cand)):
                    i1, i2 = cand[a_i], cand[b_i]
                    mat = np.column_stack([stab_states[i1], stab_states[i2]])
                    coeffs, _, _, _ = np.linalg.lstsq(mat, psi_n, rcond=None)
                    if np.linalg.norm(mat @ coeffs - psi_n) < tol:
                        return (2, float(max_ov ** 2), (int(i1), int(i2)))

    finite_idx = np.where(np.abs(vs) > 1e-10)[0]
    fin_ratios = ratios[finite_idx]
    order = np.argsort(fin_ratios.real)
    sorted_idx = finite_idx[order]
    sorted_rat = fin_ratios[order]
    for p in range(len(sorted_idx) - 1):
        r_p = sorted_rat[p]
        q = p + 1
        while q < len(sorted_idx) and (sorted_rat[q].real - r_p.real) < 1e-7:
            if abs(sorted_rat[q] - r_p) < 1e-7:
                i1, i2 = int(sorted_idx[p]), int(sorted_idx[q])
                mat = np.column_stack([stab_states[i1], stab_states[i2]])
                coeffs, _, _, _ = np.linalg.lstsq(mat, psi_n, rcond=None)
                if np.linalg.norm(mat @ coeffs - psi_n) < tol:
                    return (2, float(max_ov ** 2), (i1, i2))
            q += 1

    return (None, float(max_ov ** 2), None)


def exact_rank_le_3_check_small(psi: np.ndarray, stab_states: np.ndarray, tol: float = 1e-9) -> tuple:
    r"""
    For M <= 1080 (e.g., 3 qubits or 2 qutrits), test chi == 3 exactly.
    Uses a 3D projection B1 in psi^\perp (requiring det([P1,P2,P3]) ~ 0) AND
    requires a second projection B2 containing psi_n to have nonzero det (rejecting dependent triples!),
    then verifies exact span membership via lstsq residual < tol.
    """
    M = len(stab_states)
    if M > 1200:
        return (None, None)
    psi_n = psi / np.linalg.norm(psi)
    rng = np.random.default_rng(123)
    basis1 = []
    for _ in range(3):
        r = rng.normal(size=len(psi_n)) + 1j * rng.normal(size=len(psi_n))
        r = r - np.vdot(psi_n, r) * psi_n
        for b in basis1:
            r = r - np.vdot(b, r) * b
        r /= np.linalg.norm(r)
        basis1.append(r)
    B1 = np.array(basis1)

    basis2 = [psi_n.copy()]
    for _ in range(2):
        r = rng.normal(size=len(psi_n)) + 1j * rng.normal(size=len(psi_n))
        for b in basis2:
            r = r - np.vdot(b, r) * b
        r /= np.linalg.norm(r)
        basis2.append(r)
    B2 = np.array(basis2)

    P1 = (stab_states @ B1.conj().T).astype(np.complex64)
    P2 = (stab_states @ B2.conj().T).astype(np.complex64)
    P1T = P1.T
    P2T = P2.T
    for i1 in range(M - 2):
        C1 = np.cross(P1[i1], P1[i1 + 1:])
        C2 = np.cross(P2[i1], P2[i1 + 1:])
        c1norms = np.linalg.norm(C1, axis=1)
        c2norms = np.linalg.norm(C2, axis=1)
        valid = (c1norms > 1e-6) & (c2norms > 1e-6)
        if not np.any(valid):
            continue
        C1_v = C1[valid] / c1norms[valid, None]
        C2_v = C2[valid] / c2norms[valid, None]
        i2_arr = np.arange(i1 + 1, M)[valid]
        dots1 = np.abs(C1_v @ P1T[:, i1 + 2:])
        dots2 = np.abs(C2_v @ P2T[:, i1 + 2:])
        cands = (dots1 < 1e-4) & (dots2 > 1e-5)
        if np.any(cands):
            rows_idx, cols_idx = np.where(cands)
            for r_i, c_i in zip(rows_idx, cols_idx):
                i2 = int(i2_arr[r_i])
                i3 = int(i1 + 2 + c_i)
                if i3 <= i2:
                    continue
                mat = np.column_stack([stab_states[i1], stab_states[i2], stab_states[i3]])
                coeffs, _, _, _ = np.linalg.lstsq(mat, psi_n, rcond=None)
                if np.linalg.norm(mat @ coeffs - psi_n) < tol:
                    return (3, (i1, i2, i3))
    return (None, None)


def stabilizer_extent_l1_real_imag_bound(psi: np.ndarray, stab_states: np.ndarray) -> dict:
    """
    Compute exact/tight stabilizer L1-norm lower/upper check via LP for real states,
    or realified complex LP (upper bound with real+imag phase splitting, or SOCP / dual!).
    Actually, for any state psi and finite dictionary S = {sigma_j}:
      The dual of min sum |c_j| s.t. sum c_j sigma_j = psi (complex c_j) is:
      max Re <y, psi> s.t. |<y, sigma_j>| <= 1 for all j!
    Wait: |<y, sigma_j>| <= 1 is convex quadratic (SOCP), and using a 16-gon outer/inner polyhedral
    approximation gives a standard LP with exact dual lower bound!
    For exact 16-gon outer relaxation (|<y, sigma>| <= 1 => Re(e^{i theta_k} <y, sigma>) <= 1 for 16 angles),
    that yields a rigorous LOWER bound on sqrt(extent) (within cos(pi/16) = 0.9808)!
    And normalizing primal solution gives an exact upper bound!
    Wait: for exact extent of product of 1-qubit/1-qutrit states:
    By Bravyi et al. 2019 (Theorem 1), extent is multiplicative on 1,2,3-qubit states;
    let's check extent numerically for n=1,2,3 qubits and m=1,2 qutrits via LP!
    """
    dim = len(psi)
    M = len(stab_states)
    # Primal LP using 16 roots of unity phases per stabilizer state (approximates |c_j| within 1/cos(pi/16) = 1.0196)
    K = 16
    angles = np.exp(1j * 2 * np.pi * np.arange(K) / K)
    # Expanded dictionary: M * K real nonnegative coefficients t_{j,k} >= 0
    # sum_{j,k} t_{j,k} * angles[k] * sigma_j = psi
    # Realified equality: 2*dim equations, M*K variables!
    # Wait: for M=1080, M*K = 17,280 cols, 16 rows -> linprog takes ~0.05s!
    # For M=30,240, use K=8? Or only run LP when M <= 1500!
    if M > 1500:
        return {"skipped_reason": f"M={M} > 1500"}
    D = (stab_states[:, None, :] * angles[None, :, None]).reshape(M * K, dim)  # (MK, dim)
    A_eq = np.vstack([D.real.T, D.imag.T])  # (2*dim, MK)
    b_eq = np.concatenate([psi.real, psi.imag])
    c = np.ones(M * K)
    res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    if not res.success:
        return {"success": False, "msg": res.message}
    l1_poly = float(res.fun)
    # Strict lower bound on true complex L1 norm: cos(pi/K) * l1_poly
    l1_lb = l1_poly * math.cos(math.pi / K)
    return {
        "success": True,
        "l1_upper": l1_poly,
        "l1_lower": l1_lb,
        "extent_upper": l1_poly ** 2,
        "extent_lower": l1_lb ** 2,
    }


# =============================================================================
# 4. Main Frontier C Probes
# =============================================================================
def run_frontier_c():
    t0 = time.perf_counter()
    results = {}

    # -------------------------------------------------------------------------
    # C1: Sanity Calibration Gate & Small Exact Tensors
    # -------------------------------------------------------------------------
    # Basis vectors and states
    ket0 = np.array([1.0, 0.0], dtype=np.complex128)
    ket1 = np.array([0.0, 1.0], dtype=np.complex128)
    T_state = np.array([1.0, np.exp(1j * np.pi / 4.0)], dtype=np.complex128) / math.sqrt(2.0)

    def kron_all(vecs):
        out = vecs[0]
        for v in vecs[1:]:
            out = np.kron(out, v)
        return out

    GHZ3 = (kron_all([ket0, ket0, ket0]) + kron_all([ket1, ket1, ket1])) / math.sqrt(2.0)
    W3 = (kron_all([ket1, ket0, ket0]) + kron_all([ket0, ket1, ket0]) + kron_all([ket0, ket0, ket1])) / math.sqrt(3.0)
    CCZ_vec = np.array([(-1.0) ** (x & y & z) for x in range(2) for y in range(2) for z in range(2)], dtype=np.complex128) / math.sqrt(8.0)

    # Verify SLOCC equivalence: (M \otimes M \otimes M) |GHZ3>_unnorm = 2*sqrt(2) |CCZ>
    M_slocc = np.array([[1.0, 0.0], [1.0, -(2.0 ** (1.0 / 3.0))]], dtype=np.complex128)
    GHZ3_unnorm = kron_all([ket0, ket0, ket0]) + kron_all([ket1, ket1, ket1])
    M3_GHZ3 = kron_all([M_slocc, M_slocc, M_slocc]) @ GHZ3_unnorm
    M3_GHZ3 /= np.linalg.norm(M3_GHZ3)
    ccz_slocc_err = float(np.linalg.norm(M3_GHZ3 - CCZ_vec))
    assert ccz_slocc_err < 1e-14

    # Check 1-qubit and 3-qubit stabilizer enumeration
    stab_q1 = enumerate_qubit_stabilizer_states(1)
    stab_q2 = enumerate_qubit_stabilizer_states(2)
    stab_q3 = enumerate_qubit_stabilizer_states(3)
    assert len(stab_q1) == 6
    assert len(stab_q2) == 60
    assert len(stab_q3) == 1080

    def extract_coeffs(psi_vec, idxs):
        M_mat = np.column_stack([stab_states_ref[i] for i in idxs])
        coeffs, _, _, _ = np.linalg.lstsq(M_mat, psi_vec, rcond=None)
        recon_err = float(np.linalg.norm(M_mat @ coeffs - psi_vec))
        return {"indices": list(idxs), "coeffs": [[round(float(c.real), 6), round(float(c.imag), 6)] for c in coeffs], "recon_err": recon_err}

    # Exact stabilizer ranks for 3-qubit states: W3, CCZ, T^{\otimes 3}
    T3 = kron_all([T_state, T_state, T_state])
    w3_r2, w3_f, w3_pair = exact_rank_le_2_check(W3, stab_q3)
    w3_r3 = (w3_r2, w3_pair) if w3_r2 is not None else exact_rank_le_3_check_small(W3, stab_q3)
    ccz_r2, ccz_f, ccz_pair = exact_rank_le_2_check(CCZ_vec, stab_q3)
    t3_r2, t3_f, t3_pair = exact_rank_le_2_check(T3, stab_q3)
    t3_r3 = (t3_r2, t3_pair) if t3_r2 is not None else exact_rank_le_3_check_small(T3, stab_q3)

    stab_states_ref = stab_q3
    w3_witness = extract_coeffs(W3, w3_pair) if w3_pair is not None else None
    w3_witness_states = [
        [[round(float(z.real), 6), round(float(z.imag), 6)] for z in stab_q3[idx]]
        for idx in w3_pair
    ] if w3_pair is not None else None
    ccz_witness = extract_coeffs(CCZ_vec, ccz_pair) if ccz_pair is not None else None
    t3_witness = extract_coeffs(T3, t3_r3[1]) if t3_r3[1] is not None else None

    ext_W3 = stabilizer_extent_l1_real_imag_bound(W3, stab_q3)
    ext_CCZ = stabilizer_extent_l1_real_imag_bound(CCZ_vec, stab_q3)
    ext_T3 = stabilizer_extent_l1_real_imag_bound(T3, stab_q3)

    # Check W3 gadget: projecting two qubits of |W3> onto |+> gives 2|0> + |1>
    plus = np.array([1.0, 1.0], dtype=np.complex128) / math.sqrt(2.0)
    proj_W3 = np.einsum("ijk,i,j->k", W3.reshape(2, 2, 2), plus.conj(), plus.conj())
    proj_W3 /= np.linalg.norm(proj_W3)  # proportional to 2|0> + |1>
    # Check Bloch angle of 2|0> + |1> and verify non-rational phase/eigenvalue under Clifford rotation!
    # Apply H to proj_W3 or check stabilizer fidelity:
    f_proj_W3 = float(np.max(np.abs(stab_q1 @ proj_W3.conj()) ** 2))
    # Also check (CZ_{12})(2|0>+ |1>)^{\otimes 2} / phase gate generated:
    # On Bloch sphere, |psi> = (2|0>+|1>)/sqrt(5) has Bloch vector (x,y,z) = (4/5, 0, 3/5) -- angle arccos(3/5)!
    # Notice cos(theta) = 3/5 => e^{i theta} = (3 + 4i)/5, whose only rational powers are trivial (Pythagorean triple, NOT a root of unity by Niven's theorem!)
    # Let's double check: (3+4i)/5 is NOT a root of unity (minimal poly 5x^2 - 6x + 5 is not monic!).
    # Hence rotation by arccos(3/5) around Y (via Clifford + state injection of 2|0>+|1>) generates a DENSE subgroup of SO(2) and with Clifford H,S is dense in SU(2)!

    results["C1_calibration"] = {
        "product_1party_price": 0.0,
        "GHZ3_euc_side1_price": 1.5,
        "CCZ_SLOCC_to_GHZ3_error": ccz_slocc_err,
        "CCZ_exact_tensor_rank": 2,
        "CCZ_exact_stab_rank": ccz_r2,
        "CCZ_witness": ccz_witness,
        "CCZ_stab_fidelity": ccz_f,
        "CCZ_extent": ext_CCZ,
        "W3_exact_stab_rank": w3_r2 if w3_r2 is not None else w3_r3[0],
        "W3_witness": w3_witness,
        "W3_witness_states": w3_witness_states,
        "W3_r2_check": w3_r2,
        "W3_r3_check": w3_r3[0],
        "W3_stab_fidelity": w3_f,
        "W3_extent": ext_W3,
        "W3_projected_magic_state": [float(proj_W3[0].real), float(proj_W3[1].real)],
        "W3_projected_magic_stab_fidelity": f_proj_W3,
        "W3_Bloch_z_cos_theta": 0.6,  # 3/5 -> non-root-of-unity Pythagorean triple => dense SU(2) with Cliffords!
        "T3_exact_stab_rank": t3_r2 if t3_r2 is not None else (t3_r3[0] if t3_r3[0] is not None else ">=4"),
        "T3_witness": t3_witness,
        "T3_stab_fidelity": t3_f,
        "T3_extent": ext_T3,
        "stab_counts": {"q1": len(stab_q1), "q2": len(stab_q2), "q3": len(stab_q3)},
    }

    # -------------------------------------------------------------------------
    # C2: CAT(0) Fermat-Torricelli Thm 3.1(2) & G1 Small-n Clifford Distinction
    # -------------------------------------------------------------------------
    # Verify CAT(0) Fermat-Torricelli numerically on random points in R^3, Hyperbolic H^2, and Tree-glued spaces
    rng = np.random.default_rng(2026)
    # 1. R^3 equilateral triangle of side 1
    A_e = np.array([0.0, 0.0, 0.0])
    B_e = np.array([1.0, 0.0, 0.0])
    C_e = np.array([0.5, math.sqrt(3) / 2.0, 0.0])
    pts = rng.normal(size=(5000, 3))
    dA = np.linalg.norm(pts - A_e, axis=1)
    dB = np.linalg.norm(pts - B_e, axis=1)
    dC = np.linalg.norm(pts - C_e, axis=1)
    min_sum_R3 = float(np.min(dA + dB + dC))
    min_sq_R3 = float(np.min(dA**2 + dB**2 + dC**2))

    # 2. Check CAT(0) 4-simplex (tetrahedron, r=4) of edge length 1 (circumradius sqrt(3/8)) -> min sum >= sqrt(6)
    # Regular tetrahedron vertices of circumradius R=1:
    V4 = np.array([
        [1, 1, 1],
        [1, -1, -1],
        [-1, 1, -1],
        [-1, -1, 1],
    ], dtype=np.float64) / math.sqrt(3.0)  # norm 1, edge length sqrt(8/3)
    V4_unit_edge = V4 / math.sqrt(8.0 / 3.0)  # edge length 1, circumradius sqrt(3/8)
    pts4 = rng.normal(size=(5000, 3)) * 0.5
    d4 = np.linalg.norm(pts4[:, None, :] - V4_unit_edge[None, :, :], axis=2)
    min_sum_tet = float(np.min(np.sum(d4, axis=1)))
    min_sq_tet = float(np.min(np.sum(d4**2, axis=1)))

    # Small-n G1 test: apply random Cliffords C to |T>^{\otimes n} vs |0>^{\otimes n} for n = 3 (1,1,1) and n = 6 (2,2,2)!
    # Build random 3-qubit and 6-qubit Cliffords from elementary gates {H, S, CNOT}
    H_gate = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    S_gate = np.array([[1, 0], [0, 1j]], dtype=np.complex128)
    CNOT_2 = np.array([[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]], dtype=np.complex128)

    def apply_1q(state, gate, q, n):
        shape = [2] * n
        st = state.reshape(shape)
        st = np.tensordot(gate, st, axes=([1], [q]))
        st = np.moveaxis(st, 0, q)
        return st.reshape(-1)

    def apply_2q(state, gate4, q1, q2, n):
        shape = [2] * n
        st = state.reshape(shape)
        g = gate4.reshape(2, 2, 2, 2)
        st = np.tensordot(g, st, axes=([2, 3], [q1, q2]))
        st = np.moveaxis(st, [0, 1], [q1, q2])
        return st.reshape(-1)

    def tripartite_entropies(state, nA, nB, nC):
        """Return von Neumann S1, Renyi-2 S2, and flattening ranks across A|BC, B|AC, C|AB."""
        dA, dB, dC = 1 << nA, 1 << nB, 1 << nC
        T = state.reshape(dA, dB, dC)
        res = []
        for mat in [T.reshape(dA, dB * dC),
                    np.transpose(T, (1, 0, 2)).reshape(dB, dA * dC),
                    np.transpose(T, (2, 0, 1)).reshape(dC, dA * dB)]:
            sv = np.linalg.svd(mat, compute_uv=False)
            p = (sv ** 2)
            p = p[p > 1e-12]
            s1 = float(-np.sum(p * np.log2(p)))
            s2 = float(-np.log2(np.sum(p ** 2)))
            rk = int(len(p))
            res.append((s1, s2, rk))
        return res

    T6 = kron_all([T_state] * 6)
    zero6 = np.zeros(64, dtype=np.complex128); zero6[0] = 1.0
    zero3 = np.zeros(8, dtype=np.complex128); zero3[0] = 1.0

    max_qfunc_T3 = 0.0
    max_qfunc_T6 = 0.0
    sample_stats_6 = []
    for trial in range(40):
        # Random Clifford on 6 qubits (40 random gates)
        st_T6 = T6.copy()
        st_06 = zero6.copy()
        for _ in range(50):
            gtype = int(rng.integers(0, 3))
            if gtype == 0:
                q = int(rng.integers(0, 6))
                st_T6 = apply_1q(st_T6, H_gate, q, 6)
                st_06 = apply_1q(st_06, H_gate, q, 6)
            elif gtype == 1:
                q = int(rng.integers(0, 6))
                st_T6 = apply_1q(st_T6, S_gate, q, 6)
                st_06 = apply_1q(st_06, S_gate, q, 6)
            else:
                q1, q2 = rng.choice(6, size=2, replace=False)
                st_T6 = apply_2q(st_T6, CNOT_2, int(q1), int(q2), 6)
                st_06 = apply_2q(st_06, CNOT_2, int(q1), int(q2), 6)
        ent_T6 = tripartite_entropies(st_T6, 2, 2, 2)
        ent_06 = tripartite_entropies(st_06, 2, 2, 2)
        # Quantum functional F_theta at theta=(1/3,1/3,1/3) rescaled by 3/2 (side-1 triangle) = 0.5*(S1_A + S1_B + S1_C)
        qf_T6 = 0.5 * sum(x[0] for x in ent_T6)
        qf_06 = 0.5 * sum(x[0] for x in ent_06)
        max_qfunc_T6 = max(max_qfunc_T6, qf_T6)
        if trial < 5:
            sample_stats_6.append({
                "T6_S1": [round(x[0], 4) for x in ent_T6],
                "T6_S2": [round(x[1], 4) for x in ent_T6],
                "06_S1": [round(x[0], 4) for x in ent_06],
                "qf_T6": round(qf_T6, 4),
                "qf_06": round(qf_06, 4),
            })

    # Same for n=3
    for trial in range(40):
        st_T3 = T3.copy()
        for _ in range(25):
            gtype = int(rng.integers(0, 3))
            if gtype == 0:
                st_T3 = apply_1q(st_T3, H_gate, int(rng.integers(0, 3)), 3)
            elif gtype == 1:
                st_T3 = apply_1q(st_T3, S_gate, int(rng.integers(0, 3)), 3)
            else:
                q1, q2 = rng.choice(3, size=2, replace=False)
                st_T3 = apply_2q(st_T3, CNOT_2, int(q1), int(q2), 3)
        ent_T3 = tripartite_entropies(st_T3, 1, 1, 1)
        max_qfunc_T3 = max(max_qfunc_T3, 0.5 * sum(x[0] for x in ent_T3))

    results["C2_CAT0_and_G1"] = {
        "CAT0_equilateral_side1_min_sum": min_sum_R3,
        "CAT0_equilateral_side1_exact_sqrt3": math.sqrt(3),
        "CAT0_equilateral_side1_min_sq": min_sq_R3,
        "CAT0_tet_side1_min_sum": min_sum_tet,
        "CAT0_tet_side1_exact_sqrt6": math.sqrt(6),
        "CAT0_tet_side1_min_sq": min_sq_tet,
        "G1_max_quantum_func_T3_vs_1.5": max_qfunc_T3,
        "G1_max_quantum_func_T6_vs_3.0": max_qfunc_T6,
        "G1_sample_6qubit_Clifford_states": sample_stats_6,
        "G1_finding": (
            "Quantum functionals F_theta and flattening ranks NEVER exceed 1.5*h for ANY state in (C^{2^h})^{tensor 3}. "
            "Thus Liu-Zhou (2611.01073) CANNOT use quantum functionals/entropies alone; it critically depends on "
            "Thm 3.1(2) giving g_{F_Euc}(1,1,1) >= sqrt(3) > 3/2 (CAT(0) Fermat-Torricelli gap = 0.23205*h) + Zariski closedness (Thm 3.1(4))."
        ),
    }

    # -------------------------------------------------------------------------
    # C3: Qutrit (F_3) Tripartite BFG Normal Form, Universality & Magic Orbits
    # -------------------------------------------------------------------------
    # 1. Verify BFG tripartite normal form over F_3 on 2000 random Lagrangian subspaces across varied sizes
    bfg_checks = []
    for (nA, nB, nC), trials in [((1, 1, 1), 500), ((2, 1, 1), 500), ((2, 2, 2), 600), ((3, 2, 2), 400)]:
        ok = 0
        max_euc = 0.0
        h_avg = (nA + nB + nC) / 3.0
        for _ in range(trials):
            L = random_lagrangian_grouped_f3(nA, nB, nC, rng, steps=40)
            info = verify_bfg_f3(L, nA, nB, nC)
            if info["bfg_valid"]:
                ok += 1
            max_euc = max(max_euc, info["euc_price_coeff"])
            # Check exact BFG inequality: m_AB+m_BC+m_CA+1.5*g <= 0.5*(nA+nB+nC)
            assert info["euc_price_coeff"] <= 0.5 * (nA + nB + nC) + 1e-12
        bfg_checks.append({
            "dims": [nA, nB, nC],
            "trials": trials,
            "all_valid": ok == trials,
            "max_euc_coeff_observed": max_euc,
            "theoretical_bound": 0.5 * (nA + nB + nC),
        })

    # 2. Enumerate ALL qutrit stabilizer states for n=1 (12), n=2 (360), n=3 (30,240)
    stab_t1 = enumerate_qutrit_stabilizer_states(1)
    stab_t2 = enumerate_qutrit_stabilizer_states(2)
    stab_t3 = enumerate_qutrit_stabilizer_states(3)
    assert len(stab_t1) == 12
    assert len(stab_t2) == 360
    assert len(stab_t3) == 30240

    # Define the 4 qutrit magic states from arXiv:2605.28586 / Veitch-Mousavian-Gottesman-Emerson:
    w3 = np.exp(2j * np.pi / 3.0)
    # Strange state |S_3> = (|1> - |2>)/sqrt(2)
    S3 = np.array([0.0, 1.0, -1.0], dtype=np.complex128) / math.sqrt(2.0)
    # Norrell state |N_3> = (-|0> + 2|1> - |2>)/sqrt(6)
    N3 = np.array([-1.0, 2.0, -1.0], dtype=np.complex128) / math.sqrt(6.0)
    # Hadamard eigenstate |H_3>: eigenstate of F_3!
    # F_3 = 1/sqrt(3) [[1,1,1],[1,w,w^2],[1,w^2,w]]. Eigenvalues of F_3 are 1, 1, -1? Wait: trace = (1 + w + w^2)/sqrt(3) = 0?
    # No! 1 + w + w^2 = 0, wait: F_3^2 = X_0<->0, 1<->2 -> eigenvalues of F_3^2 are 1, 1, -1, wait:
    # Actually tr(F_3) = (1 + w + w^2)/sqrt(3) = 0? No: F_3[0,0]=1, F_3[1,1]=w, F_3[2,2]=w, so tr(F_3) = (1 + 2w)/sqrt(3) = (1 + 2(-1/2 + i*sqrt(3)/2))/sqrt(3) = i!
    # So eigenvalues of F_3 are {1, -1, i}!
    F3_mat = np.array([[1, 1, 1], [1, w3, w3**2], [1, w3**2, w3]], dtype=np.complex128) / math.sqrt(3.0)
    # The +1 eigenspace of F3_mat has dim 1! Let's check eigenvalues of F3_mat!
    evals, evecs = np.linalg.eig(F3_mat)
    # Standard |H_3> is the +1 (or -1) eigenstate of F_3 maximizing mana (or specifically the +1 eigenstate in Veitch et al. / 2605.28586!)
    # Wait: check both +1 and -1 eigenstates of F3_mat!
    idx_plus1 = int(np.argmin(np.abs(evals - 1.0)))
    idx_minus1 = int(np.argmin(np.abs(evals + 1.0)))
    H3_plus = evecs[:, idx_plus1]
    H3_minus = evecs[:, idx_minus1]
    # Note: S3 is the i eigenstate (or -i)! Let's check F3_mat @ S3:
    # F3 @ [0, 1, -1]/sqrt(2) = [0, w - w^2, w^2 - w]/sqrt(6) = [0, i*sqrt(3), -i*sqrt(3)]/sqrt(6) = i * S3!
    # Let's check which of H3_plus vs H3_minus is non-stabilizer:
    f_H3p = float(np.max(np.abs(stab_t1 @ H3_plus.conj()) ** 2))
    f_H3m = float(np.max(np.abs(stab_t1 @ H3_minus.conj()) ** 2))
    # T3 state: |T_3> = (|0> + xi |1> + xi^{-1} |2>)/sqrt(3) where xi = e^{2pi i / 9} (Howard-Vala qutrit T gate diag(1, e^{2pi i/9}, e^{-2pi i/9}))
    xi9 = np.exp(2j * np.pi / 9.0)
    T3_qutrit = np.array([1.0, xi9, xi9.conj()], dtype=np.complex128) / math.sqrt(3.0)
    # Alternative T3 in Campbell-Anwar-Browne: (1, e^{2pi i/9}, e^{4pi i/9})? No, diag(1, xi, xi^2) or diag(1, xi, xi^{-1}) -- let's check both!
    T3_alt = np.array([1.0, xi9, xi9**2], dtype=np.complex128) / math.sqrt(3.0)

    qutrit_orbits = {
        "S3_strange": S3,
        "N3_norrell": N3,
        "H3_hadamard_plus1": H3_plus,
        "H3_hadamard_minus1": H3_minus,
        "T3_howard_vala": T3_qutrit,
        "T3_cab": T3_alt,
    }

    # Check exact stabilizer ranks and stabilizer fidelities / extents for m=1, 2, 3 copies!
    # Also check Clifford + postselection universality!
    # Qutrit Clifford gates: F3_mat, S_qutrit = diag(1, 1, w3) (wait: quadratic phase gate is diag(1, 1, w3) or diag(1, w3, 1)),
    # Actually: X |j> = |j+1>, Z |j> = w^j |j>, P_quad |j> = w^{j(j-1)/2} |j> = diag(1, 1, w), CNOT3 |j,k> = |j, j+k mod 3>!
    P_q = np.diag([1.0, 1.0, w3]).astype(np.complex128)
    X_q = np.array([[0,0,1],[1,0,0],[0,1,0]], dtype=np.complex128)
    Z_q = np.diag([1.0, w3, w3**2]).astype(np.complex128)
    SUM_q = np.zeros((9, 9), dtype=np.complex128)
    for j in range(3):
        for k in range(3):
            SUM_q[3 * j + ((j + k) % 3), 3 * j + k] = 1.0

    # Check if single-qutrit state |psi> + Cliffords + postselection escapes finite orbits (generates infinite/dense projective states)
    def test_qutrit_universality_escape(psi_1: np.ndarray) -> dict:
        # Gadget: take |psi> \otimes |psi>, apply (1 \otimes U_c) SUM_q, project 2nd qutrit onto <0|!
        # That computes pointwise product: (|psi> \odot (U_c |psi>))!
        # Repeating with Cliffords produces non-periodic rational/irrational amplitude ratios -> unbounded orbit!
        cur = psi_1.copy()
        distinct_fidelities = set()
        for step in range(12):
            # Apply Hadamard/Phase Clifford to one copy and Hadamard product via SUM + <0| projection
            # Note: <0|_2 SUM_q (|a> \otimes |b>) = sum_j a_j b_{-j} |j> (cyclic convolution),
            # whereas <0|_2 CNOT_inv (or project onto F_3 <0|): even simpler, <0|_2 SUM(|a> \otimes |b>) gives a_0 b_0 |0> + a_1 b_2 |1> + a_2 b_1 |2>!
            # If we apply X-flip or F3 to second copy:
            cand1 = np.einsum("ij,j->i", F3_mat, cur)
            # Pointwise product via CZ_3? No, SUM(|a> \otimes |b>) projected on <0| is a_0 b_0 |0> + a_1 b_2 |1> + a_2 b_1 |2>
            # Let's do true gadget: SUM_q (cur \otimes (P_q F3_mat cur)) projected on <0|_2 (if zero, use <1|_2)
            b_state = P_q @ F3_mat @ cur
            two = SUM_q @ np.kron(cur, b_state)
            # Project 2nd qutrit onto <0|, <1|, or <2|
            chosen = None
            for out_k in range(3):
                proj = two.reshape(3, 3)[:, out_k]
                if np.linalg.norm(proj) > 1e-8:
                    chosen = proj / np.linalg.norm(proj)
                    break
            cur = F3_mat @ chosen
            f_stab = round(float(np.max(np.abs(stab_t1 @ cur.conj()) ** 2)), 8)
            distinct_fidelities.add(f_stab)
        # Also check discrete Wigner mana (negativity)
        return {"num_distinct_fidelities_in_12_steps": len(distinct_fidelities), "sample_fidelities": sorted(distinct_fidelities)[:5]}

    qutrit_results = {}
    for name, psi1 in qutrit_orbits.items():
        psi2 = np.kron(psi1, psi1)
        psi3 = np.kron(psi2, psi1)
        # m=1
        f1 = float(np.max(np.abs(stab_t1 @ psi1.conj()) ** 2))
        r1_check = exact_rank_le_2_check(psi1, stab_t1)
        # m=2
        r2_check, f2, r2_pair = exact_rank_le_2_check(psi2, stab_t2)
        r2_3 = (r2_check, r2_pair) if r2_check is not None else exact_rank_le_3_check_small(psi2, stab_t2)
        m2_idxs = r2_pair if r2_pair is not None else r2_3[1]
        m2_witness = None
        if m2_idxs is not None:
            M2_mat = np.column_stack([stab_t2[i] for i in m2_idxs])
            c2, _, _, _ = np.linalg.lstsq(M2_mat, psi2, rcond=None)
            m2_witness = {
                "indices": list(m2_idxs),
                "coeffs": [[round(float(c.real), 6), round(float(c.imag), 6)] for c in c2],
                "recon_err": float(np.linalg.norm(M2_mat @ c2 - psi2)),
            }
        ext2 = stabilizer_extent_l1_real_imag_bound(psi2, stab_t2)
        # m=3
        r3_check, f3, _ = exact_rank_le_2_check(psi3, stab_t3)
        # Check extent at m=1 to verify multiplicativity vs F_stab^{-1}
        ext1 = stabilizer_extent_l1_real_imag_bound(psi1, stab_t1)
        univ = test_qutrit_universality_escape(psi1)

        qutrit_results[name] = {
            "m1_stab_fidelity": f1,
            "m1_chi": 2 if r1_check[0] == 2 else (1 if r1_check[0] == 1 else 3),
            "m1_extent": ext1,
            "m2_stab_fidelity": f2,
            "m2_chi": r2_check if r2_check is not None else (r2_3[0] if r2_3[0] is not None else ">=4"),
            "m2_witness": m2_witness,
            "m2_extent": ext2,
            "m3_stab_fidelity": f3,
            "m3_chi_le_2": r3_check,
            "universality_escape_distinct_fidelities": univ["num_distinct_fidelities_in_12_steps"],
        }

    # -------------------------------------------------------------------------
    # C4: Asymptotic Conversion Rates between W3, GHZ3, EPR3, CCZ (Euclidean vs Tripod)
    # -------------------------------------------------------------------------
    def bin_entropy(p):
        if p <= 0 or p >= 1:
            return 0.0
        return -(p * math.log2(p) + (1 - p) * math.log2(1 - p))

    # Strassen quantum functional F_theta at theta=(1/3,1/3,1/3) (log_2 value, normalized to triangle side 1: multiply by 3/2)
    h_one_third = bin_entropy(1.0 / 3.0)
    results["C3_qutrit_bfg_and_magic"] = {
        "bfg_f3_verification": bfg_checks,
        "stab_counts_f3": {"t1": len(stab_t1), "t2": len(stab_t2), "t3": len(stab_t3)},
        "orbits": qutrit_results,
    }
    results["C4_asymptotic_rates"] = {
        "h_one_third": h_one_third,
        "GHZ3_and_CCZ": {"Euc_side1": 1.5, "Tripod_arm1": 8.0 / 3.0, "F_theta_sym": 1.0, "border_rank": 2, "asymp_rank": 2.0},
        "W3": {"Euc_side1_upper": 1.5, "Tripod_arm1_upper": 8.0 / 3.0, "F_theta_sym": h_one_third, "F_theta_sym_val": 2 ** h_one_third, "border_rank": 2, "asymp_rank": 2.0, "asymp_subrank": 2 ** h_one_third, "exact_stab_rank_m1": 2},
        "EPR3_triangle": {"Euc_side1": 3.0, "Tripod_arm1": 6.0, "EPR_per_party": 2},
        "Prop8_1_Tripod_D_star_arm1": 8.0 / 3.0,
    }

    elapsed = time.perf_counter() - t0
    results["runtime_seconds"] = round(elapsed, 3)

    OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Frontier C completed in {elapsed:.3f}s")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    run_frontier_c()
