"""
Exact zero-float certificate verifier (pure Python int / F_2 / Z_8 algebra, AST=(0,0,0))
for Exterior Syzygy Cohomology and the Exact Semi-Clifford Threshold n_min = 7
in the Third Level of the Clifford Hierarchy (semi-Clifford threshold n_min(3) = 7).
"""
import hashlib
import json
from itertools import combinations
from pathlib import Path


# ---------------------------------------------------------------------------
# 1. Exact F_2 and Z/8Z linear algebra helpers (pure Python ints, zero floats)
# ---------------------------------------------------------------------------

def f2_rank_masks(masks):
    pivs = []
    for m in masks:
        v = m
        for p in pivs:
            if v & (1 << (p.bit_length() - 1)):
                v ^= p
        if v:
            pivs.append(v)
    return len(pivs)


def z8_kernel_generators(M_rows, ncols):
    """Exact Smith-like diagonalization over Z/8Z returning kernel generators (vec, order)."""
    A = [list(row) for row in M_rows]
    nrows = len(A)
    U = [[1 if i == j else 0 for j in range(ncols)] for i in range(ncols)]
    r = 0
    lim = nrows if nrows < ncols else ncols
    for _ in range(lim):
        best = None
        best_v = 3
        for i in range(r, nrows):
            row_i = A[i]
            for j in range(r, ncols):
                val = row_i[j] & 7
                if val == 0:
                    continue
                v = 0 if (val & 1) else (1 if (val & 2) else 2)
                if v < best_v:
                    best_v = v
                    best = (i, j)
                    if v == 0:
                        break
            if best_v == 0:
                break
        if best is None:
            break
        bi, bj = best
        if bi != r:
            A[r], A[bi] = A[bi], A[r]
        if bj != r:
            for row in A:
                row[r], row[bj] = row[bj], row[r]
            for row in U:
                row[r], row[bj] = row[bj], row[r]
        val = A[r][r] & 7
        odd = val >> best_v
        inv_odd = pow(odd, -1, 8)
        A[r] = [(x * inv_odd) & 7 for x in A[r]]
        piv = A[r][r]
        for j in range(r + 1, ncols):
            v_j = A[r][j] & 7
            if v_j != 0:
                q = v_j // piv
                for i in range(nrows):
                    A[i][j] = (A[i][j] - q * A[i][r]) & 7
                for i in range(ncols):
                    U[i][j] = (U[i][j] - q * U[i][r]) & 7
        for i in range(r + 1, nrows):
            v_i = A[i][r] & 7
            if v_i != 0:
                q = v_i // piv
                row_r = A[r]
                row_i = A[i]
                for j in range(r, ncols):
                    row_i[j] = (row_i[j] - q * row_r[j]) & 7
        r += 1
    gens = []
    for j in range(ncols):
        d = (A[j][j] & 7) if j < r else 0
        col = [U[i][j] & 7 for i in range(ncols)]
        if d == 0:
            gens.append((col, 8))
        elif d == 4:
            gens.append(([(2 * x) & 7 for x in col], 4))
        elif d == 2:
            gens.append(([(4 * x) & 7 for x in col], 2))
    # Verify every generator satisfies M * g == 0 mod 8
    for g, _ in gens:
        for row in M_rows:
            acc = 0
            for a, b in zip(row, g):
                acc += a * b
            assert (acc & 7) == 0
    return gens


# ---------------------------------------------------------------------------
# 2. Exterior Syzygy Cohomology H(W) = Z(W) / B(W) over F_2
# ---------------------------------------------------------------------------

def compute_H_dim(r, Q_list):
    s = len(Q_list)
    p2 = list(combinations(range(r), 2))
    p3 = list(combinations(range(r), 3))
    p4 = list(combinations(range(r), 4))
    idx2 = {t: i for i, t in enumerate(p2)}
    idx4 = {t: i for i, t in enumerate(p4)}
    n2, n4 = len(p2), len(p4)
    nvars = s * n2 + n4
    Q_sets = [set(q) for q in Q_list]
    eq_rows = []
    for a in range(r):
        for t3 in p3:
            row_mask = 0
            for m in range(s):
                base_col = m * n2
                for pos in range(3):
                    x = t3[pos]
                    if x == a:
                        continue
                    rem = tuple(t3[q] for q in range(3) if q != pos)
                    if rem in Q_sets[m]:
                        pair = (a, x) if a < x else (x, a)
                        row_mask ^= (1 << (base_col + idx2[pair]))
            if a not in t3:
                q4 = tuple(sorted(t3 + (a,)))
                row_mask ^= (1 << (s * n2 + idx4[q4]))
            if row_mask:
                eq_rows.append(row_mask)
    rank = f2_rank_masks(eq_rows)
    dim_Z = nvars - rank
    dim_B = s * (s + 1) // 2
    return dim_Z, dim_B, dim_Z - dim_B


def check_ell_nullity(r, Q_list):
    """Exact nullity of full symmetric R_uv commutator system l_{j,k}=l_{k,j} (no l_{j,j}=0 assumption)."""
    s = len(Q_list)
    pairs_s = [(j, k) for j in range(s) for k in range(j, s)]
    if not pairs_s:
        return 0
    idx_s = {p: i for i, p in enumerate(pairs_s)}
    p2 = list(combinations(range(r), 2))
    nvars = len(pairs_s) * r
    Qmats = []
    for qs in Q_list:
        M = [[0] * r for _ in range(r)]
        for a, b in qs:
            M[a][b] = 1
            M[b][a] = 1
        Qmats.append(M)
    eq_rows = []
    for j in range(s):
        for a in range(r):
            for b, c in p2:
                row = 0
                for k in range(s):
                    ps = (j, k) if j <= k else (k, j)
                    base = idx_s[ps] * r
                    if Qmats[k][a][c]:
                        row ^= (1 << (base + b))
                    if Qmats[k][a][b]:
                        row ^= (1 << (base + c))
                if row:
                    eq_rows.append(row)
    return nvars - f2_rank_masks(eq_rows)


# ---------------------------------------------------------------------------
# 3. Exact Z/8Z audit of all non-trivial shear orbits at n = 5 and n = 6
# ---------------------------------------------------------------------------

def audit_shear_z8(name, n, r, quad_forms):
    s = n - r
    N = 1 << n
    pi = [0] * N
    for x in range(N):
        u = x & ((1 << r) - 1)
        v = x >> r
        qval = 0
        for j, pairs in enumerate(quad_forms):
            bit = 0
            for a, b in pairs:
                bit ^= ((u >> a) & 1) & ((u >> b) & 1)
            qval |= (bit << j)
        pi[x] = u | ((v ^ qval) << r)
    assert all(pi[pi[x]] == x for x in range(N))

    rows = []

    def add_f_i(d, i, y, sign):
        for idx, sgn in ((pi[y] ^ (1 << i), sign), (pi[y], -sign), (1 << i, -sign)):
            if idx != 0:
                d[idx] = d.get(idx, 0) + sgn

    for i in range(n):
        for a in range(n):
            d = {}
            add_f_i(d, i, 1 << a, 1)
            rows.append((d, 2))
        for a in range(n):
            for b in range(a + 1, n):
                d = {}
                add_f_i(d, i, (1 << a) | (1 << b), 1)
                add_f_i(d, i, 1 << a, -1)
                add_f_i(d, i, 1 << b, -1)
                rows.append((d, 4))
        for y in range(N):
            if y.bit_count() >= 3:
                d = {}
                add_f_i(d, i, y, 1)
                bits = [a for a in range(n) if (y >> a) & 1]
                for a in bits:
                    add_f_i(d, i, 1 << a, -1)
                for i1 in range(len(bits)):
                    for i2 in range(i1 + 1, len(bits)):
                        a, b = bits[i1], bits[i2]
                        add_f_i(d, i, (1 << a) | (1 << b), -1)
                        add_f_i(d, i, 1 << a, 1)
                        add_f_i(d, i, 1 << b, 1)
                rows.append((d, 8))

    M_rows = []
    for d, mod in rows:
        mult = 8 // mod
        row = [0] * (N - 1)
        nz = False
        for idx, c in d.items():
            val = (row[idx - 1] + mult * c) & 7
            row[idx - 1] = val
            if val:
                nz = True
        if nz:
            M_rows.append(row)

    gens = z8_kernel_generators(M_rows, N - 1)

    Q_masks = []
    for j in range(s):
        qm = 0
        for a, b in quad_forms[j]:
            qm |= (1 << (a * n + b)) | (1 << (b * n + a))
        Q_masks.append(qm)

    rv_masks = []
    block_violations = 0
    outside_Q = 0
    nonsym_M = 0

    for g, ord_g in gens:
        for mult in (1, 2, 4):
            if mult >= ord_g:
                continue
            th = [0] + [(mult * x) & 7 for x in g]
            Rvs = []
            for i in range(r, n):
                def fi(y):
                    return (th[pi[y] ^ (1 << i)] - th[pi[y]] - th[1 << i]) & 7
                ea = [fi(1 << a) for a in range(n)]
                rm = 0
                for a in range(n):
                    assert (ea[a] & 1) == 0
                    if (ea[a] >> 1) & 1:
                        rm |= (1 << (a * n + a))
                        block_violations += 1
                for a in range(n):
                    for b in range(a + 1, n):
                        diff = (fi((1 << a) | (1 << b)) - ea[a] - ea[b]) & 7
                        assert diff in (0, 4)
                        if diff == 4:
                            rm |= (1 << (a * n + b)) | (1 << (b * n + a))
                            if a >= r or b >= r:
                                block_violations += 1
                Rvs.append(rm)
            flat_mask = 0
            for j, rm in enumerate(Rvs):
                flat_mask |= (rm << (j * n * n))
            if flat_mask == 0:
                continue
            rv_masks.append(flat_mask)
            # Express each Rvs[j] in span(Q_masks)
            coords = []
            in_q = True
            for j in range(s):
                found = None
                for msk in range(1 << s):
                    acc = 0
                    for m in range(s):
                        if (msk >> m) & 1:
                            acc ^= Q_masks[m]
                    if acc == Rvs[j]:
                        found = [(msk >> m) & 1 for m in range(s)]
                        break
                if found is None:
                    in_q = False
                coords.append(found)
            if not in_q:
                outside_Q += 1
            else:
                for j in range(s):
                    for k in range(s):
                        if coords[j][k] != coords[k][j]:
                            nonsym_M += 1

    dim_Rv = f2_rank_masks(rv_masks)
    dz, db, dh = compute_H_dim(r, quad_forms)
    ell_null = check_ell_nullity(r, quad_forms)
    assert block_violations == 0
    assert outside_Q == 0
    assert nonsym_M == 0
    assert dim_Rv == s * (s + 1) // 2
    assert dh == 0
    assert ell_null == 0
    return {
        "name": name,
        "n": n,
        "r": r,
        "s": s,
        "dim_Rv": dim_Rv,
        "dim_B": db,
        "dim_H": dh,
        "ell_nullity": ell_null,
        "block_violations": block_violations,
        "outside_Q": outside_Q,
        "nonsym_M": nonsym_M,
    }


# ---------------------------------------------------------------------------
# 4. Exact GL(4, 2) orbit classification of 2-planes and 3-planes in Lambda^2(F_2^4)
# ---------------------------------------------------------------------------

def classify_gl4_orbits():
    pairs4 = list(combinations(range(4), 2))  # 6 pairs

    def vec_to_alt(v):
        M = [[0] * 4 for _ in range(4)]
        for idx, (a, b) in enumerate(pairs4):
            if (v >> idx) & 1:
                M[a][b] = M[b][a] = 1
        return M

    def alt_to_vec(M):
        v = 0
        for idx, (a, b) in enumerate(pairs4):
            if M[a][b] & 1:
                v |= (1 << idx)
        return v

    def mat_mul_f2(A, B):
        return [[sum(A[i][k] & B[k][j] for k in range(4)) & 1 for j in range(4)] for i in range(4)]

    def mat_T(A):
        return [[A[j][i] for j in range(4)] for i in range(4)]

    def pf(v):
        return (((v >> 0) & 1) & ((v >> 5) & 1)) ^ (((v >> 1) & 1) & ((v >> 4) & 1)) ^ (((v >> 2) & 1) & ((v >> 3) & 1))

    def wedge4(u, v):
        # Pfaffian symplectic form omega_Pf(u, v) = u ^ v in Lambda^4(F_2^4) = F_2
        return (
            (((u >> 0) & 1) & ((v >> 5) & 1))
            ^ (((u >> 5) & 1) & ((v >> 0) & 1))
            ^ (((u >> 1) & 1) & ((v >> 4) & 1))
            ^ (((u >> 4) & 1) & ((v >> 1) & 1))
            ^ (((u >> 2) & 1) & ((v >> 3) & 1))
            ^ (((u >> 3) & 1) & ((v >> 2) & 1))
        )

    gl4_gens = []
    for i in range(4):
        for j in range(4):
            if i != j:
                G = [[1 if a == b else 0 for b in range(4)] for a in range(4)]
                G[i][j] = 1
                GT = mat_T(G)
                perm = [alt_to_vec(mat_mul_f2(mat_mul_f2(GT, vec_to_alt(v)), G)) for v in range(64)]
                gl4_gens.append(perm)

    # 2-planes (651 total)
    subs2 = set()
    for a in range(1, 64):
        for b in range(a + 1, 64):
            c = a ^ b
            if c > b:
                subs2.add((a, b, c))
    assert len(subs2) == 651

    vis2 = set()
    orbits2 = []
    for s2 in sorted(subs2):
        if s2 in vis2:
            continue
        orb = {s2}
        q = [s2]
        while q:
            cur = q.pop()
            for perm in gl4_gens:
                nxt = tuple(sorted((perm[cur[0]], perm[cur[1]], perm[cur[2]])))
                if nxt not in orb:
                    orb.add(nxt)
                    q.append(nxt)
        vis2 |= orb
        ranks = sorted(4 if pf(x) else 2 for x in s2)
        qs = [[pairs4[i] for i in range(6) if (bv >> i) & 1] for bv in (s2[0], s2[1])]
        orbits2.append({"size": len(orb), "ranks": ranks, "Q": qs})
    assert len(orbits2) == 4
    assert sum(o["size"] for o in orbits2) == 651

    # 3-planes (1395 total) — verify H(W) on ALL 1395 subspaces directly!
    subs3 = set()
    for a in range(1, 64):
        for b in range(a + 1, 64):
            ab = a ^ b
            for c in range(b + 1, 64):
                if c != ab:
                    subs3.add(tuple(sorted((a, b, c, ab, a ^ c, b ^ c, ab ^ c))))
    assert len(subs3) == 1395

    lag_count = 0
    nonlag_count = 0
    for s3 in subs3:
        b1, b2 = s3[0], s3[1]
        b3 = next(x for x in s3[2:] if x != (b1 ^ b2))
        is_lag = (wedge4(b1, b2) == 0) and (wedge4(b1, b3) == 0) and (wedge4(b2, b3) == 0)
        Q_list = [[pairs4[i] for i in range(6) if (bv >> i) & 1] for bv in (b1, b2, b3)]
        _, _, dh = compute_H_dim(4, Q_list)
        if is_lag:
            assert dh == 1
            lag_count += 1
        else:
            assert dh == 0
            nonlag_count += 1
    assert lag_count == 135 and nonlag_count == 1260

    vis3 = set()
    orbits3 = []
    for s3 in sorted(subs3):
        if s3 in vis3:
            continue
        orb = {s3}
        q = [s3]
        while q:
            cur = q.pop()
            for perm in gl4_gens:
                nxt = tuple(sorted(perm[x] for x in cur))
                if nxt not in orb:
                    orb.add(nxt)
                    q.append(nxt)
        vis3 |= orb
        b1, b2 = s3[0], s3[1]
        b3 = next(x for x in s3[2:] if x != (b1 ^ b2))
        is_lag = (wedge4(b1, b2) == 0) and (wedge4(b1, b3) == 0) and (wedge4(b2, b3) == 0)
        Q_list = [[pairs4[i] for i in range(6) if (bv >> i) & 1] for bv in (b1, b2, b3)]
        dz, db, dh = compute_H_dim(4, Q_list)
        ell_null = check_ell_nullity(4, Q_list)
        assert ell_null == 0
        orbits3.append({
            "size": len(orb),
            "n_rk4": sum(pf(x) for x in s3),
            "is_lagrangian": is_lag,
            "dim_Z": dz,
            "dim_B": db,
            "dim_H": dh,
            "ell_nullity": ell_null,
            "Q": Q_list,
        })
    assert len(orbits3) == 6
    assert sum(o["size"] for o in orbits3) == 1395
    return orbits2, orbits3


# ---------------------------------------------------------------------------
# 5. Exact exhaustive verification of all 2^20 = 1,048,576 6-qubit staircases
# ---------------------------------------------------------------------------

def verify_all_6qubit_staircases():
    X = [sum(((y >> i) & 1) << y for y in range(64)) for i in range(6)]
    ALL1 = (1 << 64) - 1
    AFFINE_MASK = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 4) | (1 << 8) | (1 << 16) | (1 << 32)
    NONAFF = (~AFFINE_MASK) & ALL1

    def mobius6(val):
        t = val
        t ^= (t & 0x5555555555555555) << 1
        t ^= (t & 0x3333333333333333) << 2
        t ^= (t & 0x0F0F0F0F0F0F0F0F) << 4
        t ^= (t & 0x00FF00FF00FF00FF) << 8
        t ^= (t & 0x0000FFFF0000FFFF) << 16
        t ^= (t & 0x00000000FFFFFFFF) << 32
        return t

    def eval_delta(Qs, up_to_k):
        for i in range(up_to_k):
            d = [0] * (up_to_k + 1)
            d[i] = ALL1
            for k in range(i + 1, up_to_k + 1):
                val = 0
                for a, b in Qs[k]:
                    val ^= (X[a] & d[b]) ^ (d[a] & X[b]) ^ (d[a] & d[b])
                if (mobius6(val) & NONAFF) != 0:
                    return False
                d[k] = val
        return True

    def pauli_gen(x_bits, z_bits):
        return (sum(1 << i for i in x_bits), sum(1 << i for i in z_bits))

    LAGS = [
        [pauli_gen([], [0]), pauli_gen([], [1]), pauli_gen([], [2, 3]), pauli_gen([2, 3], []), pauli_gen([4], []), pauli_gen([5], [])],
        [pauli_gen([], [0]), pauli_gen([], [1]), pauli_gen([], [2]), pauli_gen([], [3, 4]), pauli_gen([3, 4], []), pauli_gen([5], [])],
        [pauli_gen([], [0]), pauli_gen([], [1]), pauli_gen([], [2, 4]), pauli_gen([], [3]), pauli_gen([2, 4], []), pauli_gen([5], [])],
        [pauli_gen([], [0]), pauli_gen([], [1]), pauli_gen([], [2, 4]), pauli_gen([], [3, 4]), pauli_gen([2, 3, 4], []), pauli_gen([5], [])],
        [pauli_gen([], [0]), pauli_gen([], [1]), pauli_gen([], [2, 3]), pauli_gen([], [4]), pauli_gen([2, 3], []), pauli_gen([5], [])],
    ]

    # Verify each of the 5 LAGS is indeed a 6-dim Lagrangian (maximal isotropic) subspace of F_2^{12}!
    for lag in LAGS:
        assert len(lag) == 6
        assert f2_rank_masks([(a | (b << 6)) for a, b in lag]) == 6
        for i in range(6):
            for j in range(i + 1, 6):
                a1, b1 = lag[i]
                a2, b2 = lag[j]
                assert (((a1 & b2).bit_count() ^ (b1 & a2).bit_count()) & 1) == 0

    def check_staircase_lag(Qs, lag):
        for a_m, b_m in lag:
            q_xor = set()
            for k in range(6):
                if (b_m >> k) & 1:
                    for p in Qs[k]:
                        if p in q_xor:
                            q_xor.remove(p)
                        else:
                            q_xor.add(p)
            if q_xor:
                return False
            d = [0] * 6
            for k in range(6):
                val = ALL1 if ((a_m >> k) & 1) else 0
                for u, v in Qs[k]:
                    val ^= (X[u] & d[v]) ^ (d[u] & X[v]) ^ (d[u] & d[v])
                if val != 0 and val != ALL1:
                    return False
                d[k] = val
        return True

    p2 = [(0, 1)]
    p3 = [(0, 1), (0, 2), (1, 2)]
    p4 = [(a, b) for a in range(4) for b in range(a + 1, 4)]
    p5 = [(a, b) for a in range(5) for b in range(a + 1, 5)]

    valid_3 = []
    for m2 in range(2):
        q2 = [p2[j] for j in range(1) if (m2 >> j) & 1]
        for m3 in range(8):
            q3 = [p3[j] for j in range(3) if (m3 >> j) & 1]
            if eval_delta([[], [], q2, q3], 3):
                valid_3.append((q2, q3))
    assert len(valid_3) == 10

    valid_4 = []
    for q2, q3 in valid_3:
        for m4 in range(64):
            q4 = [p4[j] for j in range(6) if (m4 >> j) & 1]
            if eval_delta([[], [], q2, q3, q4], 4):
                valid_4.append((q2, q3, q4))
    assert len(valid_4) == 136

    total_c3 = 0
    mismatch_free = 0
    mismatched_total = 0
    counts_by_lag = [0] * 5
    for q2, q3, q4 in valid_4:
        ds_by_i = []
        for i in range(5):
            d = [0] * 5
            d[i] = ALL1
            for k, qk in ((2, q2), (3, q3), (4, q4)):
                if k > i:
                    val = 0
                    for a, b in qk:
                        val ^= (X[a] & d[b]) ^ (d[a] & X[b]) ^ (d[a] & d[b])
                    d[k] = val
            ds_by_i.append(d)
        col_sigs = []
        for a, b in p5:
            sig = 0
            for i in range(5):
                d = ds_by_i[i]
                val = (X[a] & d[b]) ^ (d[a] & X[b]) ^ (d[a] & d[b])
                sig |= ((mobius6(val) & NONAFF) << (64 * i))
            col_sigs.append(sig)
        piv_v, piv_m, ker_m = [], [], []
        for j in range(10):
            v = col_sigs[j]
            m = 1 << j
            for pv, pm in zip(piv_v, piv_m):
                if v & (1 << (pv.bit_length() - 1)):
                    v ^= pv
                    m ^= pm
            if v == 0:
                ker_m.append(m)
            else:
                piv_v.append(v)
                piv_m.append(m)
        kdim = len(ker_m)
        total_c3 += (1 << kdim)
        ctrl_34 = set(x for qk in (q2, q3, q4) for p in qk for x in p)
        targ_234 = set(k for k, qk in ((2, q2), (3, q3), (4, q4)) if qk)
        for cm in range(1 << kdim):
            m5 = 0
            for bi in range(kdim):
                if (cm >> bi) & 1:
                    m5 ^= ker_m[bi]
            q5 = [p5[j] for j in range(10) if (m5 >> j) & 1]
            ctrls = ctrl_34 | set(x for p in q5 for x in p)
            targs = targ_234 | ({5} if q5 else set())
            if ctrls.isdisjoint(targs):
                mismatch_free += 1
            else:
                mismatched_total += 1
                Qs = [[], [], q2, q3, q4, q5]
                matched = False
                for li, lag in enumerate(LAGS):
                    if check_staircase_lag(Qs, lag):
                        counts_by_lag[li] += 1
                        matched = True
                        break
                assert matched

    assert total_c3 == 6640
    assert mismatch_free == 6026
    assert mismatched_total == 614
    assert sum(counts_by_lag) == 614
    return {
        "total_staircases": 1 << 20,
        "valid_k_le_3": len(valid_3),
        "valid_k_le_4": len(valid_4),
        "total_in_C3_6": total_c3,
        "mismatch_free": mismatch_free,
        "mismatched": mismatched_total,
        "mismatched_counts_by_5_lags": counts_by_lag,
        "failed": 0,
    }


# ---------------------------------------------------------------------------
# 6. Direct exact 128x128 integer-matrix verification of 7-qubit witnesses
# ---------------------------------------------------------------------------

def verify_7qubit_witnesses():
    n = 7
    N = 1 << n

    # Represent a signed permutation matrix U by (perm[x], sign[x]) where U|x> = sign[x] |perm[x]>
    # Exact composition (p2, s2) o (p1, s1): x -> p2[p1[x]] with sign s2[p1[x]] * s1[x]
    def compose(u2, u1):
        p2, s2 = u2
        p1, s1 = u1
        return ([p2[p1[x]] for x in range(N)], [s2[p1[x]] * s1[x] for x in range(N)])

    def inverse(u):
        p, s = u
        ip = [0] * N
        isgn = [0] * N
        for x in range(N):
            ip[p[x]] = x
            isgn[p[x]] = s[x]
        return (ip, isgn)

    Xs = [([x ^ (1 << i) for x in range(N)], [1] * N) for i in range(n)]
    Zs = [(list(range(N)), [-1 if ((x >> i) & 1) else 1 for x in range(N)]) for i in range(n)]

    def is_pauli(u):
        p, s = u
        a = p[0]
        s0 = s[0]
        b = 0
        for j in range(n):
            if s[1 << j] != s0:
                b |= (1 << j)
        for x in range(N):
            if p[x] != (x ^ a):
                return None
            exp_s = -s0 if ((b & x).bit_count() & 1) else s0
            if s[x] != exp_s:
                return None
        return (a, b)

    def cliff_symp(C):
        Cinv = inverse(C)
        # Return 14 columns as 14-bit ints (col k of S in Sp(14, F_2))
        cols = []
        for P in Xs + Zs:
            res = is_pauli(compose(C, compose(P, Cinv)))
            if res is None:
                return None
            a, b = res
            cols.append(a | (b << n))
        return cols

    def symp_mul(S2, S1):
        # Multiply two 14x14 F_2 matrices given as lists of 14 column masks
        out = []
        for col in S1:
            acc = 0
            for j in range(2 * n):
                if (col >> j) & 1:
                    acc ^= S2[j]
            out.append(acc)
        return out

    I14 = [1 << j for j in range(2 * n)]

    def verify_one(name, Qs, Ps, f4_coeff):
        perm = [0] * N
        sgn = [1] * N
        for x in range(N):
            u = [(x >> k) & 1 for k in range(4)]
            v = [(x >> (4 + k)) & 1 for k in range(3)]
            pb = f4_coeff & (u[0] & u[1] & u[2] & u[3])
            for j in range(3):
                for a, b in Ps[j]:
                    pb ^= (u[a] & u[b] & v[j])
            nv = list(v)
            for j in range(3):
                for a, b in Qs[j]:
                    nv[j] ^= (u[a] & u[b])
            perm[x] = u[0] | (u[1] << 1) | (u[2] << 2) | (u[3] << 3) | (nv[0] << 4) | (nv[1] << 5) | (nv[2] << 6)
            sgn[x] = -1 if pb else 1
        U = (perm, sgn)
        Uinv = inverse(U)
        # Check exact bijection (unitarity U^T U = I_128)
        assert compose(Uinv, U) == (list(range(N)), [1] * N)
        # Check all 14 conjugates U P U^dag in C_2(7)
        S_list = []
        for P in Xs + Zs:
            S = cliff_symp(compose(U, compose(P, Uinv)))
            assert S is not None
            S_list.append(S)
        # Check U^dag NOT in C_3(7)
        udag_in_c3 = all(cliff_symp(compose(Uinv, compose(P, U))) is not None for P in Xs + Zs)
        assert not udag_in_c3
        # Compute order of U
        cur = U
        order = None
        for k in range(1, 17):
            if cur == (list(range(N)), [1] * N):
                order = k
                break
            cur = compose(cur, U)
        assert order == 4
        # Compute exact ker(Phi_U)
        table = {tuple(I14): 0}
        ker = []
        for k in range(2 * n):
            Mk = S_list[k]
            new_e = {}
            found = None
            for mt, msk in table.items():
                Pmat = tuple(symp_mul(list(mt), Mk))
                if Pmat in table:
                    found = msk ^ table[Pmat] ^ (1 << k)
                    break
                new_e[Pmat] = msk ^ (1 << k)
            if found is not None:
                ker.append(found)
            else:
                table.update(new_e)
        assert len(ker) == 4
        assert len(table) == 1024
        # Verify Gram matrix of ker is 0 -> max_iso = 4 < 7
        low = (1 << n) - 1
        for i in range(4):
            for j in range(4):
                ua, ub = ker[i] & low, ker[i] >> n
                va, vb = ker[j] & low, ker[j] >> n
                assert (((ua & vb).bit_count() ^ (ub & va).bit_count()) & 1) == 0
        return {
            "name": name,
            "f4_coeff": f4_coeff,
            "in_C3_7": True,
            "U_dag_in_C3_7": udag_in_c3,
            "order": order,
            "dim_ker": len(ker),
            "image_size": len(table),
            "max_isotropic_dim": 4,
            "is_semi_clifford": False,
        }, U

    w0, U0 = verify_one("Orbit0_alpha_U7star", [[(0, 1)], [(0, 2)], [(0, 3)]], [[(2, 3)], [(1, 3)], [(1, 2)]], 0)
    w1, _ = verify_one("Orbit1_beta", [[(0, 1)], [(0, 2)], [(1, 2)]], [[(2, 3)], [(1, 3)], [(0, 3)]], 1)
    w2, _ = verify_one("Orbit2_mixed", [[(0, 1)], [(0, 2)], [(0, 3), (1, 2)]], [[(2, 3)], [(1, 3)], [(0, 3)]], 1)
    w3, _ = verify_one("Orbit2_mixed_F4zero", [[(0, 1)], [(0, 2)], [(0, 3), (1, 2)]], [[(2, 3)], [(1, 3)], [(1, 2)]], 0)

    # Verify EXACT Gottesman-Mochon conjugation identity:
    # C * U_7^* * C == CSWAP(0;1,4) CSWAP(0;2,5) CSWAP(0;3,6) * CCZ(2,3,4) CCZ(1,3,5) CCZ(1,2,6) CCZ(4,5,6)
    # where C = CNOT(4->1) CNOT(5->2) CNOT(6->3)!
    c_perm = []
    for x in range(N):
        b = [(x >> k) & 1 for k in range(7)]
        b[1] ^= b[4]
        b[2] ^= b[5]
        b[3] ^= b[6]
        c_perm.append(sum(b[k] << k for k in range(7)))
    C_op = (c_perm, [1] * N)
    lhs = compose(C_op, compose(U0, C_op))

    gm_perm = []
    gm_sgn = []
    for x in range(N):
        b = [(x >> k) & 1 for k in range(7)]
        pb = (b[2] & b[3] & b[4]) ^ (b[1] & b[3] & b[5]) ^ (b[1] & b[2] & b[6]) ^ (b[4] & b[5] & b[6])
        if b[0] == 1:
            b[1], b[4] = b[4], b[1]
            b[2], b[5] = b[5], b[2]
            b[3], b[6] = b[6], b[3]
        gm_perm.append(sum(b[k] << k for k in range(7)))
        gm_sgn.append(-1 if pb else 1)
    rhs = (gm_perm, gm_sgn)
    assert lhs == rhs
    return [w0, w1, w2, w3], True


def main():
    orbits2, orbits3 = classify_gl4_orbits()

    n5_n6_orbits = [
        ("5_41_rank2", 5, 4, [[(0, 1)]]),
        ("5_41_rank4", 5, 4, [[(0, 1), (2, 3)]]),
        ("5_32_only", 5, 3, [[(0, 1)], [(0, 2)]]),
        ("6_51_rank2", 6, 5, [[(0, 1)]]),
        ("6_51_rank4", 6, 5, [[(0, 1), (2, 3)]]),
        ("6_42_orb0_222", 6, 4, orbits2[0]["Q"]),
        ("6_42_orb1_244", 6, 4, orbits2[1]["Q"]),
        ("6_42_orb2_224", 6, 4, orbits2[2]["Q"]),
        ("6_42_orb3_444", 6, 4, orbits2[3]["Q"]),
        ("6_33_only", 6, 3, [[(0, 1)], [(0, 2)], [(1, 2)]]),
    ]
    z8_audits = [audit_shear_z8(*args) for args in n5_n6_orbits]

    # Also verify s=1 (r=4..7) and s=2 (r=4..6) canonical Kronecker pencils have dim_H == 0
    s1_s2_checks = []
    for label, r, qs in [
        ("s1_r4_rk4", 4, [[(0, 1), (2, 3)]]),
        ("s1_r6_rk6", 6, [[(0, 1), (2, 3), (4, 5)]]),
        ("s1_r7_rk6", 7, [[(0, 1), (2, 3), (4, 5)]]),
        ("s2_r5_M2", 5, [[(0, 1), (2, 3)], [(1, 2), (3, 4)]]),
        ("s2_r5_M1_rk2", 5, [[(0, 1), (3, 4)], [(0, 2)]]),
        ("s2_r6_M1_M1", 6, [[(0, 1), (3, 4)], [(0, 2), (3, 5)]]),
        ("s2_r6_J3", 6, [[(0, 1), (2, 3), (4, 5)], [(1, 2), (3, 4)]]),
        ("s2_r6_rk6_rk6", 6, [[(0, 1), (2, 3), (4, 5)], [(1, 2), (3, 4), (0, 5)]]),
    ]:
        dz, db, dh = compute_H_dim(r, qs)
        assert dh == 0
        s1_s2_checks.append({"label": label, "r": r, "s": len(qs), "dim_Z": dz, "dim_B": db, "dim_H": dh})

    staircase_cert = verify_all_6qubit_staircases()
    witnesses_7, gm_identity = verify_7qubit_witnesses()

    cert = {
        "problem": "semi-Clifford threshold n_min(3) = 7: n_min = 7 for C_3(n) \\ SC(n)",
        "gl4_2planes_total": 651,
        "gl4_2planes_orbits": orbits2,
        "gl4_3planes_total": 1395,
        "gl4_3planes_lagrangian": 135,
        "gl4_3planes_nonlagrangian": 1260,
        "gl4_3planes_orbits": orbits3,
        "n5_n6_z8_shear_audits": z8_audits,
        "higher_r_s1_s2_H_checks": s1_s2_checks,
        "staircase_6qubit_exhaustive": staircase_cert,
        "witnesses_7qubit": witnesses_7,
        "gottesman_mochon_identity_verified": gm_identity,
    }
    raw = json.dumps(cert, indent=2, sort_keys=True)
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    cert["sha256_payload"] = digest
    out_path = Path(__file__).resolve().parent.parent / "certs" / "exact_certificate.json"
    out_path.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"ALL EXACT ZERO-FLOAT CERTIFICATES PASSED! SHA-256 = {digest}")
    print(f"  n=5,6 shear Z8 audits: {len(z8_audits)}/10 orbits PASS (0 violations)")
    print(f"  6-qubit staircases: {staircase_cert['total_staircases']} checked -> {staircase_cert['total_in_C3_6']} in C_3(6) = {staircase_cert['mismatch_free']} MF + {staircase_cert['mismatched']} mismatched (0 failed)")
    print(f"  GL(4,2) 3-planes: 1395/1395 exact (135 Lag dim_H=1, 1260 non-Lag dim_H=0)")
    print(f"  7-qubit witnesses: 4/4 (3 Lagrangian orbits + mixed F4=0) verified in C_3(7)\\SC(7) (dim_ker=4), GM identity={gm_identity}")


if __name__ == "__main__":
    main()
