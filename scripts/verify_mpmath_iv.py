r"""85-dps mpmath.iv interval-arithmetic independent audit for 7-qubit C_3(7)\SC(7) witnesses."""
import mpmath as mp

mp.mp.dps = 90
mp.iv.dps = 85


def iv_conj(z):
    return mp.iv.mpc(z.real, -z.imag)


def make_u7_star_iv(with_t0=False):
    """Build exact 128-entry monomial representation of U_7^* (optionally right-multiplied by T_0)."""
    n = 7
    N = 1 << n
    zeta8 = mp.iv.exp(mp.iv.mpc(0, mp.iv.pi / 4))
    perm = [0] * N
    amp = [mp.iv.mpc(1, 0)] * N
    for x in range(N):
        u0, u1, u2, u3 = (x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
        v0, v1, v2 = (x >> 4) & 1, (x >> 5) & 1, (x >> 6) & 1
        pb = (u2 & u3 & v0) ^ (u1 & u3 & v1) ^ (u1 & u2 & v2)
        nv0 = v0 ^ (u0 & u1)
        nv1 = v1 ^ (u0 & u2)
        nv2 = v2 ^ (u0 & u3)
        perm[x] = u0 | (u1 << 1) | (u2 << 2) | (u3 << 3) | (nv0 << 4) | (nv1 << 5) | (nv2 << 6)
        phase = mp.iv.mpc(-1, 0) if pb else mp.iv.mpc(1, 0)
        if with_t0 and u0:
            phase = phase * zeta8
        amp[x] = phase
    return perm, amp


def compose_monomial(u2, u1):
    p2, a2 = u2
    p1, a1 = u1
    N = len(p1)
    return ([p2[p1[x]] for x in range(N)], [a2[p1[x]] * a1[x] for x in range(N)])


def adjoint_monomial(u):
    p, a = u
    N = len(p)
    ip = [0] * N
    ia = [mp.iv.mpc(0, 0)] * N
    for x in range(N):
        ip[p[x]] = x
        ia[p[x]] = iv_conj(a[x])
    return ip, ia


def contains_zero(z, tol_exp=-80):
    tol = mp.mpf(10) ** tol_exp
    return (mp.mpf(0) in z.real) and (mp.mpf(0) in z.imag) and (abs(z.real.b - z.real.a) < tol) and (abs(z.imag.b - z.imag.a) < tol)


def verify_iv():
    n = 7
    N = 1 << n
    Xs = [([x ^ (1 << i) for x in range(N)], [mp.iv.mpc(1, 0)] * N) for i in range(n)]
    Zs = [(list(range(N)), [mp.iv.mpc(-1 if ((x >> i) & 1) else 1, 0) for x in range(N)]) for i in range(n)]
    unit_phases = [mp.iv.mpc(1, 0), mp.iv.mpc(-1, 0), mp.iv.mpc(0, 1), mp.iv.mpc(0, -1)]

    for label, with_t0 in [("U7_star", False), ("U7_star_T0", True)]:
        U = make_u7_star_iv(with_t0=with_t0)
        Udag = adjoint_monomial(U)
        prod_p, prod_a = compose_monomial(Udag, U)
        assert prod_p == list(range(N))
        for x in range(N):
            assert contains_zero(prod_a[x] - mp.iv.mpc(1, 0))
        for P in Xs + Zs:
            C = compose_monomial(U, compose_monomial(P, Udag))
            Cdag = adjoint_monomial(C)
            for Q in Xs + Zs:
                R = compose_monomial(C, compose_monomial(Q, Cdag))
                rp, ra = R
                a = rp[0]
                s0 = ra[0]
                assert any(contains_zero(s0 - up) for up in unit_phases)
                b = 0
                for j in range(n):
                    if contains_zero(ra[1 << j] + s0):
                        b |= (1 << j)
                    else:
                        assert contains_zero(ra[1 << j] - s0)
                for x in range(N):
                    assert rp[x] == (x ^ a)
                    target = -s0 if ((b & x).bit_count() & 1) else s0
                    assert contains_zero(ra[x] - target)
        print(f"mpmath.iv 85-dps PASS: {label} (unitarity + all 14x14=196 C_3 Clifford conjugations verified!)")


if __name__ == "__main__":
    verify_iv()
