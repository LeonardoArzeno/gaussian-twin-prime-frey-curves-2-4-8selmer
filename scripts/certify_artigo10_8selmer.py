"""
Standalone GRH-free, BSD-free 8-Selmer certification script for Artigo 10.
Certifies via 2-descent + exact Cassels-Tate pairing on E' = E_{w, 1+i} / <(0,0)>
over L' = Q(i, sqrt((1+i)*w)) (degree 4 over Q, certified GRH-free via bnfcertify == 1):
  - 3 rank-2 controls:   w in {9 - 16i, 21 + 4i, 1 + 24i (inert w' = 23i)}  --> CT(E') = +1
  - 3 Sha = (Z/4Z)^2 targets: w in {-3 - 20i, 25 - 24i, -31 + 16i}           --> CT(E') = -1
    (proving unconditionally rank E(Q(i)) = 0 and Sha(E/Q(i))[2^inf] == (Z/4Z)^2!)
  - Extra good primes {3, 5, 7, 11} injected on E_{-3-20i, 1+i} (each verified == +1).

Author: Leonardo Arzeno (ORCID: 0009-0006-0536-4673)
"""

from cypari import pari

pari.allocatemem(512_000_000)
K = pari.nfinit("y^2 + 1")
pr_lam = pari.idealprimedec(K, 2)[0]
I_nf = pari("Mod(y, y^2 + 1)")
LAM_nf = pari("Mod(1 + y, y^2 + 1)")
to_nf = lambda a, b: pari(f"Mod({a} + {b}*y, y^2 + 1)")
lam_basis_K = [to_nf(1, 1), to_nf(0, 1), to_nf(5, 0), to_nf(1, 2)]


def rat_p(a, b):
    return max(abs(a), abs(b)) if (a == 0 or b == 0) else (a * a + b * b)


def build_Lprime(a, b):
    c, d = a - b, a + b
    pol_str = f"u^4 - ({2*c})*u^2 + ({c*c + d*d})"
    L = pari.bnfinit(pol_str, 1)
    assert int(pari.bnfcertify(L)) == 1
    u = pari(f"Mod(u, {pol_str})")
    i_L = (u * u - c) / d
    w_L = a + b * i_L
    lam_L = 1 + i_L
    wp_L = w_L - lam_L
    gamma = -(w_L + lam_L) + 2 * u
    gamma_bar = -(w_L + lam_L) - 2 * u
    return L, pol_str, u, i_L, lam_L, w_L, wp_L, gamma, gamma_bar


def conj_L(x, pol_str):
    return pari(f"Mod({pari.subst(pari.lift(x), 'u', '-u')}, {pol_str})")


def exact_L_S2_gens(L, pol_str, S_primes):
    gens = [pari(f"Mod({pari.lift(pari(f'bnfinit({pol_str}, 1).tu[2]'))}, {pol_str})")]
    for g in pari(f"bnfinit({pol_str}, 1).fu"):
        gens.append(pari(f"Mod({pari.lift(g)}, {pol_str})"))
    cl = L[7][0]
    cyc = [int(x) for x in cl[1]]
    cl_gens = cl[2]
    S_vecs = [[int(x) for x in pari.bnfisprincipal(L, P, 0)] for P in S_primes]
    m = len(S_primes)
    for j, ord_j in enumerate(cyc):
        if ord_j % 2 == 0:
            I2 = pari.idealpow(L, cl_gens[j], ord_j // 2)
            gens.append(pari.nfbasistoalg(L, pari.bnfisprincipal(L, pari.idealpow(L, I2, 2))[1]))
    for mask in range(1, 1 << m):
        tot = [0] * len(cyc)
        for bit in range(m):
            if (mask >> bit) & 1:
                for j in range(len(cyc)):
                    tot[j] = (tot[j] + S_vecs[bit][j]) % cyc[j]
        if all((tot[j] % 2 == 0) for j in range(len(cyc)) if cyc[j] % 2 == 0):
            idl = pari.matid(4)
            for bit in range(m):
                if (mask >> bit) & 1:
                    idl = pari.idealmul(L, idl, S_primes[bit])
            for j in range(len(cyc)):
                neg_t = (-tot[j]) % cyc[j]
                sj = (neg_t // 2) % cyc[j] if cyc[j] % 2 == 0 else (neg_t * pow(2, -1, cyc[j])) % cyc[j]
                if sj != 0:
                    idl = pari.idealmul(L, idl, pari.idealpow(L, cl_gens[j], 2 * sj))
            princ = pari.bnfisprincipal(L, idl)
            assert all(int(x) == 0 for x in princ[0])
            gens.append(pari.nfbasistoalg(L, princ[1]))
    return gens


def solve_conic_over_nf(F_bnf, pol_F, a_el, b_el, c_el):
    D = -b_el / a_el
    rhs = c_el / a_el
    rts = pari.nfroots(F_bnf, pari(f"x^2 - ({pari.lift(D)})"))
    if len(rts) > 0:
        s = pari(f"Mod({pari.lift(rts[0])}, {pol_F})")
        x, y, z = (rhs + 1) / 2, (rhs - 1) / (2 * s), pari(f"Mod(1, {pol_F})")
        assert a_el * x * x + b_el * y * y == c_el * z * z
        return x, y, z
    rnf_init = pari.rnfisnorminit(F_bnf, pari(f"x^2 - ({pari.lift(D)})"))
    sol, q = pari.rnfisnorm(rnf_init, rhs)
    qrts = pari.nfroots(F_bnf, pari(f"x^2 - ({pari.lift(q)})"))
    sq = pari(f"Mod({pari.lift(qrts[0])}, {pol_F})")
    sp = pari.lift(sol)
    x = pari(f"Mod({pari.lift(pari.polcoef(sp, 0))}, {pol_F})") * sq
    y = pari(f"Mod({pari.lift(pari.polcoef(sp, 1))}, {pol_F})") * sq
    z = pari(f"Mod(1, {pol_F})")
    assert a_el * x * x + b_el * y * y == c_el * z * z
    return x, y, z


def sqrt_padic_F(F_bnf, x_el, P, is_dyadic=False):
    pi_P = pari.nfbasistoalg(F_bnf, P[1])
    v = int(pari.idealval(F_bnf, x_el, P))
    u = x_el / (pi_P ** v)
    if not is_dyadic:
        pr_mod = pari.nfmodprinit(F_bnf, P)
        s = pari.nfbasistoalg(F_bnf, pari.nfmodprlift(F_bnf, pari.sqrt(pari.nfmodpr(F_bnf, u, pr_mod)), pr_mod))
        for _ in range(4):
            s = (s + u / s) / 2
        return s * (pi_P ** (v // 2))
    e = int(P[2])
    need = 2 * e + 1
    for mask in range(1 << (e + 3)):
        cand = 1 + 0 * pi_P
        for k in range(e + 3):
            if (mask >> k) & 1:
                cand = cand + (pi_P ** (k + 1))
        diff = cand * cand - u
        if diff == 0 or int(pari.idealval(F_bnf, diff, P)) >= need:
            s = cand
            for _ in range(5):
                s = (s + u / s) / 2
            return s * (pi_P ** (v // 2))
    raise RuntimeError("dyadic sqrt")


def certify_8selmer_curve(a, b, label, expected_ct, inject_good_primes=False):
    wa, wb = a - 1, b - 1
    pw, pwp = rat_p(a, b), rat_p(wa, wb)
    L, pol_str, u, i_L, lam_L, w_L, wp_L, gamma, gamma_bar = build_Lprime(a, b)
    S_primes = []
    for p_rat, el_L in [(2, lam_L), (pw, w_L), (pwp, wp_L)]:
        for P in pari.idealprimedec(L, p_rat):
            if int(pari.idealval(L, el_L, P)) > 0:
                S_primes.append(P)
    raw_gens = exact_L_S2_gens(L, pol_str, S_primes)

    probes = []
    for P in S_primes:
        pi_P = pari.nfbasistoalg(L, P[1])
        probes.append((P, pi_P))
        if int(pari.idealnorm(L, P)) % 2 == 0:
            for extra in [i_L, u, 1 + 2 * i_L, 5 + 0 * u, 1 + 2 * u, 3 + 0 * u, 1 + pi_P, 1 + pi_P ** 3, 1 + pi_P ** 5]:
                probes.append((P, extra))
        else:
            for k in range(2, 80):
                if int(pari.idealval(L, k, P)) == 0 and int(pari.nfhilbert(L, k, pi_P, P)) == -1:
                    probes.append((P, k + 0 * u))
                    break
    for q in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
        for P in pari.idealprimedec(L, q):
            if int(pari.idealnorm(L, P)) % 2 == 1:
                probes.append((P, pari.nfbasistoalg(L, P[1])))
                break

    def sig(x):
        s = 0
        for idx, (P, b0) in enumerate(probes):
            if int(pari.nfhilbert(L, x, b0, P)) == -1:
                s |= (1 << idx)
        return s

    basis_gens, basis_sigs = [], []
    for g in raw_gens:
        x = sig(g)
        for bs in basis_sigs:
            x = min(x, x ^ bs)
        if x != 0:
            basis_gens.append(g)
            basis_sigs.append(x)

    def L_to_K(z):
        pol = pari.lift(z)
        c0, c2 = pari.polcoef(pol, 0), pari.polcoef(pol, 2)
        c, d = a - b, a + b
        return pari(f"Mod(({c0 + c2*c}) + ({c2*d})*y, y^2 + 1)")

    def K_to_L(x_K):
        pol = pari.lift(x_K)
        return pari.polcoef(pol, 0) + pari.polcoef(pol, 1) * i_L

    pr_w_K = [P for P in pari.idealprimedec(K, pw) if int(pari.idealval(K, to_nf(a, b), P)) > 0][0]
    pr_wp_K = [P for P in pari.idealprimedec(K, pwp) if int(pari.idealval(K, to_nf(wa, wb), P)) > 0][0]
    pi_w_K, pi_wp_K = pari.nfbasistoalg(K, pr_w_K[1]), pari.nfbasistoalg(K, pr_wp_K[1])

    def k_vec(x_K):
        vl = tuple((1 - int(pari.nfhilbert(K, x_K, bb, pr_lam))) // 2 for bb in lam_basis_K)
        vw = (
            int(pari.idealval(K, x_K, pr_w_K)) % 2,
            (1 - int(pari.nfhilbert(K, x_K / (pi_w_K ** int(pari.idealval(K, x_K, pr_w_K))), pi_w_K, pr_w_K))) // 2,
        )
        vwp = (
            int(pari.idealval(K, x_K, pr_wp_K)) % 2,
            (1 - int(pari.nfhilbert(K, x_K / (pi_wp_K ** int(pari.idealval(K, x_K, pr_wp_K))), pi_wp_K, pr_wp_K))) // 2,
        )
        return (vl, vw, vwp)

    K_gens = [I_nf, LAM_nf, to_nf(a, b), to_nf(wa, wb)]
    k_lookup = {}
    for m in range(16):
        el = to_nf(1, 0)
        for bit in range(4):
            if (m >> bit) & 1:
                el = el * K_gens[bit]
        k_lookup[k_vec(el)] = m
    gen_norm_masks = [k_lookup[k_vec(L_to_K(g * conj_L(g, pol_str)))] for g in basis_gens]

    def build_local_map_L(p_rat, el_L):
        Ps = [P for P in pari.idealprimedec(L, p_rat) if int(pari.idealval(L, el_L, P)) > 0]
        P_bases = []
        for P in Ps:
            pi_P = pari.nfbasistoalg(L, P[1])
            if p_rat == 2:
                cands = [
                    pi_P, i_L, u, 1 + 2 * u, 1 + 2 * i_L, 1 + 2 * u * i_L, 1 + 4 * u, 1 + 4 * i_L, 3 + 0 * u, 5 + 0 * u,
                    1 + pi_P, 1 + pi_P ** 2, 1 + pi_P ** 3, 1 + pi_P ** 4, 1 + pi_P ** 5, 1 + pi_P ** 6, 1 + pi_P ** 7, 1 + pi_P ** 8,
                    1 + i_L * pi_P, 1 + i_L * pi_P ** 2, 1 + i_L * pi_P ** 3, 1 + i_L * pi_P ** 5,
                ]
                M_all = [[(1 - int(pari.nfhilbert(L, x, y, P))) // 2 for y in cands] for x in cands]
                idx_sel, b_f2 = [], []
                for idx, row in enumerate(M_all):
                    x = sum(v << j for j, v in enumerate(row))
                    for bb in b_f2:
                        x = min(x, x ^ bb)
                    if x:
                        b_f2.append(x)
                        idx_sel.append(idx)
                        if len(idx_sel) == 6:
                            break
                P_bases.append((P, [cands[idx] for idx in idx_sel]))
            else:
                ns = None
                for k in range(2, 100):
                    if int(pari.idealval(L, k, P)) == 0 and int(pari.nfhilbert(L, k, pi_P, P)) == -1:
                        ns = k + 0 * u
                        break
                if ns is None:
                    for k1 in range(1, 15):
                        for k2 in range(1, 15):
                            cand = k1 + k2 * u
                            if int(pari.idealval(L, cand, P)) == 0 and int(pari.nfhilbert(L, cand, pi_P, P)) == -1:
                                ns = cand
                                break
                        if ns is not None:
                            break
                P_bases.append((P, [pi_P, ns]))
        return Ps, P_bases, lambda x_L: tuple((1 - int(pari.nfhilbert(L, x_L, bb, P))) // 2 for P, bs in P_bases for bb in bs)

    _, PB_lam, vecL_lam = build_local_map_L(2, lam_L)
    _, _, vecL_w = build_local_map_L(pw, w_L)
    _, _, vecL_wp = build_local_map_L(pwp, wp_L)
    A_Ep, B_Ep = 2 * (to_nf(a, b) + LAM_nf), to_nf(wa, wb) ** 2

    def local_img_Ep(pr_K, vec_L_fn, is_lam, target_size):
        pi_K = pari.nfbasistoalg(K, pr_K[1])
        if is_lam:
            vk = lambda x: tuple((1 - int(pari.nfhilbert(K, x, bb, pr_lam))) // 2 for bb in lam_basis_K)
            is_sq = lambda x: all(int(pari.nfhilbert(K, x, bb, pr_lam)) == 1 for bb in lam_basis_K)
        else:
            vk = lambda x: (
                int(pari.idealval(K, x, pr_K)) % 2,
                (1 - int(pari.nfhilbert(K, x / (pi_K ** int(pari.idealval(K, x, pr_K))), pi_K, pr_K))) // 2,
            )
            is_sq = lambda x: (int(pari.idealval(K, x, pr_K)) % 2 == 0) and int(
                pari.nfhilbert(K, x / (pi_K ** int(pari.idealval(K, x, pr_K))), pi_K, pr_K)
            ) == 1
        img = {((0,) * (4 if is_lam else 2), vec_L_fn(1 + 0 * u))}

        def add_pt(vk_x, vl_x):
            p = (vk_x, vl_x)
            if p not in img:
                img.update({(tuple(x ^ y for x, y in zip(g[0], p[0])), tuple(x ^ y for x, y in zip(g[1], p[1]))) for g in list(img)})

        add_pt(vk(B_Ep), vec_L_fn(-gamma))
        small = [to_nf(u0, v0) for u0 in range(-4, 5) for v0 in range(-4, 5) if (u0, v0) != (0, 0)]
        for k in (range(-3, 7) if is_lam else range(-2, 4)):
            if len(img) == target_size:
                break
            pk = pi_K ** k
            for s in small:
                if len(img) == target_size:
                    break
                for base in [to_nf(0, 0), -to_nf(wa, wb), to_nf(wa, wb), -A_Ep / 2]:
                    x = base + pk * s
                    if x == 0:
                        continue
                    rhs = x * (x * x + A_Ep * x + B_Ep)
                    if rhs != 0 and is_sq(rhs):
                        xL = K_to_L(x)
                        if xL != gamma:
                            add_pt(vk(x), vec_L_fn(xL - gamma))
        assert len(img) == target_size
        return img, vk

    img_l, vk_l = local_img_Ep(pr_lam, vecL_lam, True, 8)
    img_w, vk_w = local_img_Ep(pr_w_K, vecL_w, False, 2)
    img_wp, vk_wp = local_img_Ep(pr_wp_K, vecL_wp, False, 4)

    nb = len(basis_gens)
    b_vl, b_vw, b_vwp = [vecL_lam(g) for g in basis_gens], [vecL_w(g) for g in basis_gens], [vecL_wp(g) for g in basis_gens]
    d0_map = {}
    for m, name in [(0, "1"), (1, "i"), (8, "w'"), (9, "i*w'")]:
        el = to_nf(1, 0)
        for bit in range(4):
            if (m >> bit) & 1:
                el = el * K_gens[bit]
        d0_map[m] = (name, el, vk_l(el), vk_w(el), vk_wp(el))
    sel2_Ep = []
    xor_t = lambda t1, t2: tuple(x ^ y for x, y in zip(t1, t2))
    zl, zw, zwp = (0,) * len(b_vl[0]), (0,) * len(b_vw[0]), (0,) * len(b_vwp[0])
    for mask in range(1 << nb):
        nmask = 0
        for bit in range(nb):
            if (mask >> bit) & 1:
                nmask ^= gen_norm_masks[bit]
        if nmask not in d0_map:
            continue
        vl, vw, vwp = zl, zw, zwp
        for bit in range(nb):
            if (mask >> bit) & 1:
                vl = xor_t(vl, b_vl[bit])
                vw = xor_t(vw, b_vw[bit])
                vwp = xor_t(vwp, b_vwp[bit])
        name, d0_K, d0_vl, d0_vw, d0_vwp = d0_map[nmask]
        if (d0_vl, vl) in img_l and (d0_vw, vw) in img_w and (d0_vwp, vwp) in img_wp:
            delta = 1 + 0 * u
            for bit in range(nb):
                if (mask >> bit) & 1:
                    delta = delta * basis_gens[bit]
            sel2_Ep.append((nmask, name, d0_K, delta))
    assert len(sel2_Ep) == 8

    alpha = [x for x in sel2_Ep if x[0] == 1][0]
    beta = [x for x in sel2_Ep if x[0] == 8][0]
    tors = [x for x in sel2_Ep if x[0] == 0 and sig(x[3]) != 0][0]
    a0_K, a0_L, da = alpha[2], K_to_L(alpha[2]), alpha[3]
    da_bar = conj_L(da, pol_str)
    p0_K, q0_K, N_da_K = L_to_K((da + da_bar) / 2), L_to_K((da - da_bar) / (2 * u)), L_to_K(da * da_bar)
    Uk, Y1k, Z0k = solve_conic_over_nf(K, "y^2 + 1", to_nf(1, 0), -N_da_K, -to_nf(2, 0) * q0_K)
    X1k = (Uk - p0_K * Y1k) / q0_K
    cX, cY, cZ = q0_K * X1k + p0_K * Y1k, p0_K * X1k + q0_K * LAM_nf * to_nf(a, b) * Y1k, 2 * Z0k
    Z1_g, Z2_g, Z0_g = solve_conic_over_nf(L, pol_str, a0_L, -da, gamma)

    extra_rat_primes = {2, pw, pwp}
    if inject_good_primes:
        extra_rat_primes |= {3, 5, 7, 11}
    for el_k in [cX, cY, cZ, p0_K, q0_K]:
        if el_k != 0:
            nk = pari.norm(el_k)
            for part in [pari.numerator(nk), pari.denominator(nk)]:
                if int(part) > 1:
                    for pp in pari.factor(part)[0]:
                        extra_rat_primes.add(int(pp))
    for el_l in [a0_L * Z1_g, da * Z2_g, gamma * Z0_g, da]:
        if el_l != 0:
            nl = pari.norm(el_l)
            for part in [pari.numerator(nl), pari.denominator(nl)]:
                if int(part) > 1:
                    for pp in pari.factor(part)[0]:
                        extra_rat_primes.add(int(pp))

    all_K_primes = []
    for p_rat in sorted(extra_rat_primes):
        for pr_K in pari.idealprimedec(K, p_rat):
            if p_rat in (2, pw, pwp) or (inject_good_primes and p_rat in (3, 5, 7, 11)):
                all_K_primes.append((p_rat, pr_K))
            else:
                vals_k = [int(pari.idealval(K, el, pr_K)) for el in [cX, cY, cZ] if el != 0]
                need = (min(vals_k) != 0) if vals_k else False
                if not need:
                    pi_K = pari.nfbasistoalg(K, pr_K[1])
                    for P in pari.idealprimedec(L, p_rat):
                        if int(pari.idealval(L, K_to_L(pi_K), P)) > 0:
                            vals_l = [int(pari.idealval(L, el, P)) for el in [a0_L * Z1_g, da * Z2_g, gamma * Z0_g] if el != 0]
                            if vals_l and min(vals_l) != 0:
                                need = True
                                break
                if need:
                    all_K_primes.append((p_rat, pr_K))

    def find_pt(p_rat, pr_K, seed=0):
        pi_K = pari.nfbasistoalg(K, pr_K[1])
        is_dyad = (p_rat == 2)
        is_sq_K = (
            (lambda x: all(int(pari.nfhilbert(K, x, bb, pr_lam)) == 1 for bb in lam_basis_K))
            if is_dyad
            else (
                lambda x: (int(pari.idealval(K, x, pr_K)) % 2 == 0)
                and int(pari.nfhilbert(K, x / (pi_K ** int(pari.idealval(K, x, pr_K))), pi_K, pr_K)) == 1
            )
        )
        Ps_above = [P for P in pari.idealprimedec(L, p_rat) if int(pari.idealval(L, K_to_L(pi_K), P)) > 0]
        P_tests = []
        for P in Ps_above:
            if is_dyad:
                bs = PB_lam[0][1]
                P_tests.append((P, lambda x, P=P, bs=bs: all(int(pari.nfhilbert(L, x, bb, P)) == 1 for bb in bs)))
            else:
                pi_P = pari.nfbasistoalg(L, P[1])
                P_tests.append(
                    (
                        P,
                        lambda x, P=P, pi_P=pi_P: (int(pari.idealval(L, x, P)) % 2 == 0)
                        and int(pari.nfhilbert(L, x / (pi_P ** int(pari.idealval(L, x, P))), pi_P, P)) == 1,
                    )
                )
        found = 0
        small = [to_nf(u0, v0) for u0 in range(-5, 6) for v0 in range(-5, 6) if (u0, v0) != (0, 0)]
        for k in (range(-2, 7) if is_dyad else [0, 1, -1, 2]):
            pk = pi_K ** k
            for s in small:
                for base in [to_nf(0, 0), -to_nf(wa, wb), to_nf(wa, wb), -A_Ep / 2]:
                    x = base + pk * s
                    if x == 0:
                        continue
                    q1 = x / a0_K
                    if not is_sq_K(q1):
                        continue
                    xL = K_to_L(x)
                    if xL == gamma:
                        continue
                    q2 = (xL - gamma) / da
                    if not all(tfn(q2) for _, tfn in P_tests):
                        continue
                    z1_L = K_to_L(sqrt_padic_F(K, q1, pr_K, is_dyadic=is_dyad))
                    if len(Ps_above) == 1:
                        z2_L = sqrt_padic_F(L, q2, Ps_above[0], is_dyadic=is_dyad)
                    else:
                        P1, P2 = Ps_above[0], Ps_above[1]
                        s1, s2 = sqrt_padic_F(L, q2, P1, False), sqrt_padic_F(L, q2, P2, False)
                        e12 = pari.idealaddtoone(L, pari.idealpow(L, P1, 6), pari.idealpow(L, P2, 6))
                        z2_L = pari.nfbasistoalg(L, e12[1]) * s1 + pari.nfbasistoalg(L, e12[0]) * s2
                    Xc = L_to_K((z2_L + conj_L(z2_L, pol_str)) / 2)
                    Yc = L_to_K((z2_L - conj_L(z2_L, pol_str)) / (2 * u))
                    L23_v = cX * Xc + cY * Yc + cZ
                    L12_v = a0_L * Z1_g * z1_L - da * Z2_g * z2_L - gamma * Z0_g
                    if L23_v == 0 or L12_v == 0:
                        continue
                    if found == seed:
                        return p_rat, pr_K, Ps_above, L23_v, L12_v
                    found += 1
        raise RuntimeError(f"No local point at {p_rat}")

    def run_seed(seed):
        pts = [find_pt(p_rat, pr_K, seed=seed) for p_rat, pr_K in all_K_primes]

        def pair_w(b_elem):
            b0_K, db_bar = b_elem[2], conj_L(b_elem[3], pol_str)
            prod = 1
            for _, pr_K, Ps_above, L23_v, L12_v in pts:
                prod *= int(pari.nfhilbert(K, L23_v, b0_K, pr_K))
                for P in Ps_above:
                    prod *= int(pari.nfhilbert(L, L12_v, db_bar, P))
            return prod

        return pair_w(tors), pair_w(alpha), pair_w(beta)

    t0, aa0, ab0 = run_seed(0)
    t1, aa1, ab1 = run_seed(1)
    assert t0 == 1 and aa0 == 1 and t1 == 1 and aa1 == 1 and ab0 == ab1 == expected_ct
    print(f"  {label:38s} | bnfcertify=1 | h(L')={int(L[7][0][0]):2d} | tors=+1 <a,a>=+1 | seed0==seed1=={ab0:+d} PASS!")


if __name__ == "__main__":
    print("=== GRH-FREE, BSD-FREE 8-SELMER CERTIFICATION ON E' = E_{w, 1+i}/<(0,0)> OVER Q(i) ===")
    certify_8selmer_curve(9, -16, "CONTROL #1 (rank 2): w =  9 - 16i", +1)
    certify_8selmer_curve(21, 4, "CONTROL #2 (rank 2): w = 21 +  4i", +1)
    certify_8selmer_curve(1, 24, "CONTROL #3 (rank 2, inert w'): 1+24i", +1)
    certify_8selmer_curve(-3, -20, "TARGET #1 (Sha=(Z/4)^2): w = -3 - 20i", -1, inject_good_primes=True)
    certify_8selmer_curve(25, -24, "TARGET #2 (Sha=(Z/4)^2): w = 25 - 24i", -1)
    certify_8selmer_curve(-31, 16, "TARGET #3 (Sha=(Z/4)^2): w = -31+ 16i", -1)
    print("\n>>> ALL 6/6 GRH-FREE, BSD-FREE 8-SELMER CERTIFICATES PASSED! <<<")
