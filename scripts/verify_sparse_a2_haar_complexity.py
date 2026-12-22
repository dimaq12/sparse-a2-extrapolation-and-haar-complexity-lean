"""Floating-point checks of the inequalities and examples of the paper on finite b-adic trees.

Points are words of length n over {0,..,b-1}, ordered lexicographically, so that a cube of level k
is a block of length b**(n-k).  Nothing here is part of a proof.
"""
import json
import math
from pathlib import Path

import numpy as np

rng = np.random.default_rng(20261222)
OUT = {}


def E(f, k, b, n):
    """Averages over the cubes of level k, as a function on the points."""
    m = b ** (n - k)
    return np.repeat(f.reshape(-1, m).mean(1), m)


def haar(b, n, kind="random"):
    """h[j] has one row per cube of level j, giving the values on its b children, for unit mass per point."""
    out = []
    for j in range(n):
        size = b ** (n - j)
        if kind == "standard":
            v = np.zeros((b ** j, b))
            v[:, 0], v[:, 1] = 1, -1
        else:
            v = rng.standard_normal((b ** j, b))
            v -= v.mean(1, keepdims=True)
        v /= np.sqrt((v ** 2).sum(1, keepdims=True) * size / b)
        out.append(v)
    return out


def coefs(f, h, j, b, n):
    ch = f.reshape(b ** j, b, -1).sum(2)
    return (ch * h[j]).sum(1)


def slices(f, u, v, alpha, s, t, b, n):
    res = []
    for k in range(n - max(s, t)):
        c = coefs(f, u, k + t, b, n).reshape(b ** k, b ** t)
        d = np.einsum("rst,rt->rs", alpha[k], c).reshape(-1)
        res.append(np.repeat((d[:, None] * v[k + s]).reshape(-1), b ** (n - k - s - 1)))
    return res


def coefficients(s, t, b, n, kind):
    out = []
    for k in range(n - max(s, t)):
        a = {"random": lambda sh: rng.uniform(-1, 1, sh), "signs": lambda sh: rng.choice([-1., 1.], sh),
             "ones": np.ones}[kind]((b ** k, b ** s, b ** t))
        out.append(a * b ** (-(s + t) / 2))
    return out


def percentile(g, r):
    """inf{lam : |{g > lam}| <= r |Q|}."""
    a = np.sort(g)[::-1]
    i = int(math.floor(r * len(a) + 1e-12))
    return a[i] if i < len(a) else -np.inf


def loc_max(f, q, i, b, n):
    m = b ** (n - q)
    g = f[i * m:(i + 1) * m]
    return np.max([np.abs(E(g, k, b, n - q)) for k in range(n - q + 1)], axis=0)


def functions(b, n):
    N = b ** n
    yield rng.standard_normal(N)
    yield rng.standard_normal(N) * np.exp(1.5 * rng.standard_normal(N))
    f = np.zeros(N); f[rng.integers(N, size=3)] = rng.standard_normal(3); yield f
    f = np.zeros(N); f[:b] = 1; f[0] = -b + 1; yield f
    x = (np.arange(N) + 1) / N; yield x ** -0.7


def exceptional_set(g, u, sl, q, i, l, thr, bad_l1, s, t, b, n, top):
    """The exceptional set of the proof on the cube (q, i) for the threshold l.

    It is the union of the sets where (1) an average of the square of the good part exceeds 8 l^2,
    (2) the square function of the window majorant exceeds 8 kappa l^2, (3) the bad set has density at
    least thr in some cube, and, if bad_l1 is given, (4) the bad coefficients are too large."""
    d = n - q
    N = b ** d
    bad = [np.abs(E(g, j, b, d)) > l for j in range(d + 1)]
    B = np.any(bad, axis=0)
    dens = np.max([E(B.astype(float), k, b, d) for k in range(d + 1)], axis=0)
    om = dens >= thr * (1 - 1e-12)
    F, G, V = np.zeros(N), np.zeros(N), np.zeros(N)
    good = np.ones(N, bool)   # good up to the current level
    goods = []
    for j in range(d):
        good = good & ~(E(bad[j + 1].astype(float), j, b, d) > 0)
        goods.append(good)
    for k in range(q, top):
        kk = k - q
        w = b ** (d - kk - t)
        lo = i * b ** (k + t - q)
        cube = slice(lo, lo + b ** (kk + t))
        c = (g.reshape(-1, b, w // b).sum(2) * u[0][k + t][cube]).sum(1)
        mask = goods[kk + t].reshape(-1, w)[:, 0]
        cR = (c * mask).reshape(b ** kk, b ** t)
        a = sl["alpha"][k][i * b ** kk:(i + 1) * b ** kk]
        o = np.einsum("rst,rt->rs", a, cR).reshape(-1)
        vv = u[1][k + s][i * b ** (k + s - q):(i + 1) * b ** (k + s - q)]
        F += np.repeat((o[:, None] * vv).reshape(-1), b ** (d - kk - s - 1))
        nc = np.repeat(np.abs(c) / math.sqrt(w), w)
        mk = np.repeat(mask, w)
        G += sl["kappa"] * E((nc * mk) ** 2, kk, b, d)
        V += math.sqrt(b) * E(nc * ~mk, kk, b, d) * ~(dens >= thr * (1 - 1e-12))
    tol = 1 + 1e-9
    om |= np.max([E(F ** 2, k, b, d) for k in range(d + 1)], axis=0) > 8 * l * l * tol
    om |= G > 8 * sl["kappa"] * l * l * tol
    if bad_l1 is not None:
        om |= V > bad_l1 * tol
    return om


def dominate(f, u, sl, rule, q, i, s, t, b, n, top, stat):
    """The recursion of the proof; returns the sparse majorant on the cube (q, i)."""
    m = b ** (n - q)
    seg = slice(i * m, (i + 1) * m)
    g = f[seg]
    lam, l, thr, bad_l1 = rule(q, i)
    out = np.full(m, lam)
    if q >= top:
        return out
    om = exceptional_set(g, u, sl, q, i, l, thr, bad_l1, s, t, b, n, top)
    stat["volume"] = max(stat["volume"], float(om.mean()))
    assert om.mean() <= .5
    done = np.zeros(m, bool)
    part = np.zeros(m)
    for p in range(q + 1, n + 1):
        w = b ** (n - p)
        # truncations ending at level p are bounded where the parent cube is not exceptional
        if p <= top:
            part = part + sl["slices"][p - 1][seg]
            free = ~done
            assert (np.abs(part[free]) <= lam * (1 + 1e-9) + 1e-12).all()
        full = om.reshape(-1, w).all(1) & ~done.reshape(-1, w).all(1)
        for j in np.nonzero(full)[0]:
            out[j * w:(j + 1) * w] += dominate(f, u, sl, rule, p, i * b ** (p - q) + j, s, t, b, n, top, stat)
            done[j * w:(j + 1) * w] = True
    return out


def contractive_coefficients(s, t, b, n, kind):
    """Blocks of norm one: random ones, or a single entry equal to one."""
    out = []
    for k in range(n - max(s, t)):
        a = rng.standard_normal((b ** k, b ** s, b ** t))
        if kind == "single":
            a = np.zeros_like(a)
            a[np.arange(b ** k), rng.integers(b ** s, size=b ** k), rng.integers(b ** t, size=b ** k)] = 1
        out.append(a / np.linalg.norm(a, 2, axis=(1, 2))[:, None, None])
    return out


def test_domination():
    worst, vol = {}, {"percentiles": 0., "averages": 0.}
    for b, n, pairs in [(2, 8, [(s, t) for s in range(5) for t in range(5)]), (4, 4, [(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (1, 2)])]:
        for s, t in pairs:
            r = 1 / (4 * b ** (t + 1))
            c0 = math.sqrt(8) + math.sqrt(8 * b * (s + 1))
            for kind in ("random", "signs", "ones", "contractive", "single"):
                u = (haar(b, n), haar(b, n))
                only_norm = kind in ("contractive", "single")
                al = contractive_coefficients(s, t, b, n, kind) if only_norm else coefficients(s, t, b, n, kind)
                kappa = b ** (s + 1) if only_norm else b
                c1 = math.sqrt(8) + math.sqrt(8 * kappa * (s + 1))
                for f in functions(b, n):
                    sl = slices(f, *u, al, s, t, b, n)
                    top = len(sl)
                    if top == 0:
                        continue
                    assert np.linalg.norm(sum(sl)) <= np.linalg.norm(f) * (1 + 1e-9)
                    ps = np.abs(np.cumsum(sl, 0)).max(0)
                    pack = {"alpha": al, "slices": sl, "kappa": kappa}

                    def rule1(q, i):
                        l = percentile(loc_max(f, q, i, b, n), r)
                        return c1 * l, l, b ** -(t + 1.), None

                    def rule2(q, i):
                        m = b ** (n - q)
                        a = np.abs(f[i * m:(i + 1) * m]).mean()
                        return 8 * b * (t + c0) * a, 8 * b * a, 1 / b, 8 * b * t * a
                    for name, rule in (("percentiles", rule1), ("averages", rule2)):
                        if name == "averages" and only_norm:
                            continue
                        st = {"volume": 0.}
                        maj = dominate(f, u, pack, rule, 0, 0, s, t, b, n, top, st)
                        vol[name] = max(vol[name], st["volume"])
                        assert (ps <= maj * (1 + 1e-9) + 1e-9).all(), (name, b, s, t, kind)
                        ok = maj > 1e-12
                        key = f"{name}{' (contractive)' if only_norm else ''}, b={b},s={s},t={t}"
                        worst[key] = max(worst.get(key, 0.), float((ps[ok] / maj[ok]).max()))
    OUT["pointwise_domination_max_ratio"] = worst
    OUT["largest_relative_volume_of_exceptional_sets"] = vol


def test_percentile_obstruction():
    res = {}
    for b, s, t in [(2, 0, 1), (2, 2, 3), (2, 3, 1), (4, 1, 2)]:
        n = max(s, t) + 1
        h = haar(b, n, "standard")
        f = np.zeros(b ** n); m = b ** (n - t)
        f[:m] = np.repeat(h[t][0], m // b)
        g = sum(slices(f, h, h, coefficients(s, t, b, n, "ones"), s, t, b, n))
        x = b ** (n - 1)  # first digit 1, the others 0
        assert abs(g[x]) > 0
        for r, zero in [(b ** -t, True), (b ** -t * .999, False)]:
            vals = [percentile(loc_max(f, q, x // b ** (n - q), b, n), r) if r < 1 else 0 for q in range(n + 1)]
            # for b > 2 the standard Haar function vanishes on some children, and only the first case is claimed
            if zero:
                assert abs(max(vals)) < 1e-12
            elif b == 2:
                assert max(vals) > 1e-3
        res[f"b={b},s={s},t={t}"] = float(abs(g[x]))
    OUT["percentile_obstruction_value_of_shift"] = res


def test_square_root_example():
    res = {}
    for s in range(1, 10):
        n = 2 * s
        N = 2 ** n
        dig = ((np.arange(N)[:, None] >> (n - 1 - np.arange(n))) & 1)
        rho = 1. - 2 * dig
        d = 1 / (2 * math.sqrt(s))
        W = d * rho[:, :s].sum(1)
        f = W * (1 - rho[:, s])
        h = haar(2, n, "standard")
        al = [np.full((2 ** k, 2 ** s, 1), 2 ** (-s / 2)) for k in range(s)]
        g = sum(slices(f, h, h, al, s, 0, 2, n))
        assert np.allclose(g, d * rho[:, s:].sum(1))
        x = (dig[:, s:] == 0).all(1)
        assert np.allclose(g[x], d * s) and np.allclose(f[dig[:, s] == 0], 0)
        good = np.abs(np.cumsum(d * rho[:, :s], 1)).max(1) <= 1
        assert good.mean() >= .75
        r = 1 / 8
        for q in range(s + 1):
            for i in range(0, 2 ** q, max(1, 2 ** q // 16)):
                if (np.abs(np.cumsum(d * rho[i * 2 ** (n - q), :s]))[:q] <= 1).all():
                    assert percentile(loc_max(f, q, i, 2, n), r) <= 2 / math.sqrt(r) + 1e-9
        res[s] = {"shift": d * s, "good_fraction": float(good.mean())}
    OUT["square_root_example"] = res


def test_coefficient_normalisation():
    """With entries bounded by one instead, the norm grows; with only an L2 bound, a pointwise factor b**(s/2) appears."""
    res = {}
    for s, t in [(1, 1), (2, 2), (3, 3)]:
        n = max(s, t) + 1
        res[f"entries at most 1, s={s},t={t}: norm"] = float(np.linalg.norm(np.ones((2 ** s, 2 ** t)), 2))
    for s in range(1, 6):
        n = s + 1
        h = haar(2, n, "standard")
        f = np.repeat([1., -1.], 2 ** (n - 1))
        a = np.zeros((1, 2 ** s, 1)); a[0, 0, 0] = 1
        g = slices(f, h, h, [a], s, 0, 2, n)[0]
        assert np.isclose(np.abs(g).max(), 2 ** (s / 2)) and np.isclose(np.linalg.norm(g), np.linalg.norm(f))
        res[f"single coefficient 1, s={s}: sup of shift of a sign function"] = float(np.abs(g).max())
    OUT["coefficient_normalisation"] = res


def test_weak_type_of_point_mass():
    """The weak L1 quasinorm of the shift of a point mass, all coefficients being maximal and of one sign.

    In this example it does not grow with t; the necessity of the linear factor t is neither shown nor claimed."""
    res = {}
    for t in range(0, 7):
        n = t + 7
        f = np.zeros(2 ** n); f[0] = 1
        h = haar(2, n, "standard")
        sl = slices(f, h, h, coefficients(0, t, 2, n, "ones"), 0, t, 2, n)
        g = np.sort(np.abs(sum(sl)))[::-1]
        res[t] = float((g * np.arange(1, len(g) + 1)).max())
    OUT["weak_type_quasinorm_of_shift_of_point_mass"] = res


def ap(w, p, b, n):
    return max((E(w, k, b, n) * E(w ** (-1 / (p - 1)), k, b, n) ** (p - 1)).max() for k in range(n + 1))


def norm(f, w, p):
    return float((np.abs(f) ** p * w).sum() ** (1 / p))


def Mx(f, b, n, sigma=None):
    if sigma is None:
        sigma = np.ones_like(f)
    return np.max([E(np.abs(f) * sigma, k, b, n) / E(sigma, k, b, n) for k in range(n + 1)], axis=0)


def buckley(p):
    return p ** (1 / (p - 1)) * p / (p - 1)


def weights(b, n):
    N = b ** n
    for a in (.5, 1, 2):
        yield np.exp(a * rng.standard_normal(N))
    for e in (-.95, -.5, .8, 1.5):
        yield ((np.arange(N) + 1) / N) ** e
    w = np.ones(N)
    for k in range(n):
        w = w * np.repeat(np.exp(rng.standard_normal(b ** (k + 1)) * .7), b ** (n - k - 1))
    yield w


def test_maximal_and_sparse():
    b, n = 2, 8
    q1 = q2 = q3 = 0
    for w in weights(b, n):
        for f in functions(b, n):
            for p in (1.2, 1.5, 2, 3, 6):
                q1 = max(q1, norm(Mx(f, b, n, w), w, p) / norm(f, w, p) / (p / (p - 1)))
                q2 = max(q2, norm(Mx(f, b, n), w, p) / norm(f, w, p) / (buckley(p) * ap(w, p, b, n) ** (1 / (p - 1))))
            # nested chain and random greedy sparse families, with the largest admissible eta of the form |Q minus children|/|Q|
            for _ in range(3):
                sel = [rng.random(b ** k) < rng.uniform(.1, .9) for k in range(n + 1)]
                cover = np.zeros(b ** n)
                eta = 1.
                A = np.zeros(b ** n)
                below = np.zeros(b ** n, bool)
                for k in range(n, -1, -1):
                    m = b ** (n - k)
                    frac = 1 - below.reshape(-1, m).mean(1)
                    pick = sel[k] & (frac >= .25)
                    if pick.any():
                        eta = min(eta, frac[pick].min())
                    pk = np.repeat(pick, m)
                    A += pk * E(np.abs(f), k, b, n)
                    below |= pk
                q3 = max(q3, norm(A, w, 2) / norm(f, w, 2) / (4 / eta * ap(w, 2, b, n)))
    assert max(q1, q2, q3) <= 1
    OUT["maximal_and_sparse_ratio_to_bound"] = {"weighted maximal, p/(p-1)": q1, "maximal, Buckley": q2, "sparse, 4/eta": q3}


def test_extrapolation_weights():
    """The two auxiliary weights and the constants of the extrapolation theorem."""
    b, n = 2, 7
    worst = {"below 2": 0, "above 2": 0}

    def rubio(h, B):
        tot, term = h.copy(), h.copy()
        for _ in range(200):
            term = Mx(term, b, n) / (2 * B)
            tot += term
        return tot
    for w in weights(b, n):
        for f in functions(b, n):
            f = np.abs(f) + 1e-12
            for p in (1.3, 1.6):
                K = ap(w, p, b, n)
                B = buckley(p) * K ** (1 / (p - 1))
                F = rubio(f, B)
                assert norm(F, w, p) <= 2 * norm(f, w, p) * (1 + 1e-9) and (Mx(F, b, n) <= 2 * B * F * (1 + 1e-9)).all()
                q = ap(w * F ** (p - 2), 2, b, n) / ((2 * buckley(p)) ** (2 - p) * K ** (1 / (p - 1)))
                worst["below 2"] = max(worst["below 2"], q)
            for p in (2.5, 4.):
                K = ap(w, p, b, n)
                pp = p / (p - 1)
                sig = w ** (1 - pp)
                B = buckley(pp) * K
                assert np.isclose(ap(sig, pp, b, n) ** (1 / (pp - 1)), K)
                u = rubio(f ** (p - 1) * w, B)
                th = (p - 2) / (p - 1)
                assert norm(u, sig, pp) <= 2 * norm(f ** (p - 1) * w, sig, pp) * (1 + 1e-9)
                q = ap(u ** th * w ** (1 - th), 2, b, n) / ((2 * buckley(pp)) ** th * K)
                worst["above 2"] = max(worst["above 2"], q)
    assert max(worst.values()) <= 1
    OUT["extrapolation_weight_constant_ratio_to_bound"] = worst


def test_sharpness():
    res = {}
    for n in (2, 5, 9, 13):
        N = 2 ** n
        kz = np.array([n] + [n - 1 - int(math.log2(i)) for i in range(1, N)])
        v = 2. ** kz

        def A(f):
            out = np.zeros(N)
            for k in range(n + 1):
                m = 2 ** (n - k)
                out[:m] += np.abs(f[:m]).mean()
            return out
        for p in (1.1, 1.5, 2, 3, 7):
            w, f = (v, np.ones(N)) if p >= 2 else (v ** (1 - p), v)
            K = ap(w, p, 2, n) ** max(1, 1 / (p - 1))
            q = norm(A(f), w, p) / norm(f, w, p)
            assert K <= (n / 2 + 1) * (1 + 1e-9) and q >= (n + 2) / 4 * (1 - 1e-9)
            res[f"n={n},p={p}"] = {"characteristic to the power": K, "norm ratio": q}
    OUT["sharpness_example"] = res


for name, test in list(globals().items()):
    if name.startswith("test_"):
        test()
        print("ok", name, flush=True)
Path(__file__).with_name("sparse_a2_haar_complexity_verification.json").write_text(
    json.dumps({"status": "all checks passed", **OUT}, indent=1) + "\n")
