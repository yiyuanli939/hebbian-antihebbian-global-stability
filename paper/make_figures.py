#!/usr/bin/env python3
"""Figures of Li_Hebbian_Convergence_v3.tex.

    /usr/bin/python3 make_figures.py            # all figures (the stability map takes a few minutes)
    /usr/bin/python3 make_figures.py fig3 fig4  # only these

Needs numpy, scipy, matplotlib and a LaTeX installation (labels are typeset by LaTeX).
Every curve is computed here by integrating the ODE (1.1) of the paper,

    W' = 2 (M^{-1} W A - W),      tau M' = M^{-1} W A W^T M^{-1} - M.

Only two panels are drawings rather than data: the network in Fig. 1(a) and the slice schematic
in Fig. 5(a). Figure 2 of the paper is a TikZ diagram in the LaTeX source.
"""
import os
import sys
import tempfile
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("MPLCONFIGDIR", os.path.join(tempfile.gettempdir(), "mplconfig-hebbian"))
os.environ["PATH"] = "/Library/TeX/texbin:/usr/local/bin:" + os.environ.get("PATH", "")

import numpy as np
from scipy.integrate import solve_ivp
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, Polygon, Rectangle

OUT = os.path.join(HERE, "figures")
os.makedirs(OUT, exist_ok=True)

TEXTWIDTH = 5.9  # inches, the text width of the paper: figures are included at natural size

plt.rcParams.update({
    "text.usetex": True,
    "text.latex.preamble": r"\usepackage[T1]{fontenc}\usepackage{lmodern}\usepackage{amsmath,amssymb}\usepackage{xcolor}",
    "font.family": "serif",
    "font.size": 8,
    "axes.titlesize": 8.5,
    "axes.labelsize": 8,
    "xtick.labelsize": 7,
    "ytick.labelsize": 7,
    "legend.fontsize": 7,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.5,
    "ytick.major.width": 0.5,
    "xtick.minor.width": 0.4,
    "ytick.minor.width": 0.4,
    "lines.linewidth": 1.2,
    "legend.frameon": False,
    "savefig.dpi": 300,
})

# Okabe-Ito colours (distinguishable with colour-vision deficiency and in grey scale)
BLUE, SKY, GREEN, ORANGE, RED, PURPLE, GREY = "#0072B2", "#56B4E9", "#009E73", "#E69F00", "#D55E00", "#CC79A7", "#7a7a7a"


# ------------------------------------------------------------------ the flow

def rhs(t, y, k, n, A, tau):
    W = y[:k * n].reshape(k, n)
    M = y[k * n:].reshape(k, k)
    F = np.linalg.solve(M, W)
    return np.concatenate([(2.0 * (F @ A - W)).ravel(), ((F @ A @ F.T - M) / tau).ravel()])


def flow(W0, M0, A, tau, T, t_eval=None, dense=False, rtol=1e-10, atol=1e-12):
    k, n = W0.shape
    return solve_ivp(rhs, [0.0, T], np.concatenate([W0.ravel(), M0.ravel()]), args=(k, n, A, tau),
                     method="LSODA", rtol=rtol, atol=atol, t_eval=t_eval, dense_output=dense)


def unpack(y, k, n):
    return y[:k * n].reshape(k, n), y[k * n:].reshape(k, k)


def random_start(rng, k, n):
    X = rng.normal(size=(k, k))
    return rng.normal(size=(k, n)), X @ X.T + 0.5 * np.eye(k)


def subspace_distance(W, M, P):
    """Frobenius distance between the projection onto row F and the projection P."""
    Q, _ = np.linalg.qr(np.linalg.solve(M, W).T)
    return np.linalg.norm(Q @ Q.T - P)


def quartic_energy(W, M, A, a):
    T, D = W @ W.T, W @ W.T - M @ M
    return (0.5 * np.trace(M @ W @ A @ W.T) - 0.5 * np.trace(M @ M @ T)
            + 0.125 * np.trace(np.linalg.matrix_power(M, 4)) - a * np.sum(D * D))


def rotating_wave(tau, lam):
    """The explicit periodic orbit of Proposition 6.1 for k = 2: returns m1, m2, u0, omega."""
    s = 2.0 * tau / (tau - 0.5)
    r = 0.5 * (s + np.sqrt(s * s - 4.0))
    m1 = lam * (1 + r * r) / (1 + r ** 3)
    m2 = r * m1
    u0 = np.array([m1 ** 1.5, -m2 ** 1.5]) / np.sqrt(lam)
    return m1, m2, u0, np.sqrt(tau - 0.5) / tau


def stability_threshold(l1, l2):
    """Proposition 6.2: principal equilibria lose linear stability at this tau."""
    return 0.5 + l1 * l2 / (l1 - l2) ** 2


def save(fig, name):
    fig.savefig(os.path.join(OUT, name + ".pdf"))
    fig.savefig(os.path.join(OUT, name + ".png"), dpi=200)
    plt.close(fig)
    print("wrote", name)


def panel_title(ax, text):
    ax.set_title(text, loc="left", pad=4)


# ------------------------------------------------------------------ Figure 1

def fig1():
    fig = plt.figure(figsize=(TEXTWIDTH, 2.15))
    gs = fig.add_gridspec(1, 3, width_ratios=[0.9, 1.15, 0.95], left=0.0, right=0.995, bottom=0.2, top=0.88,
                          wspace=0.38)

    # (a) the network (a drawing)
    ax = fig.add_subplot(gs[0])
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 10.6)
    ax.set_aspect("equal")
    ax.axis("off")
    panel_title(ax, r"(a) the network")
    xin, xout = 2.3, 6.3
    yin = [8.6, 6.9, 5.2, 3.5]
    yout = [7.4, 4.7]
    for yi in yin:
        for yo in yout:
            ax.plot([xin, xout], [yi, yo], color=BLUE, lw=0.8, zorder=1)
    for yi in yin:
        ax.add_patch(Circle((xin, yi), 0.36, fc="white", ec="black", lw=0.7, zorder=3))
        ax.annotate("", xy=(xin - 0.4, yi), xytext=(xin - 1.4, yi),
                    arrowprops=dict(arrowstyle="-|>", lw=0.6, color="black", mutation_scale=6))
    for yo in yout:
        ax.add_patch(Circle((xout, yo), 0.56, fc="white", ec="black", lw=0.7, zorder=3))
        ax.annotate("", xy=(xout + 1.7, yo), xytext=(xout + 0.6, yo),
                    arrowprops=dict(arrowstyle="-|>", lw=0.6, color="black", mutation_scale=6))
    top, bot = (xout + 0.42, yout[0] - 0.4), (xout + 0.42, yout[1] + 0.4)
    ax.add_patch(FancyArrowPatch(top, bot, connectionstyle="arc3,rad=-0.9", arrowstyle="-", lw=1.1, color=RED,
                                 zorder=2))
    for q in (top, bot):
        ax.add_patch(Circle(q, 0.14, fc=RED, ec=RED, zorder=4))
    ax.text(xin, 2.35, r"$x\in\mathbb{R}^n$", ha="center", va="center", fontsize=7.5)
    ax.text(xout, 2.35, r"$y=Fx\in\mathbb{R}^k$", ha="center", va="center", fontsize=7.5)
    ax.text(4.3, 9.55, r"$W$", color=BLUE, ha="center", va="center", fontsize=8.5)
    ax.text(xout + 2.25, 6.05, r"$-M$", color=RED, ha="center", va="center", fontsize=8.5)
    ax.text(4.2, 0.95, r"$W$: Hebbian", color=BLUE, ha="center", va="center", fontsize=7)
    ax.text(4.2, 0.0, r"$-M$: anti-Hebbian", color=RED, ha="center", va="center", fontsize=7)

    # (b) convergence for tau <= 1/2, with repeated eigenvalues inside and outside the principal subspace
    ax = fig.add_subplot(gs[1])
    panel_title(ax, r"(b) $0<\tau\le\frac12$: every run converges")
    lam = np.array([4.0, 4.0, 2.5, 1.0, 1.0, 0.5])
    A, k, n = np.diag(lam), 3, 6
    P = np.diag([1.0, 1, 1, 0, 0, 0])
    ts = np.linspace(0, 14, 281)
    for tau, col in ((0.05, SKY), (0.25, BLUE), (0.5, PURPLE)):
        dist, orth = [], []
        for seed in range(20):
            W0, M0 = random_start(np.random.default_rng(seed), k, n)
            sol = flow(W0, M0, A, tau, ts[-1], t_eval=ts)
            WM = [unpack(y, k, n) for y in sol.y.T]
            dist.append([subspace_distance(W, M, P) for W, M in WM])
            orth.append([np.linalg.norm(np.linalg.solve(M, W) @ np.linalg.solve(M, W).T - np.eye(k)) for W, M in WM])
        dist, orth = np.array(dist), np.array(orth)
        ax.fill_between(ts, np.percentile(dist, 10, axis=0), np.percentile(dist, 90, axis=0), color=col, alpha=0.18, lw=0)
        ax.plot(ts, np.median(dist, axis=0), color=col, label=rf"$\tau={tau:g}$")
        ax.plot(ts, np.median(orth, axis=0), color=col, ls=(0, (3, 2)), lw=0.9)
    ax.set_yscale("log")
    ax.set_ylim(3e-8, 30)
    ax.set_xlim(0, 14)
    ax.set_xlabel(r"time $t$")
    ax.set_yticks([1e-6, 1e-4, 1e-2, 1])
    ax.set_xticks([0, 5, 10])
    ax.set_ylabel(r"error", labelpad=1)
    leg = ax.legend(loc="upper right", bbox_to_anchor=(1.0, 0.7), handlelength=1.2, borderaxespad=0.25,
                    labelspacing=0.2, fontsize=6.5)
    ax.add_artist(leg)
    from matplotlib.lines import Line2D
    ax.legend([Line2D([], [], color="black", lw=1.1), Line2D([], [], color="black", lw=0.9, ls=(0, (3, 2)))],
              [r"$\operatorname{dist}(\operatorname{row}F,E_k)$", r"$\|FF^{\mathsf T}-I_k\|_F$"], loc="upper right",
              handlelength=1.6, borderaxespad=0.25, labelspacing=0.25, fontsize=6.5)

    # (c) the same network past the threshold: a rotating wave
    ax = fig.add_subplot(gs[2])
    panel_title(ax, r"(c) $\tau>\frac12$: it can fail")
    A = np.diag([10.0, 1.0, 0.5])
    W0, M0 = random_start(np.random.default_rng(104), 2, 3)
    ts = np.linspace(0, 60, 6001)
    for tau, col, lab in ((0.5, GREEN, r"$\tau=\frac12$"), (1.0, RED, r"$\tau=1$")):
        sol = flow(W0, M0, A, tau, ts[-1], t_eval=ts)
        ax.plot(sol.y[0], sol.y[3], color=col, lw=0.9, label=lab, zorder=3 if tau < 1 else 2)
        if tau < 1:
            ax.plot(sol.y[0, -1], sol.y[3, -1], "o", color=col, ms=4, zorder=5)
    m1, m2, u0, om = rotating_wave(1.0, 10.0)
    th = np.linspace(0, 2 * np.pi, 400)
    ax.plot(np.hypot(*u0) * np.cos(th), np.hypot(*u0) * np.sin(th), color="black", ls=(0, (1, 2)), lw=0.9, zorder=4)
    ax.plot(W0[0, 0], W0[1, 0], "s", color="black", ms=3, zorder=6)
    ax.set_aspect("equal")
    ax.set_xlim(-13.5, 13.5)
    ax.set_ylim(-13.5, 13.5)
    ax.set_xticks([-10, 0, 10])
    ax.set_yticks([-10, 0, 10])
    ax.set_xlabel(r"$W_{11}(t)$")
    ax.set_ylabel(r"$W_{21}(t)$", labelpad=-2)
    ax.text(0.0, 5.6, r"$\tau=1$:", color=RED, ha="center", va="center", fontsize=7)
    ax.text(0.0, 3.5, r"keeps rotating", color=RED, ha="center", va="center", fontsize=7)
    ax.text(3.6, -3.6, r"$\tau=\frac12$:", color=GREEN, ha="center", va="center", fontsize=7)
    ax.text(3.6, -5.9, r"settles", color=GREEN, ha="center", va="center", fontsize=7)
    ax.text(1.6, 0.9, r"start", ha="left", va="center", fontsize=6.5)
    save(fig, "fig1_overview")


# ------------------------------------------------------------------ Figure 3

def fig3():
    lam, LIM = 2.0, 3.5
    fig, axes = plt.subplots(1, 2, figsize=(TEXTWIDTH, 2.95), sharey=True)
    fig.subplots_adjust(left=0.075, right=0.995, bottom=0.14, top=0.9, wspace=0.07)
    g = np.linspace(0.03, LIM, 220)
    WW, MM = np.meshgrid(g, g)
    starts = [(0.3, 3.0), (3.1, 0.5), (0.35, 0.6), (3.2, 3.4), (1.3, 3.4)]
    for ax, tau, title in ((axes[0], 0.5, r"(a) $\tau=\frac12$: the line $\mathcal{O}_{1/2}$ is invariant"),
                           (axes[1], 0.2, r"(b) $\tau=0.2$: orbits cross $\mathcal{O}_{1/2}$")):
        panel_title(ax, title)
        dW = 2.0 * (lam * WW / MM - WW)
        dM = (lam * (WW / MM) ** 2 - MM) / tau
        s = np.sqrt(2 * tau)
        m = np.linspace(0, LIM, 50)
        ax.fill_betweenx(m, np.minimum(s * m, LIM), LIM, color=SKY, alpha=0.22, lw=0, zorder=0)
        ax.streamplot(g, g, dW, dM, color="#b5b5b5", linewidth=0.45, density=0.95, arrowsize=0.5, zorder=1)
        ax.plot(m, m, color=GREEN, lw=1.5 if tau == 0.5 else 1.2, ls="-" if tau == 0.5 else (0, (4, 2)), zorder=3)
        if tau != 0.5:
            ax.plot(s * m, m, color=BLUE, lw=1.0, zorder=3)
        for w0, m0 in starts:
            sol = solve_ivp(lambda t, z: [2 * (lam * z[0] / z[1] - z[0]), (lam * (z[0] / z[1]) ** 2 - z[1]) / tau],
                            [0, 12], [w0, m0], rtol=1e-10, atol=1e-12, max_step=0.01)
            ax.plot(sol.y[0], sol.y[1], color="black", lw=1.1, zorder=4)
            ax.plot(w0, m0, "o", color="black", ms=2.6, zorder=5)
            j = np.searchsorted(np.cumsum(np.hypot(np.diff(sol.y[0]), np.diff(sol.y[1]))), 0.55)
            ax.annotate("", xy=(sol.y[0, j + 3], sol.y[1, j + 3]), xytext=(sol.y[0, j], sol.y[1, j]),
                        arrowprops=dict(arrowstyle="-|>", color="black", lw=0.8, mutation_scale=7), zorder=5)
        ax.plot([0, 0], [0, LIM], color=RED, lw=3.2, zorder=6, solid_capstyle="butt", clip_on=False)
        ax.plot(lam, lam, "o", color="white", mec="black", mew=0.9, ms=5.5, zorder=7)
        ax.set_xlim(0, LIM)
        ax.set_ylim(0, LIM)
        ax.set_aspect("equal")
        ax.set_xlabel(r"feedforward weight $W$")
        ax.set_xticks([0, 1, 2, 3])
        ax.set_yticks([0, 1, 2, 3])
        box = dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.85)
        ax.text(2.06, 1.72, r"$(\lambda_1,\lambda_1)$", fontsize=7, zorder=8, bbox=box)
        ax.text(0.1, 1.75, r"$W=0$: collapse", color=RED, rotation=90, va="center", ha="left", fontsize=7, zorder=8,
                bbox=box)
    axes[0].set_ylabel(r"feedback weight $M$")
    box = dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.85)
    axes[0].text(2.72, 2.42, r"$W=M$", color=GREEN, rotation=45, ha="center", va="center", fontsize=7.5, zorder=8,
                 bbox=box)
    axes[0].text(2.35, 0.55, r"cone $\mathcal{C}_{1/2}$", color=BLUE, ha="center", fontsize=7.5, zorder=8, bbox=box)
    axes[1].text(2.72, 2.42, r"$W=M$", color=GREEN, rotation=45, ha="center", va="center", fontsize=7.5, zorder=8,
                 bbox=box)
    axes[1].text(1.42, 2.72, r"$W=\sqrt{2\tau}\,M$", color=BLUE, rotation=57.7, ha="center", va="center",
                 fontsize=7.5, zorder=8, bbox=box)
    axes[1].text(2.35, 0.55, r"cone $\mathcal{C}_{\tau}$", color=BLUE, ha="center", fontsize=7.5, zorder=8, bbox=box)
    save(fig, "fig3_phase")


# ------------------------------------------------------------------ Figures 4 and 5 share one family of orbits

A_FAM = np.diag([5.0, 2.0, 1.0])
TAU_FAM = 0.25
EPS_FAM = (1e-2, 1e-4, 1e-6, 1e-8)
EPS_COLORS = (SKY, BLUE, PURPLE, "black")


def family_start(eps):
    """W_0 whose second row has size eps; for eps = 0 the orbit collapses (M_22 = 0.12 e^{-t/tau})."""
    return np.array([[4.5, 0.10, 0.08], [0.0, eps, 0.7 * eps]]), np.diag([4.2, 0.12])


def var_rhs(t, s, k, n, A, tau):
    """Flow together with X = D_{W_0} W, Y = D_{W_0} M and the integral of tr M^{-1}."""
    d = k * n
    W = s[:d].reshape(k, n)
    M = s[d:d + k * k].reshape(k, k)
    X = s[d + k * k:d + k * k + d * d].reshape(d, d)
    Y = s[d + k * k + d * d:d + k * k + d * d + k * k * d].reshape(k * k, d)
    Mi = np.linalg.inv(M)
    F = Mi @ W
    Xv = X.T.reshape(d, k, n)
    Yv = Y.T.reshape(d, k, k)
    Dv = np.einsum("ab,vbc->vac", Mi, Xv - np.einsum("vab,bc->vac", Yv, F))
    dX = 2.0 * (np.einsum("vab,bc->vac", Dv, A) - Xv)
    DAF = np.einsum("vab,bc->vac", Dv, A @ F.T)
    dY = (DAF + DAF.transpose(0, 2, 1) - Yv) / tau
    return np.concatenate([(2.0 * (F @ A - W)).ravel(), ((F @ A @ F.T - M) / tau).ravel(),
                           dX.reshape(d, d).T.ravel(), dY.reshape(d, k * k).T.ravel(), [np.trace(Mi)]])


def family_run(eps, T, num):
    k, n, d = 2, 3, 6
    W0, M0 = family_start(eps)
    s0 = np.concatenate([W0.ravel(), M0.ravel(), np.eye(d).ravel(), np.zeros(k * k * d), [0.0]])
    ts = np.linspace(0, T, num)
    sol = solve_ivp(var_rhs, [0, T], s0, args=(k, n, A_FAM, TAU_FAM), method="LSODA", rtol=1e-11, atol=1e-14,
                    t_eval=ts)
    assert sol.success
    lmin = np.array([np.linalg.eigvalsh(0.5 * (m.reshape(k, k) + m.reshape(k, k).T))[0] for m in sol.y[d:d + k * k].T])
    logdet = np.array([np.linalg.slogdet(x.reshape(d, d))[1] for x in sol.y[d + k * k:d + k * k + d * d].T])
    bound = -2.0 * d * ts + 2.0 * A_FAM[-1, -1] * (n - k) * sol.y[-1]
    assert np.all(logdet - bound > -1e-6), "the Jacobian bound (3.1) failed numerically"
    return ts, lmin, logdet, bound


def fig4():
    fig, axes = plt.subplots(1, 2, figsize=(TEXTWIDTH, 2.45))
    fig.subplots_adjust(left=0.085, right=0.9, bottom=0.165, top=0.89, wspace=0.34)

    # (a) the dichotomy of Lemma 2.2
    ax = axes[0]
    panel_title(ax, r"(a) collapse or a positive floor")
    T = 3.2
    for eps, col in zip(EPS_FAM, EPS_COLORS):
        ts, lmin, _, _ = family_run(eps, T, 801)
        ax.plot(ts, lmin, color=col, label=rf"$\varepsilon=10^{{{int(np.log10(eps))}}}$")
    ts = np.linspace(0, T, 400)
    W0, M0 = family_start(0.0)
    K = max(0.0, -np.linalg.eigvalsh(W0 @ W0.T - 2 * TAU_FAM * M0 @ M0)[0])
    ax.plot(ts, M0[1, 1] * np.exp(-ts / TAU_FAM), color=RED, lw=1.5, label=r"$\varepsilon=0$")
    ax.plot(ts, np.sqrt(K / TAU_FAM) * np.exp(-2 * ts), color=RED, lw=0.9, ls=(0, (1, 1.5)))
    ax.axhline(TAU_FAM * A_FAM[-1, -1], color=GREY, lw=0.7, ls=(0, (4, 2)))
    ax.axhline(A_FAM[1, 1], color=GREY, lw=0.7, ls=(0, (1, 2)))
    ax.set_yscale("log")
    ax.set_ylim(2e-5, 8)
    ax.set_xlim(0, T)
    ax.set_xlabel(r"time $t$")
    ax.set_ylabel(r"$\lambda_{\min}(M(t))$")
    ax.text(T * 0.985, A_FAM[1, 1] * 1.22, r"limit $\lambda_k$", ha="right", va="bottom", fontsize=6.5, color=GREY)
    ax.text(T * 0.985, TAU_FAM * 0.8, r"floor $\tau\lambda_n$", ha="right", va="top", fontsize=6.5, color=GREY)
    ax.text(1.5, 1.35e-2, r"envelope $c\,e^{-2t}$", color=RED, fontsize=6.5, rotation=-22, ha="center", va="center")
    ax.legend(loc="lower left", handlelength=1.3, labelspacing=0.2, borderaxespad=0.3, fontsize=6.5)

    # (b) the quartic energy along orbits that pass a nonprincipal equilibrium
    ax = axes[1]
    panel_title(ax, r"(b) the energy $H_a$ only goes up")
    a = 1.0 / (4.0 * (1.0 - 2.0 * TAU_FAM))
    ts = np.linspace(0, 16, 1601)
    for delta, col in ((1e-2, SKY), (1e-4, BLUE), (1e-6, PURPLE)):
        W0 = np.array([[4.8, 0.002, 0.02], [0.01, delta, 0.18]])
        M0 = np.diag([4.8, 0.08])
        sol = flow(W0, M0, A_FAM, TAU_FAM, ts[-1], t_eval=ts)
        H = np.array([quartic_energy(*unpack(y, 2, 3), A_FAM, a) for y in sol.y.T])
        assert np.all(np.diff(H) > -1e-7), "H_a decreased"
        ax.plot(ts, H, color=col, label=rf"$\delta=10^{{{int(np.log10(delta))}}}$")
    top, mid = (5.0 ** 4 + 2.0 ** 4) / 8, (5.0 ** 4 + 1.0 ** 4) / 8
    ax.axhline(top, color=GREEN, lw=0.7, ls=(0, (4, 2)))
    ax.axhline(mid, color=RED, lw=0.7, ls=(0, (4, 2)))
    ax.set_xlim(0, 16)
    ax.set_ylim(77.1, 80.65)
    ax.set_xlabel(r"time $t$")
    ax.set_ylabel(r"$H_a(W(t),M(t))$")
    ax.text(16.25, top, r"principal:" "\n" r"$\frac18(\lambda_1^4+\lambda_2^4)$", color=GREEN, fontsize=6.5, va="center",
            ha="left", linespacing=1.5)
    ax.text(16.25, mid, r"saddle:" "\n" r"$\frac18(\lambda_1^4+\lambda_3^4)$", color=RED, fontsize=6.5, va="center",
            ha="left", linespacing=1.5)
    ax.legend(loc="lower right", handlelength=1.3, labelspacing=0.2, borderaxespad=0.3, fontsize=6.5,
              bbox_to_anchor=(1.0, 0.36))
    save(fig, "fig4_floor_energy")


def fig5():
    fig = plt.figure(figsize=(TEXTWIDTH, 2.5))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.1, 1.0], left=0.0, right=0.985, bottom=0.165, top=0.89, wspace=0.22)

    # (a) schematic of the volume budget
    ax = fig.add_subplot(gs[0])
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 7.6)
    ax.axis("off")
    panel_title(ax, r"(a) the volume budget on a slice $M_0=\mathrm{const}$")
    th = np.linspace(0, 2 * np.pi, 200)
    ax.add_patch(Polygon(np.column_stack([1.45 + 1.05 * np.cos(th) + 0.09 * np.cos(3 * th),
                                          4.55 + 1.4 * np.sin(th) + 0.1 * np.sin(2 * th)]),
                         fc="#e6e6e6", ec="black", lw=0.7))
    ax.add_patch(Polygon(np.column_stack([1.6 + 0.28 * np.cos(th), 4.2 + 0.24 * np.sin(th)]), fc=RED, ec=RED, lw=0.6))
    ax.text(1.45, 6.5, r"starts $W_0\in K$", ha="center", fontsize=7)
    ax.text(1.2, 5.2, r"$K$", ha="center", fontsize=8)
    ax.text(1.6, 3.55, r"$U$", ha="center", color=RED, fontsize=8)
    ax.text(1.45, 2.25, r"$U$: starts whose" "\n" r"orbits collapse", ha="center", va="center", color=RED, fontsize=6.5,
            linespacing=1.4)
    ax.add_patch(FancyArrowPatch((2.8, 4.7), (4.95, 4.7), arrowstyle="-|>", mutation_scale=9, lw=0.9, color="black"))
    ax.text(3.85, 5.02, r"$W_0\mapsto W(t)$", ha="center", fontsize=7)
    ax.text(3.85, 4.15, r"injective", ha="center", fontsize=6.5)
    ax.add_patch(Rectangle((5.2, 2.9), 3.2, 3.5, fc="none", ec=BLUE, lw=1.0, ls=(0, (4, 2)), zorder=5))
    ax.text(6.8, 6.65, r"box of volume $\le C_K$", ha="center", color=BLUE, fontsize=7)
    ax.add_patch(Polygon(np.column_stack([6.75 + 1.25 * np.cos(th) + 0.1 * np.cos(3 * th),
                                          4.65 + 1.5 * np.sin(th) + 0.1 * np.sin(2 * th)]),
                         fc="#e6e6e6", ec="black", lw=0.7, zorder=2))
    blob = np.column_stack([8.05 + 1.55 * np.cos(th) + 0.12 * np.cos(2 * th), 4.3 + 0.95 * np.sin(th) + 0.1 * np.sin(3 * th)])
    ax.add_patch(Polygon(blob, fc=RED, ec=RED, lw=0.6, alpha=0.4, hatch="////", zorder=3))
    ax.text(6.25, 5.2, r"image" "\n" r"of $K$", ha="center", va="center", fontsize=6.5, linespacing=1.3, zorder=6)
    ax.text(9.08, 4.3, r"image" "\n" r"of $U$?", ha="center", va="center", color=RED, fontsize=6.5, linespacing=1.3,
            zorder=6)
    ax.text(5.0, 1.15, r"$\operatorname{vol}(\text{image of }U)=\int_U|\det X(t)|\,dW_0\ \longrightarrow\ \infty$",
            ha="center", va="center", fontsize=7)
    ax.text(5.0, 0.35, r"it cannot fit in the box unless $\operatorname{vol}(U)=0$", ha="center", va="center", fontsize=7)

    # (b) the slice Jacobian along orbits that start closer and closer to the collapsing set
    ax = fig.add_subplot(gs[1])
    panel_title(ax, r"(b) the slice Jacobian near collapse")
    peaks = []
    for eps, col in zip(EPS_FAM, EPS_COLORS):
        ts, _, logdet, bound = family_run(eps, 1.3, 521)
        ax.plot(ts, logdet, color=col, label=rf"$\varepsilon=10^{{{int(np.log10(eps))}}}$")
        ax.plot(ts, bound, color=col, ls=(0, (3, 2)), lw=0.8)
        peaks.append(logdet.max())
    print("fig5: peaks of log|det X| for eps =", EPS_FAM, "->", np.round(peaks, 2))
    ax.axhline(0, color=GREY, lw=0.5)
    ax.set_xlim(0, 1.3)
    ax.set_ylim(-24, 25)
    ax.set_xlabel(r"time $t$")
    ax.set_ylabel(r"$\log|\det X(t)|$", labelpad=1)
    from matplotlib.lines import Line2D
    h, l = ax.get_legend_handles_labels()
    h.append(Line2D([], [], color="black", lw=0.8, ls=(0, (3, 2))))
    l.append(r"lower bound (3.1)")
    ax.legend(h, l, loc="lower left", ncol=2, handlelength=1.3, labelspacing=0.2, columnspacing=0.9,
              borderaxespad=0.3, fontsize=6.5)
    save(fig, "fig5_slice")


# ------------------------------------------------------------------ Figure 6

def _map_cell(args):
    """Outcomes of random starts for A = diag(ratio, 1, 1/2), k = 2: (rests on a principal equilibrium,
    ends on the rank-one rotating wave of Proposition 6.3, undecided at time T)."""
    ratio, tau, seeds, T = args
    A = np.diag([ratio, 1.0, 0.5])
    P = np.diag([1.0, 1.0, 0.0])
    count = np.zeros(3)
    for seed in seeds:
        W, M = random_start(np.random.default_rng(seed), 2, 3)
        t, outcome = 0.0, 2
        while t < T:
            sol = flow(W, M, A, tau, 200.0, rtol=1e-8, atol=1e-10)
            t += 200.0
            W, M = unpack(sol.y[:, -1], 2, 3)
            M = 0.5 * (M + M.T)
            sv = np.linalg.svd(W, compute_uv=False)
            if np.linalg.norm(rhs(0.0, sol.y[:, -1], 2, 3, A, tau)) < 1e-7 * ratio and subspace_distance(W, M, P) < 1e-5:
                outcome = 0
                break
            if sv[1] < 1e-9 * sv[0]:
                outcome = 1
                break
        count[outcome] += 1
    return count / len(seeds)


def fig6(recompute=None):
    data = os.path.join(OUT, "fig6_map_data.npz")
    if recompute is None:
        recompute = not os.path.exists(data)
    if recompute:
        ratios = np.geomspace(1.25, 40.0, 24)
        taus = np.round(np.arange(0.1, 1.601, 0.05), 3)
        jobs = [(r, t, range(8), 4000.0) for t in taus for r in ratios]
        with Pool(min(10, os.cpu_count() or 2)) as pool:
            out = np.array(pool.map(_map_cell, jobs, chunksize=4)).reshape(len(taus), len(ratios), 3)
        np.savez(data, ratios=ratios, taus=taus, principal=out[:, :, 0], wave=out[:, :, 1], undecided=out[:, :, 2])
    d = np.load(data)
    ratios, taus, wave, principal, undecided = d["ratios"], d["taus"], d["wave"], d["principal"], d["undecided"]
    nseed = 8
    low = taus <= 0.5 + 1e-9
    print(f"fig6: {wave.size * nseed} runs; tau <= 1/2: {int(round(principal[low].sum() * nseed))} of {principal[low].size * nseed}"
          f" rest on a principal equilibrium; undecided runs in total: {int(round(undecided.sum() * nseed))}")
    thr = stability_threshold(ratios, 1.0)[None, :]
    above = taus[:, None] > thr
    print(f"fig6: above the threshold curve {int(round(wave[above].sum() * nseed))} of {int(above.sum()) * nseed} runs end on the"
          f" wave; below it (and tau > 1/2) {int(round(wave[~above & ~low[:, None]].sum() * nseed))} of"
          f" {int((~above & ~low[:, None]).sum()) * nseed}")

    fig, axes = plt.subplots(1, 2, figsize=(TEXTWIDTH, 2.55), gridspec_kw={"width_ratios": [1.3, 1.0]})
    fig.subplots_adjust(left=0.07, right=0.985, bottom=0.165, top=0.89, wspace=0.42)

    ax = axes[0]
    panel_title(ax, r"(a) where random runs end up")
    cmap = matplotlib.colors.LinearSegmentedColormap.from_list("wr", ["#ffffff", "#f4b183", RED])
    re = np.concatenate([[ratios[0] ** 1.5 / ratios[1] ** 0.5], np.sqrt(ratios[:-1] * ratios[1:]),
                         [ratios[-1] ** 1.5 / ratios[-2] ** 0.5]])
    te = np.concatenate([[taus[0] - 0.025], 0.5 * (taus[:-1] + taus[1:]), [taus[-1] + 0.025]])
    pc = ax.pcolormesh(re, te, wave, cmap=cmap, vmin=0, vmax=1, rasterized=True)
    rr = np.geomspace(1.2, 42, 400)
    ax.plot(rr, stability_threshold(rr, 1.0), color="black", lw=1.2)
    ax.axhline(0.5, color=GREEN, lw=1.2, ls=(0, (4, 2)))
    ax.set_xscale("log")
    ax.set_xlim(re[0], re[-1])
    ax.set_ylim(te[0], te[-1])
    ax.set_xticks([2, 5, 10, 20, 40])
    ax.set_xticklabels(["2", "5", "10", "20", "40"])
    ax.minorticks_off()
    ax.set_xlabel(r"eigenvalue ratio $\lambda_1/\lambda_2$")
    ax.set_ylabel(r"$\tau$", labelpad=2)
    box = dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.9)
    ax.text(1.42, 0.29, r"$\tau\le\frac12$: every run converges", color=GREEN, fontsize=7, va="center")
    ax.text(12.5, 1.25, r"rotating wave", color="white", fontsize=7.5, ha="center", va="center")
    ax.text(1.95, 0.93, r"$\tau^*(A)$", fontsize=7.5, ha="left", va="center", bbox=box)
    cb = fig.colorbar(pc, ax=ax, pad=0.025, fraction=0.05, ticks=[0, 0.5, 1])
    cb.ax.tick_params(labelsize=6.5, width=0.4, length=2)
    cb.outline.set_linewidth(0.4)
    cb.set_label(r"fraction ending on the wave", fontsize=6.5, labelpad=2)

    ax = axes[1]
    panel_title(ax, r"(b) rotation frequency")
    tt = np.linspace(0.5, 1.6, 300)
    ax.plot(tt, np.sqrt(tt - 0.5) / tt, color="black", lw=1.0, label=r"$\omega=\sqrt{\tau-\frac12}\,/\,\tau$")
    for ratio, col, mk, ms in ((10.0, BLUE, "o", 4.6), (30.0, RED, "+", 4.2)):
        A = np.diag([ratio, 1.0, 0.5])
        xs, ys = [], []
        for tau in np.arange(0.55, 1.61, 0.075):
            if tau <= stability_threshold(ratio, 1.0) + 0.01:
                continue
            W0, M0 = random_start(np.random.default_rng(7), 2, 3)
            sol = flow(W0, M0, A, tau, 700.0, dense=True, rtol=1e-9, atol=1e-11)
            t2 = np.linspace(600, 700, 5001)
            Y = sol.sol(t2)
            ang = np.unwrap(np.arctan2(Y[3], Y[0]))
            xs.append(tau)
            ys.append(abs(ang[-1] - ang[0]) / (t2[-1] - t2[0]))
        ax.plot(xs, ys, mk, color=col, ms=ms, mfc="none", mew=0.9, label=rf"simulation, $\lambda_1/\lambda_2={ratio:g}$")
        err = np.max(np.abs(np.array(ys) - np.sqrt(np.array(xs) - 0.5) / np.array(xs)))
        print(f"fig6: ratio {ratio:g}: max |omega_sim - omega_exact| = {err:.2e} over {len(xs)} values of tau")
    ax.set_xlim(0.5, 1.62)
    ax.set_ylim(0, 0.82)
    ax.set_xlabel(r"$\tau$")
    ax.set_ylabel(r"angular frequency $\omega$")
    ax.legend(loc="lower right", handlelength=1.4, labelspacing=0.3, borderaxespad=0.3, fontsize=6.5)
    save(fig, "fig6_sharpness")


# ------------------------------------------------------------------ self-checks of the formulas quoted in the paper

def checks():
    # Proposition 6.1: the explicit rotating wave solves the ODE (compare with numerical integration)
    for tau, lam in ((0.51, 4.0), (0.6, 10.0), (1.0, 10.0), (2.0, 3.0)):
        A = np.diag([lam, 0.7 * lam, 0.2 * lam])
        m1, m2, u0, om = rotating_wave(tau, lam)
        W0 = np.zeros((2, 3))
        W0[:, 0] = u0
        T = 2 * np.pi / om
        ts = np.linspace(0, T, 9)
        sol = flow(W0, np.diag([m1, m2]), A, tau, T, t_eval=ts, rtol=1e-12, atol=1e-13)
        err = 0.0
        for t, y in zip(ts, sol.y.T):
            R = np.array([[np.cos(om * t), -np.sin(om * t)], [np.sin(om * t), np.cos(om * t)]])
            W, M = unpack(y, 2, 3)
            err = max(err, np.abs(W[:, 0] - R @ u0).max(), np.abs(M - R @ np.diag([m1, m2]) @ R.T).max())
        print(f"check 6.1: tau={tau}, lambda={lam}: max deviation from the formula over one period {err:.1e}")
        assert err < 1e-7
    # Proposition 6.2: the threshold agrees with the spectrum of the Jacobian at a principal equilibrium
    for lams in ([10.0, 1.0, 0.5], [3.0, 2.0, 0.6], [4.0, 1.0, 0.5]):
        A, k, n = np.diag(lams), 2, 3
        y0 = np.concatenate([(np.diag(lams[:2]) @ np.eye(2, 3)).ravel(), np.diag(lams[:2]).ravel()])
        cols = [i for i in range(10) if i != 8]  # coordinates W (6) and M11, M12 = M21, M22
        B = np.zeros((10, 9))
        for c, i in enumerate(cols):
            B[i, c] = 1.0
        B[8, 7] = 1.0
        ts = stability_threshold(lams[0], lams[1])
        out = []
        for tau in (ts - 0.02, ts + 0.02):
            J = np.column_stack([(rhs(0, y0 + 1e-6 * B[:, c], k, n, A, tau) - rhs(0, y0 - 1e-6 * B[:, c], k, n, A, tau))
                                 / 2e-6 for c in range(9)])
            out.append(np.linalg.eigvals(np.linalg.lstsq(B, J, rcond=None)[0]).real.max())
        print(f"check 6.2: spectrum {lams}: tau* = {ts:.4f}; max Re eigenvalue just below {out[0]:+.1e}, just above {out[1]:+.1e}")
        assert out[0] < 1e-6 < out[1]


FIGS = {"fig1": fig1, "fig3": fig3, "fig4": fig4, "fig5": fig5, "fig6": fig6, "checks": checks}

if __name__ == "__main__":
    for name in (sys.argv[1:] or list(FIGS)):
        FIGS[name]()
