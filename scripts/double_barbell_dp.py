#!/usr/bin/env python3
"""Deterministic numerical consistency check for the double-barbell lazy walk on Z/NZ.

Hand-transcribed from `doubleBarbell` in
`CycleMergingSharpness/Lib/FinGraph/DoubleBarbell.lean` (line 59) and the lazy
kernel `K_t = (I + P_t) / 2` in `.../Lib/FinGraph/Cycle.lean`. It is not
extracted from Lean and has no machine-checked link to the Lean proof. The Lean
merging predicate is `MergesBy` in `P25_EJP1456/Conjectures.lean` (there is no
`mergesBy` in `Probability/TimeInhomogeneous.lean`).

Coordinates match Lean's `doubleBarbell`: heavy edges have conductance
`(1 / 2) * max(1, t ** alpha)` and light edges have conductance `1 / 2`.
Multiplying all conductances at a fixed time by 2 gives the paper-faithful
coordinates (`max(1, t ** alpha)` and `1`) with identical lazy kernels K_t and
identical laws.

The script evolves the laws started at `0` and `floor(N / 2)` exactly by
double-precision vector recursion mu_t = mu_{t-1} K_t and nu_t = nu_{t-1} K_t
(no sampling), and reports the first `t` with d_TV(mu_t, nu_t) <= eta. This is
the pair merging time `T_mer(0, floor(N / 2), eta)`, a lower bound on the
paper's max-over-pairs `T_mer(eta)`. It is not a computation of that maximum.

Cheap assertions check probability normalization and nonnegativity, that total
variation is nonincreasing, the edge floor, and the mass identity
`max_x pi_t(x) = max(1, t ** alpha)` attained at interior arc vertices. The
first-crossing time is robust to last-digit roundoff at these sizes. The script
is a consistency/regression check, not a proof.
"""

import argparse
import math

TOL = 1e-12


def is_heavy(N: int, x: int) -> bool:
    return N < 12 or x < N // 4 or (N // 2 <= x < 3 * (N // 4))


def _check_probability(vec: list[float], label: str) -> None:
    if min(vec) < -TOL:
        raise AssertionError(f"{label} has a negative entry: {min(vec)}")
    total = sum(vec)
    if abs(total - 1.0) > TOL:
        raise AssertionError(f"{label} sums to {total}, not 1")


def _check_family_step(N: int, alpha: float, t: int, heavy: list[bool]) -> None:
    expected = max(1.0, t ** alpha)
    hw = 0.5 * expected
    c_edge = [hw if (heavy[x] and heavy[(x + 1) % N]) else 0.5 for x in range(N)]
    if min(c_edge) < 0.5 - TOL:
        raise AssertionError(f"edge floor violated at N={N}, t={t}")
    masses = [c_edge[(x - 1) % N] + c_edge[x] for x in range(N)]
    if max(masses) > expected + TOL:
        raise AssertionError(f"mass upper bound violated at N={N}, t={t}")
    if abs(max(masses) - expected) > TOL:
        raise AssertionError(f"max mass {max(masses)} != {expected} at N={N}, t={t}")
    interior = [
        x for x in range(N)
        if heavy[x] and heavy[(x - 1) % N] and heavy[(x + 1) % N]
    ]
    if not interior:
        raise AssertionError(f"no interior arc vertex at N={N}")
    if not any(abs(masses[x] - expected) <= TOL for x in interior):
        raise AssertionError(f"mass identity not attained on interior arc at N={N}, t={t}")


def pair_merging_time(N: int, alpha: float, eta: float = 0.25, max_t: int = 2_000_000) -> int:
    if N < 12:
        raise ValueError("This check targets N >= 12; the Lean small-N branch is separate.")
    heavy = [is_heavy(N, x) for x in range(N)]
    mu = [0.0] * N
    nu = [0.0] * N
    mu[0] = 1.0
    nu[N // 2] = 1.0

    tv = 0.5 * sum(abs(a - b) for a, b in zip(mu, nu))
    if tv <= eta:
        return 0
    prev_tv = tv

    for t in range(1, max_t + 1):
        hw = 0.5 * max(1.0, t ** alpha)
        c_edge = [
            hw if (heavy[x] and heavy[(x + 1) % N]) else 0.5
            for x in range(N)
        ]

        mu_next = [0.0] * N
        nu_next = [0.0] * N
        for x in range(N):
            c_left = c_edge[(x - 1) % N]
            c_right = c_edge[x]
            pi_x = c_left + c_right
            p_left = 0.5 * c_left / pi_x
            p_right = 0.5 * c_right / pi_x

            mx = mu[x]
            if mx:
                mu_next[x] += 0.5 * mx
                mu_next[(x - 1) % N] += p_left * mx
                mu_next[(x + 1) % N] += p_right * mx

            nx = nu[x]
            if nx:
                nu_next[x] += 0.5 * nx
                nu_next[(x - 1) % N] += p_left * nx
                nu_next[(x + 1) % N] += p_right * nx

        mu, nu = mu_next, nu_next
        _check_probability(mu, f"mu at N={N}, t={t}")
        _check_probability(nu, f"nu at N={N}, t={t}")
        tv = 0.5 * sum(abs(a - b) for a, b in zip(mu, nu))
        if tv > prev_tv + TOL:
            raise AssertionError(f"TV increased from {prev_tv} to {tv} at N={N}, t={t}")
        prev_tv = tv
        if t == 1 or t % 1000 == 0:
            _check_family_step(N, alpha, t, heavy)
        if tv <= eta:
            _check_family_step(N, alpha, t, heavy)
            return t

    raise RuntimeError(f"Did not merge by t={max_t} for N={N}, alpha={alpha}")


def ols_slope(xs: list[float], ys: list[float]) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main() -> None:
    parser = argparse.ArgumentParser(description="DP consistency check of double-barbell merging exponent.")
    parser.add_argument("--alpha", type=float, default=0.5)
    parser.add_argument("--eta", type=float, default=0.25)
    parser.add_argument("--sizes", type=int, nargs="+", default=[16, 24, 32, 40, 48])
    args = parser.parse_args()

    exponent = 2.0 / (1.0 - args.alpha)
    print(f"alpha={args.alpha}, eta={args.eta}, exponent of proven lower bound 2/(1-alpha)={exponent:.4f}")
    print("T_pair(N) = T_mer(0, floor(N/2), eta), a lower bound on max-over-pairs T_mer(eta)")
    print(f"{'N':>6} {'T_pair':>12} {'T_pair / N^exp':>18}")

    log_n, log_t, ratios = [], [], []
    for N in args.sizes:
        t_pair = pair_merging_time(N, args.alpha, args.eta)
        ratio = t_pair / (N ** exponent)
        print(f"{N:>6} {t_pair:>12} {ratio:>18.6f}")
        log_n.append(math.log(N))
        log_t.append(math.log(t_pair))
        ratios.append(ratio)

    slope = ols_slope(log_n, log_t)
    mean_ratio = sum(ratios) / len(ratios)
    rel_spread = (max(ratios) - min(ratios)) / mean_ratio
    print(f"\nOLS log-log slope over N={args.sizes}: {slope:.4f} (lower-bound exponent {exponent:.4f})")
    print(
        f"Prefactor T_pair / N^exp spread: {rel_spread:.4f} ({100 * rel_spread:.2f}%)"
        f" [min={min(ratios):.6f}, max={max(ratios):.6f}]"
    )


if __name__ == "__main__":
    main()
