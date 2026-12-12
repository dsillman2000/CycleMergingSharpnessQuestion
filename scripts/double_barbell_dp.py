#!/usr/bin/env python3
"""Deterministic dynamic program for the double-barbell lazy walk on Z/NZ.

Matches `CycleMergingSharpness.Lib.FinGraph.Cycle.doubleBarbell` and
`CycleMergingSharpness.Lib.Probability.TimeInhomogeneous.mergesBy`:
evolves the laws started at `0` and `N // 2` under `K_1 ... K_t` where
`K_t = (I + P_t) / 2`, and records the first `t` at which
`d_TV(mu_t^0, mu_t^{N//2}) <= eta` (default `eta = 0.25`).
"""

import argparse
import math


def is_heavy(N: int, x: int) -> bool:
    return N < 12 or x < N // 4 or (N // 2 <= x < 3 * (N // 4))


def merging_time(N: int, alpha: float, eta: float = 0.25, max_t: int = 2_000_000) -> int:
    heavy = [is_heavy(N, x) for x in range(N)]
    mu = [0.0] * N
    nu = [0.0] * N
    mu[0] = 1.0
    nu[N // 2] = 1.0

    if 0.5 * sum(abs(a - b) for a, b in zip(mu, nu)) <= eta:
        return 0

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
        tv = 0.5 * sum(abs(a - b) for a, b in zip(mu, nu))
        if tv <= eta:
            return t

    raise RuntimeError(f"Did not merge by t={max_t} for N={N}, alpha={alpha}")


def ols_slope(xs: list[float], ys: list[float]) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main() -> None:
    parser = argparse.ArgumentParser(description="DP check of double-barbell merging exponent.")
    parser.add_argument("--alpha", type=float, default=0.5)
    parser.add_argument("--eta", type=float, default=0.25)
    parser.add_argument("--sizes", type=int, nargs="+", default=[16, 24, 32, 40, 48])
    args = parser.parse_args()

    predicted = 2.0 / (1.0 - args.alpha)
    print(f"alpha={args.alpha}, eta={args.eta}, predicted exponent 2/(1-alpha)={predicted:.4f}")
    print(f"{'N':>6} {'T_mer':>10} {'T_mer / N^pred':>16}")

    log_n, log_t, ratios = [], [], []
    for N in args.sizes:
        t_mer = merging_time(N, args.alpha, args.eta)
        ratio = t_mer / (N ** predicted)
        print(f"{N:>6} {t_mer:>10} {ratio:>16.6f}")
        log_n.append(math.log(N))
        log_t.append(math.log(t_mer))
        ratios.append(ratio)

    slope = ols_slope(log_n, log_t)
    mean_ratio = sum(ratios) / len(ratios)
    rel_spread = (max(ratios) - min(ratios)) / mean_ratio
    print(f"\nOLS log-log slope over N={args.sizes}: {slope:.4f} (predicted {predicted:.4f})")
    print(
        f"Prefactor T_mer / N^pred spread: {rel_spread:.4f} ({100 * rel_spread:.2f}%)"
        f" [min={min(ratios):.6f}, max={max(ratios):.6f}]"
    )


if __name__ == "__main__":
    main()
