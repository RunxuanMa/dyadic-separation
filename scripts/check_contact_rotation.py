"""Numerical checks for ContactRotation.md, including its feasible row example.

Requires NumPy. All large scores use row multiplicities. No optimizer is
assumed or computed here. The asymptotic claims in the note use proofs.
"""
from math import asinh, isclose, sqrt

import numpy as np


ALPHA = sqrt(3) / 2


def constants():
    c = asinh(1)
    u = (sqrt(2) + c) / 6
    energy = (2 + sqrt(2) + 5 * c) / 15
    midline = ((5 * sqrt(5) + 1) / 8 + asinh(2) / 2 + asinh(0.5)) / 6
    p = 2 * (energy - u)
    q = p - 2 * (midline - u)
    gap = p - 2 * q
    assert sqrt(p / q - 1) > 1.03311
    assert gap / p > 0.0325
    assert 2000 * gap - 11 > 7
    print(f"p0 = {p:.12f}, q0 = {q:.12f}, fraction = {gap / p:.8%}")
    return 199 * q / (3 * sqrt(ALPHA))


def row_score(m, k, d):
    """Sum over horizontal index differences and vertical row lags."""
    width = m + d
    h = sqrt(1 - d * d)
    assert 0 < d < 0.5 and width - 2 * k * h > 1
    dx = np.arange(-m, m + 1, dtype=float)
    multiplicity = m + 1 - abs(dx)

    def kernel(indices, heights, counts):
        total = 0.0
        for start in range(0, len(indices), 100):
            block = slice(start, start + 100)
            # The two possible offset signs give identical weighted sums.
            shift = (indices[block, None] % 2) * d
            dx2 = (dx[None, :] + shift) ** 2
            rows = np.sqrt(dx2 + heights[block, None] ** 2) @ multiplicity
            total += rows @ counts[block]
        return total

    # Within a single row the ordered sum doubles its unordered sum.
    # The reflection produces two identical halves.
    j = np.arange(k + 1)
    inside = kernel(j, j * h, (k + 1 - j) * np.where(j == 0, 1, 2))
    # For different halves the sum of row indices gives the height gap.
    j = np.arange(2 * k + 1)
    across = kernel(j, width - j * h, k + 1 - abs(j - k))
    return (inside + across) / width


def small_check(m, k, d):
    h = sqrt(1 - d * d)
    t = 1 / (m + d)
    lower = np.array([
        [(i + (j % 2) * d) * t, j * h * t]
        for j in range(k + 1) for i in range(m + 1)
    ])
    points = np.r_[lower, lower * [1, -1] + [0, 1]]
    diffs = points[:, None, :] - points[None, :, :]
    distances = np.linalg.norm(diffs, axis=2)
    assert isclose(distances.sum() / 2, row_score(m, k, d), rel_tol=1e-12)
    assert np.min(distances[np.triu_indices(len(points), 1)]) > t - 1e-12

    active = np.argwhere(np.triu(abs(distances - t) < 1e-13))
    walls = np.argwhere((abs(points) < 1e-13) | (abs(points - 1) < 1e-13))
    jacobian = []
    for i, j in active:
        row = np.zeros_like(points)
        row[i], row[j] = diffs[i, j], -diffs[i, j]
        jacobian.append(row.ravel())
    for i, j in walls:
        row = np.zeros_like(points)
        row[i, j] = 1
        jacobian.append(row.ravel())
    assert np.linalg.matrix_rank(jacobian) == 2 * len(points)

    # The first-order move in Section 7 preserves all active inequalities.
    endpoint = k * (m + 1) + (m if k % 2 == 0 else 0)
    direction = np.array([(-1) ** k, d / h])
    incident = (abs(distances[endpoint] - t) < 1e-13)
    assert min(diffs[endpoint, incident] @ direction) >= -1e-13
    mask = np.arange(len(points)) != endpoint
    gradient = (diffs[endpoint, mask] / distances[endpoint, mask, None]).sum(axis=0)
    assert gradient @ direction > 0


def main():
    limit = constants()
    for params in [(6, 1, 0.25), (8, 2, 0.48), (12, 5, 0.39)]:
        small_check(*params)
    print("Small row sums, contact ranks and improving directions checked")
    print(f"Predicted limit of normalized loss = {limit:.9f}")
    for m in (600, 1000, 2000, 4000, 8000):
        k = int(m / (2 * ALPHA)) - 200
        n = 2 * (m + 1) * (k + 1)
        loss = row_score(m, k, 0.5 - 1 / m) - row_score(m, k, 0.5 - 200 / m)
        print(f"m = {m:5d}   n = {n:10d}   normalized loss = {loss / n**1.5:.9f}")


if __name__ == "__main__":
    main()
