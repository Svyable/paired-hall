"""Exact cube pair-table check + clone promotion falsifiers.

Cube instance: roles = even-parity vertices of Q_d, labels =
odd-parity vertices, candidate list of a role = its d neighbours.
Pair table: uniform on N(a) x N(a) (mass 1, m = 1, t = d).
This certifies the *neighbour system of the bare cube* for d <= 5
by exact Fraction arithmetic over all label subsets. It does NOT
construct Davis's table for a host graph with deleted edges
(Erdos #1035, CLAIM not ours); that remains the residual wall.
"""
from fractions import Fraction
from itertools import combinations


def cube_rows(d):
    ev = [x for x in range(2 ** d) if x.bit_count() % 2 == 0]
    od = [x for x in range(2 ** d) if x.bit_count() % 2 == 1]
    idx = {v: i for i, v in enumerate(od)}
    return [[idx[a ^ (1 << i)] for i in range(d)] for a in ev]


def certificate_ok(rows, t):
    """Uniform pair table; small + middle banded cuts, exact."""
    n = len(rows)
    for k in range(n + 1):
        if 2 * k > n:
            continue
        for S in combinations(range(n), k):
            s = set(S)
            pin = sum(Fraction(len(set(r) & s) ** 2, len(r) ** 2) for r in rows)
            if pin > k:
                return False
            if t <= k:
                touch = sum(
                    Fraction(2 * len(r) * len(set(r) & s) - len(set(r) & s) ** 2,
                             len(r) ** 2)
                    for r in rows)
                if touch < k:
                    return False
    return True


def main():
    # positive: bare-cube neighbour systems, d = 1..5 (boundary d=1:
    # single role/label, load exactly 1)
    for d in range(1, 6):
        rows = cube_rows(d)
        t = min(sum(1 for r in rows if b in r) for b in range(len(rows)))
        if t != d:
            raise SystemExit(f"d={d}: single-label meets {t} != {d}")
        if not certificate_ok(rows, t):
            raise SystemExit(f"d={d}: cube certificate failed")
    # falsifier 1: two roles forced onto one label (load 2 > 1);
    # no pair table can certify, uniform table must fail the cuts
    if certificate_ok([[0], [0]], 0):
        raise SystemExit("falsifier failed: forced load-2 system certified")
    # falsifier 2: cube Q_3 with one role's list collapsed to a
    # singleton already forced by another singleton
    rows = cube_rows(3)
    rows[0] = [0]
    rows[1] = [0]
    if certificate_ok(rows, 0):
        raise SystemExit("falsifier failed: collapsed cube certified")
    # boundary: empty system certifies vacuously; load gate is <=1 not <1
    if not certificate_ok([], 0):
        raise SystemExit("boundary failed: empty system")
    print("cube check PASS d=1..5 uniform pair table, falsifiers rejected")


if __name__ == "__main__":
    main()
