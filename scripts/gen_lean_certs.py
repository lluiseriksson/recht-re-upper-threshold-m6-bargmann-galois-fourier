"""Generate level-by-level BinTree certificates for Lean 4 kernel verification (rfl).

Because Lean 4's kernel WHNF reducer does not memoize let-bound trees across multiple
pushBit calls in a recursive DP, providing the exact intermediate trees at each depth
k = 1..n allows the Lean 4 kernel to verify every step `step(L_{k-1}) = L_k` by `rfl`
in O(n * 2^{n-1}) operations (< 2 seconds total, ZERO Classical.choice, ZERO ofReduceBool).
"""

from __future__ import annotations

from pathlib import Path


def gadd(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def gmul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gconj(a: tuple[int, int]) -> tuple[int, int]:
    return (a[0], -a[1])


def gsmul(c: int, a: tuple[int, int]) -> tuple[int, int]:
    return (c * a[0], c * a[1])


def m3add(A, B):
    return [[gadd(A[r][c], B[r][c]) for c in range(3)] for r in range(3)]


def m3mul(A, B):
    out = [[(0, 0)] * 3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            s = (0, 0)
            for k in range(3):
                s = gadd(s, gmul(A[r][k], B[k][c]))
            out[r][c] = s
    return out


def fmt_g(g: tuple[int, int]) -> str:
    return f"⟨{g[0]}, {g[1]}⟩"


def fmt_m3(M) -> str:
    vals = [fmt_g(M[r][c]) for r in range(3) for c in range(3)]
    return "⟨" + ", ".join(vals) + "⟩"


def build_tree_str(d: dict, depth: int, fmt_fn, prefix: int = 0, bit: int = 0) -> str:
    if bit == depth:
        if prefix in d:
            return f"(.leaf {fmt_fn(d[prefix])})"
        return ".empty"
    l = build_tree_str(d, depth, fmt_fn, prefix, bit + 1)
    r = build_tree_str(d, depth, fmt_fn, prefix | (1 << bit), bit + 1)
    if l == ".empty" and r == ".empty":
        return ".empty"
    return f"(.node {l} {r})"


def generate_certs_lean() -> str:
    oct_vecs = [
        [(1, 0), (1, 0), (1, 1)],
        [(1, 0), (-1, 0), (-1, 1)],
        [(1, 0), (1, 0), (-1, -1)],
        [(1, 0), (-1, 0), (1, -1)],
        [(2, 0), (0, 0), (0, 0)],
        [(0, 0), (2, 0), (0, 0)],
    ]
    oct_mats = [
        [[gsmul(3, gmul(v[r], gconj(v[c]))) for c in range(3)] for r in range(3)]
        for v in oct_vecs
    ]
    m3one = [[(1, 0) if r == c else (0, 0) for c in range(3)] for r in range(3)]
    cur = {0: m3one}
    oct_levels = []
    for _ in range(6):
        nxt = {}
        for mask, M in cur.items():
            for j in range(6):
                if not (mask & (1 << j)):
                    nm = mask | (1 << j)
                    P = m3mul(oct_mats[j], M)
                    nxt[nm] = m3add(nxt[nm], P) if nm in nxt else P
        oct_levels.append(nxt)
        cur = nxt
    assert oct_levels[5][63][0][0] == (2985984, 0)

    def c7add(a, b):
        return tuple(a[i] + b[i] for i in range(7))

    def c7shift(k, a):
        k %= 7
        return tuple(a[(i - k) % 7] for i in range(7))

    def qr7apply(j, u):
        p0 = c7shift(7 - (1 * j) % 7, u[0])
        p1 = c7shift(7 - (2 * j) % 7, u[1])
        p2 = c7shift(7 - (4 * j) % 7, u[2])
        proj = c7add(p0, c7add(p1, p2))
        return (c7shift(1 * j, proj), c7shift(2 * j, proj), c7shift(4 * j, proj))

    def v3c7add(u, v):
        return (c7add(u[0], v[0]), c7add(u[1], v[1]), c7add(u[2], v[2]))

    def fmt_c7(a):
        return "⟨" + ", ".join(str(x) for x in a) + "⟩"

    def fmt_v3c7(u):
        return f"⟨{fmt_c7(u[0])}, {fmt_c7(u[1])}, {fmt_c7(u[2])}⟩"

    c7one = (1, 0, 0, 0, 0, 0, 0)
    cur7 = {0: (c7one, c7one, c7one)}
    qr7_levels = []
    for _ in range(6):
        nxt = {}
        for mask, u in cur7.items():
            for b in range(6):
                if not (mask & (1 << b)):
                    nm = mask | (1 << b)
                    v = qr7apply(b + 1, u)
                    nxt[nm] = v3c7add(nxt[nm], v) if nm in nxt else v
        qr7_levels.append(nxt)
        cur7 = nxt
    x0 = qr7_levels[5][63][0]
    assert [x0[i] - x0[6] for i in range(6)] == [874, 0, 0, 0, 0, 0]

    def c8add(a, b):
        return tuple(a[i] + b[i] for i in range(4))

    def c8shift(k, a):
        k %= 8
        a0, a1, a2, a3 = a
        if k == 0:
            return (a0, a1, a2, a3)
        if k == 1:
            return (-a3, a0, a1, a2)
        if k == 2:
            return (-a2, -a3, a0, a1)
        if k == 3:
            return (-a1, -a2, -a3, a0)
        if k == 4:
            return (-a0, -a1, -a2, -a3)
        if k == 5:
            return (a3, -a0, -a1, -a2)
        if k == 6:
            return (a2, a3, -a0, -a1)
        return (a1, a2, a3, -a0)

    def z8apply(j, u):
        p0 = u[0]
        p1 = c8shift(8 - (1 * j) % 8, u[1])
        p2 = c8shift(8 - (3 * j) % 8, u[2])
        proj = c8add(p0, c8add(p1, p2))
        return (proj, c8shift(1 * j, proj), c8shift(3 * j, proj))

    def v3c8add(u, v):
        return (c8add(u[0], v[0]), c8add(u[1], v[1]), c8add(u[2], v[2]))

    def fmt_c8(a):
        return "⟨" + ", ".join(str(x) for x in a) + "⟩"

    def fmt_v3c8(u):
        return f"⟨{fmt_c8(u[0])}, {fmt_c8(u[1])}, {fmt_c8(u[2])}⟩"

    c8one = (1, 0, 0, 0)
    cur8 = {0: (c8one, c8one, c8one)}
    z8_levels = []
    for _ in range(7):
        nxt = {}
        for mask, u in cur8.items():
            for b in range(7):
                if not (mask & (1 << b)):
                    nm = mask | (1 << b)
                    v = z8apply(b + 1, u)
                    nxt[nm] = v3c8add(nxt[nm], v) if nm in nxt else v
        z8_levels.append(nxt)
        cur8 = nxt
    assert z8_levels[6][127] == ((5776, 0, 0, 0), (6288, 0, 0, 0), (6288, 0, 0, 0))

    lines = [
        "import RechtReUpperThreshold.Core",
        "",
        "/-! Auto-generated intermediate BinTree certificates for instant `rfl` kernel reduction. -/",
        "",
        "namespace RechtReUpperThreshold",
        "",
    ]
    for k, d in enumerate(oct_levels, 1):
        lines.append(f"def octCertL{k} : BinTree Mat3G := {build_tree_str(d, 6, fmt_m3)}")
    lines.append("")
    for k, d in enumerate(qr7_levels, 1):
        lines.append(f"def qr7CertL{k} : BinTree Vec3C7 := {build_tree_str(d, 6, fmt_v3c7)}")
    lines.append("")
    for k, d in enumerate(z8_levels, 1):
        lines.append(f"def z8CertL{k} : BinTree Vec3C8 := {build_tree_str(d, 7, fmt_v3c8)}")
    lines.append("")
    lines.append("end RechtReUpperThreshold")
    return "\n".join(lines) + "\n"


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    out_path = root / "lean" / "RechtReUpperThreshold" / "Certs.lean"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    text = generate_certs_lean()
    out_path.write_text(text, encoding="utf-8")
    print(f"Wrote {out_path} ({len(text)} bytes)")


if __name__ == "__main__":
    main()
