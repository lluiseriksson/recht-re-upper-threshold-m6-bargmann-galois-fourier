# Exact Resolution of the Upper Recht–Ré Noncommutative AM–GM Threshold ($m_*^+ = 6$, $n_*^+(6) = 7$)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Verification Stack:** Standalone Init-only Lean 4.36.0 (**ZERO `Classical.choice`**, ZERO `sorryAx`, ZERO `ofReduceBool`) + AST-audited zero-float SymPy & unconditional exact-integer CRT cyclotomic verifiers (`6/6 pytest`).

## Main Results

Given $n$ positive semidefinite Hermitian matrices $A_1, \dots, A_n \in \mathbb{C}^{D\times D}$ with $\sum_{i=1}^n A_i \preceq n I_D$, let
$$W_{m,n}(A) := \frac{(n-m)!}{n!} \sum_{\substack{i_1,\dots,i_m \in [n] \\ \text{distinct}}} A_{i_1}\cdots A_{i_m}$$
denote the $m$-factor without-replacement average of Recht and Ré (COLT 2012). Prior work proved that the **one-sided upper bound** $W_{m,n}(A) \preceq I$ holds universally for all $1 \le m \le 5$ ($n \ge m$), for $(m,n)=(6,n)$ with $n \ge 7$, and for $(m,n)=(7,n)$ with $n \ge 9$, while the earliest known upper-bound refutation started only at $m \ge 20$ via $S_n$-equivariant real transfer-matrix families (`ARR-2026-361KBXV4HJ99VSD5`, $n < \frac{1}{2}\csc^2(\pi/m) \sim \frac{1}{2\pi^2} m^2$).

This repository proves and machine-verifies four main theorems:

1. **Exact Upper Threshold $m_*^+ = 6$, $n_*^+(6) = 7$ (Bargmann-Phase Octahedral Witness $A_{\mathrm{oct}}$ & Realification $\Phi(A_{\mathrm{oct}})$):**
   Six explicit Gaussian-integer vectors $v_0,\dots,v_5 \in \mathbb{Z}[i]^3$ define rank-1 PSD matrices $A_j = \frac{3}{4} v_j v_j^* \in \frac{1}{4}\mathbb{Z}[i]^{3\times 3}$ with $\sum_{j=0}^5 A_j = 6 I_3$, conference involution $Q_{\mathrm{oct}}^2 = I_6$ on $K_{2,2,2}$, purely imaginary Bargmann 3-cycle invariant $\langle v_0,v_1\rangle\langle v_1,v_4\rangle\langle v_4,v_0\rangle = 8i$, and exact scalar averages
   $$W_{1,6} = I_3,\quad W_{2,6} = \frac{3}{5}I_3,\quad W_{3,6} = 0,\quad W_{4,6} = -\frac{27}{80}I_3,\quad W_{5,6} = 0,\quad \mathbf{W_{6,6}(A_{\mathrm{oct}}) = \frac{81}{80} I_3 = 1.0125\, I_3 \succ I_3}.$$
   Canonical realification $\Phi(X+iY) = \begin{pmatrix}X & -Y\\ Y & X\end{pmatrix}$ yields six **real symmetric rank-2** rational PSD matrices $\Phi(A_j) \in \frac{1}{4}\mathbb{Z}^{6\times 6}$ with $\sum \Phi(A_j) = 6 I_6$ and $W_{6,6}(\Phi(A_{\mathrm{oct}})) = \frac{81}{80} I_6 \succ I_6$. Combined with the companion working-paper upper bounds $W_{m,n} \preceq I$ ($m \le 5$, `ARR-2026-5YG0TT1H3V9EP97Z`) and $W_{6,n} \preceq I$ ($n \ge 7$, `ARR-2026-361KBXV4HJ99VSD5`), this pins **$m_*^+ = 6$** and **$n_*^+(6) = 7$** over both $\mathbb{C}$ and $\mathbb{R}$.

2. **Gram-Projector Cycle Trace Identity, Cyclic Diagonalization, and Galois–Ramanujan Integrality:**
   For any frequency subset $S \subset \mathbb{Z}_n$ ($|S| = D$), the Fourier projector family $A_j = v_j v_j^*$ ($(v_j)_a = \zeta_n^{s_a j}$) satisfies $\sum_{j=0}^{n-1} A_j = n I_D$, cyclic covariance $U A_j U^* = A_{j+1 \bmod n}$ forces $W_{m,n}(P_S)$ to be strictly diagonal, and $\operatorname{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$-invariance of the fixed-$j_1=0$ multivariable Ramanujan sum forces $\frac{(n-1)!}{(n-m)!} W_{m,n}(P_S) \in \operatorname{Diag}(\mathbb{Z}^D)$. For multiplier-transitive cyclic difference sets such as Paley quadratic residues $S = \mathrm{QR}_p$ ($p \equiv 3 \pmod 4$), $W_{m,n}(P_S) = c_{m,n}(S)\, I_D$ is an exact rational scalar multiple of $I_D$.

3. **Unpadded High-Degree Growth ($7 \le m \le 20$) and Off-Diagonal Threshold Lower Bounds ($n_*^+(m) \ge n+1$):**
   By the identity-padding law $W_{m+1,m+1}(A, I) = W_{m,m}(A)$, $A_{\mathrm{oct}}$ alone implies $W_{m,m} \not\preceq I$ for every $m \ge 6$ as a one-line corollary. Beyond constant $81/80$ padding, explicit unpadded rank-1 Fourier, Paley--Gauss, and Singer tight frames certified without floating-point arithmetic (via exact cyclotomic reduction and a 5-true-prime CRT algorithm over $[67108859, 67108837, 67108819, 67108777, 67108763]$) achieve rapid growth across $7 \le m \le 20$, reaching **$W_{19,19}(P_{\mathrm{QR}_{19}}) = \frac{36625974653276759}{3201186852864000} I_9 \approx 11.44137\, I_9$**. Eight off-diagonal CRT-certified pairs establish sharper lower bounds $n_*^+(m) \ge n+1$ for $m \in \{13, 15, 16, 17, 18, 19\}$, and exact identity-padding of $P_{\mathrm{QR}_{19}}$ by two identity matrices proves $W_{20,21}(P_{\mathrm{QR}_{19}}, I_9, I_9) = \frac{7099312637790641}{3201186852864000} I_9 \approx 2.21771\, I_9 \succ I_9$, yielding **$n_*^+(20) \ge 22$** (strictly improving the prior $S_{20}$-equivariant bound $n_*^+(20) \ge 21$).

4. **Generalized $(r+k)\times(r+k)$ Word-Wise Transfer-Matrix Law for $S_n$-Equivariant Families:**
   Every $S_n$-equivariant PSD family on the trivial-plus-standard sector $(\mathbb{C}^{n-1}_{\mathrm{std}}\otimes\mathbb{C}^r)\oplus\mathbb{C}^k$ satisfies the exact word-wise law $\langle (0,u), A_{i_m}\cdots A_{i_1} (0,u)\rangle = \langle u, (T_{r,k}^m)_{2,2} u\rangle$.

5. **Formal Verification Scope (Lean 4.36.0 — 25/25 Zero-`Classical.choice`):**
   Formalizes $A_{\mathrm{oct}}$ and $\Phi(A_{\mathrm{oct}})$ PSD forms over $\mathbb{Z}[i]^3$ and $\mathbb{Z}^6$, proves the formal DP-to-tuple homomorphism bridge (`oct_dp_bridge_and_exact_720`) equating `sumListOct (octTupleList k) = octSumLevel k` with `(octTupleList 6).length = 720`, verifies cyclotomic DP evaluations and cyclic covariance for $\mathrm{QR}_7$ and $\mathbb{Z}_8\{0,1,3\}$, and checks supporting scalar/modular arithmetic lemmas.

## Exact Certified Witness Table (`m = 6..20`, Zero Floats)

| $m = n$ | $D$ | Witness Family | Exact Rational Entry | Decimal | Certification Tier |
|---:|---:|---|---:|---:|---|
| 6 | 3 | Bargmann Octahedron $A_{\mathrm{oct}}$ & $\Phi(A_{\mathrm{oct}})$ | $81/80$ | 1.01250000 | Lean 4.36.0 kernel (0 `Classical.choice`) + SymPy |
| 7 | 3 | Paley–Gauss $\mathrm{QR}_7 = \{1,2,4\}$ (Fano) | $437/360$ | 1.21388889 | Lean 4.36.0 kernel (0 `Classical.choice`) + SymPy + CRT |
| 8 | 3 | Fourier $\mathbb{Z}_8 \{0,1,3\}$ | $131/105$ | 1.24761905 | Lean 4.36.0 kernel (0 `Classical.choice`) + SymPy + CRT |
| 9 | 3 | Fourier $\mathbb{Z}_9 \{0,1,3\}$ | $1341/1120$ | 1.19732143 | Exact SymPy $\mathbb{Z}[z]/(\Phi_9)$ + CRT |
| 10 | 3 | Fourier $\mathbb{Z}_{10} \{0,1,3\}$ | $1735/1512$ | 1.14748677 | Exact SymPy $\mathbb{Z}[z]/(\Phi_{10})$ + CRT |
| 11 | 5 | Paley–Gauss $\mathrm{QR}_{11} = \{1,3,4,5,9\}$ | $677/336$ | 2.01488095 | Exact SymPy $\mathbb{Z}[z]/(\Phi_{11})$ + CRT |
| 12 | 5 | Fourier $\mathbb{Z}_{12} \{0,1,6,8,9\}$ | $2279/1155$ | 1.97316017 | Exact SymPy $\mathbb{Z}[z]/(\Phi_{12})$ + CRT |
| 13 | 5 | Fourier $\mathbb{Z}_{13} \{0,1,4,7,12\}$ | $146091083/59875200$ | 2.43992643 | Exact SymPy $\mathbb{Z}[z]/(\Phi_{13})$ + CRT |
| 14 | 5 | Fourier $\mathbb{Z}_{14} \{0,1,8,10,11\}$ | $2821457/1263600$ | 2.23287195 | Exact 5-prime CRT mod $\Phi_{14}$ |
| 15 | 7 | Singer $(15,7,3)$ $\mathrm{PG}(3,2)$ | $3033683/768768$ | 3.94616191 | Exact 5-prime CRT mod $\Phi_{15}$ |
| 16 | 7 | Fourier $\mathbb{Z}_{16} \{0,1,2,3,5,7,11\}$ | $9585437/2149875$ | 4.45860201 | Exact 5-prime CRT mod $\Phi_{16}$ |
| 17 | 7 | Fourier $\mathbb{Z}_{17} \{0,1,2,4,5,8,10\}$ | $27806378567249/5230697472000$ | 5.31599824 | Exact 5-prime CRT mod $\Phi_{17}$ |
| 18 | 9 | Fourier $\mathbb{Z}_{18} \{0,1,3,4,6,8,10,13,15\}$ | $5128243529/952952000$ | 5.38142900 | Exact 5-prime CRT mod $\Phi_{18}$ |
| 19 | 9 | Paley–Gauss $\mathrm{QR}_{19}$ | $36625974653276759/3201186852864000$ | 11.44137357 | Exact 5-prime CRT mod $\Phi_{19}$ |
| 20 | 7 | Fourier $\mathbb{Z}_{20} \{0,1,2,4,5,8,10\}$ | $333479588063/59397021684$ | 5.61441599 | Exact 5-prime CRT mod $\Phi_{20}$ |

## Reproduction

```bash
# 1. Standalone Lean 4.36.0 kernel verification & ZERO-Classical.choice axiom audit
cd lean && lake build && lake env lean AuditAxioms.lean

# 2. AST-audited zero-float SymPy & exact CRT cross-check suite (6/6 pytest)
pip install sympy numpy pytest
pytest -v tests/test_recht_re_upper.py

# 3. Full unconditional 5-prime exact CRT regeneration of data/fig1_upper_threshold.json
python scripts/verify_high_m_exact_crt.py
```

## License

- Code and Lean 4 formalization: MIT License (`LICENSE`).
- Manuscript: CC-BY-4.0.
- Certified numerical/rational data tables (`data/`): CC0-1.0.
