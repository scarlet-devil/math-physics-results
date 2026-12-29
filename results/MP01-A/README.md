# MP01-A · Failure of eventual full-window Pick positivity in a hard-cutoff IPT–DMFT dimer

**The result.** At one fixed pair of positive parameters there is a unique admissible purely imaginary solution in the particle-hole-symmetric sector for every sufficiently large hard cutoff. The two full Pick matrices for the negative hybridization and the negative local Green function each have a negative quadratic form. Three adjacent points at the moving upper edge suffice.

The reference is É. Cancès, A. Kirsch and S. Perrin–Roussel, [A mathematical analysis of the discretized IPT-DMFT equations](https://arxiv.org/abs/2505.21287v1), Definition 2.3 and Remark 5.1. The remark discusses a limit while both the data and matrix sizes change. This entry tests **one strong reading**, namely that the full finite matrices become positive semidefinite at every sufficiently large cutoff for fixed parameters. The weaker issue of positivity in a limiting topology is separate.

## Formal statement

Fix the inverse temperature $\beta=1$ and use

$$
T=\frac{\pi}{\sqrt{1000}},\qquad U=\frac{\pi^2}{\sqrt{300}},\qquad m=N_\omega+1.
$$

For every integer $m\ge 10^{12}$ the following assertions hold in the specified sector.

1. There is exactly one nonnegative solution of the zero-padded real amplitude equations below. All retained self-energy, hybridization and local propagator amplitudes are strictly positive.
2. The entire $m$ by $m$ Cayley Pick matrix fails the positive semidefiniteness test for each of $-\Delta$ and $-G$.
3. For any nonnegative starting sequence, the normalized update after $k+1$ steps is within $2^{-k}$ of the unique solution in every coordinate.

These are the clauses of `Main.dimer_obstruction`. The theorem `Main.not_eventually_interpolable` denies the existence of a threshold beyond which one could choose, at each cutoff, a solution **in this sector** passing both tests. Here “interpolable” is defined by the finite matrix condition in [Main.v](proof/Main.v). The implication from failure of that condition to impossibility of exact Pick interpolation uses the classical Nevanlinna–Pick criterion recalled in Section 5 of the reference. The complex analysis theorem itself is outside this formalization.

The threshold is a sufficient bound chosen to keep the estimates elementary. It makes no claim about the first counterexample. The proof uses symbolic inequalities for arbitrary $m$, with no numerical diagonalization.

## How the equations are encoded

For indices $0\le n<m$, set $x_n=2n+1$, $\omega_n=\pi x_n$. Symbols $s,d,a,g$ below denote the real amplitudes in $\Sigma=-i s,\ \Delta=-i d,\ B=-i a,\ G=-i g$. The physical system is a two-site graph with a single edge. Its cavity has one site, zero on-site energy and unit coupling vector. Equations (19), (20) and (67) of the reference reduce to

$$
d_n=\frac{T^2}{\omega_n+s_n},\qquad
a_n=\frac1{\omega_n+d_n},\qquad
g_n=\frac1{\omega_n+s_n+d_n},
$$

$$
s_n=-U^2\sum_{k,l=-m}^{m-1} a_k a_l a_{n-1-k-l}.
$$

In the sum $a_{-1-j}=-a_j$ on the reflected half and the sequence vanishes outside $[-m,m-1]$. The index shift follows by adding the three odd frequencies. The sign follows from $(-i)^3=i$ and $\Sigma=-i s$. We use the paired range from (6), (9), (16) and the sum in (18). The printed lower endpoint in the sentence following (18) does not agree with that sum. No tail fitting or circular wraparound is used.

[Direct.v](proof/Direct.v) defines the two explicit loops in `rawCube` and their fixed-point problem `Dimer`. [Physical.v](proof/Physical.v) gives the conversion from $Y_n=x_n s_n/\pi$ to physical amplitudes. Values of $Y$ at $n\ge m$ are set to zero, so uniqueness includes the padding convention. The bath scales as $\pi$ times its normalized amplitude, the Green function as $1/\pi$ times its normalized amplitude. The variables $T,U$ are the physical parameters at $\beta=1$.

For a positive amplitude vector $y=d$ or $g$ the Cayley map sends $i y_n$ to $w(y_n)=(y_n-1)/(y_n+1)$. The literal condition `FullPick` is

$$
\sum_{i,j=0}^{m-1} c_i c_j
\frac{1-w(y_i)w(y_j)}{1-w(\omega_i)w(\omega_j)}
\ \ge 0 \qquad\text{for every real vector }c .
$$

Here the kernel is real and symmetric, so a real negative direction is enough. [Whole.v](proof/Whole.v) explicitly proves equivalence with tests on arbitrary finite index lists, including repetitions. [Cayley.v](proof/Cayley.v) proves the diagonal congruence used to pass to a three-node kernel.

## Proof in brief

**1. Split off the free tail.** Write $M=1/1000$, $b_i=1/x_i$ for positive nodes and $A_i=\pi a_i$. Then

$$
A_i=b_i-E_i,\qquad E_i=\frac{M}{x_i(x_i^2+Y_i+M)},\qquad
0\le E_i\le \frac{M}{x_i^3}.
$$

Extend $A,b,E$ by odd reflection and truncation. With $*$ denoting ordinary convolution in the integer index, the normalized update is
$Y'_n=-(x_n/300)(A*A*A)_{n-1}$.
Multiplying the convolution by the output odd frequency distributes one frequency to each of three equal terms. [Lattice.v](proof/Lattice.v) proves that product rule. [Harmonic.v](proof/Harmonic.v), [Signed.v](proof/Signed.v) and [Bridge.v](proof/Bridge.v) reduce the three terms to finite sums using the exact free harmonic convolution.

**2. Prove non-vacuity.** The regrouped update maps every nonnegative input to a vector with retained entries in $(0,1/8)$. On the unit cube its sup norm contraction factor is bounded by $1/2$. [Updates.v](proof/Updates.v), [Banach.v](proof/Banach.v) and [Orbit.v](proof/Orbit.v) prove existence, uniqueness and convergence. [Direct.v](proof/Direct.v) relates this map to the literal finite update. Zero self-energy corresponds to the initial bath $T^2/\omega_n$. For an initial bath of zero, the first cube is the free one, giving `start_leading`. The two starts need not agree at intermediate steps.

**3. Resolve the boundary sign.** Define $\delta^2Y=Y_{m-1}-2Y_{m-2}+Y_{m-3}$. The three contributions to $100\delta^2Y$ in [Remainder.v](proof/Remainder.v), [Boundary.v](proof/Boundary.v) and [Curvature.v](proof/Curvature.v) obey the following bounds.

| Contribution | Certified upper bound |
| --- | --- |
| Free harmonic sums | $2/10^8$ |
| Translated finite windows | $-37/10^5$ |
| Remaining convolution | $4\cdot 37/10^6$ |

The sign comes from the first correction at the lowest frequency, with $E_0\ge 88/10^5$. Its translated window has second difference at most $-1$. Summing the other window contributions uses $\sum_{i\ge1}x_i^{-3}\le1/16$ on every finite prefix. Together these estimates imply $\delta^2Y\le-10^{-7}$.

**4. Exhibit the obstruction.** On normalized nodes $X=(x+2,x,x-2)$, with $x=2m-3$, both normalized outputs have the form $v_i=L/(X_i+w_i)$. The bath uses $L=M,\ w_i=Y_i/X_i$ and the local propagator uses $L=1,\ w_i=Y_i/X_i+M/(X_i+Y_i/X_i)$. Use the vector $(1,-2,1)$ multiplied coordinatewise by $X_i+w_i$. The constant kernel cancels. With $Q_i=X_iw_i$ the remaining quadratic form has the sign of

$$
\frac{x(x-1)}{(x+2)^2}Q_0 - 2Q_1 +
\frac{x(x+1)}{(x-2)^2}Q_2 .
$$

Here subscripts $0,1,2$ refer to the three nodes in descending order. [Witness.v](proof/Witness.v) verifies both negative directions by exact real arithmetic. [Counterexample.v](proof/Counterexample.v) transports them to the two disk tests, including the different physical scalings.

## Verification and scope

Run `python3 verify.py` in this directory with Coq 8.20.1 on the path. The program checks the source inventory, builds from scratch and runs `coqchk -silent Main` recursively. The Coq proof does not use Python calculations as premises. `Print Assumptions` on each public theorem reports three standard-library dependencies.

- `ClassicalDedekindReals.sig_not_dec`
- `ClassicalDedekindReals.sig_forall_dec`
- `FunctionalExtensionality.functional_extensionality_dep`

These are classical real-number and function-extensionality assumptions. The development adds no project axioms or admitted lemmas. A successful build checks the formal statements. Agreement of the formal model with the paper, the interpretation of its wording and the applicability of the model to other solvers remain matters for scientific review.

The witness moves with the cutoff. The result alone does not decide eventual positivity on each fixed low-frequency block, the sign of an infinite limiting kernel, the limiting size of the negative eigenvalue, or convergence to a continuous physical solution. No claim is made about all complex branches, all graphs, tail-corrected implementations, cluster models or real-axis spectra.

