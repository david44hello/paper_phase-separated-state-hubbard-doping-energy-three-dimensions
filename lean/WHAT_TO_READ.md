# What to read

This guide explains what the Lean files prove about *Splitting into Two Magnetic Phases Minimizes the 3D Hubbard Doping Energy to Leading Order at Strong Repulsion and Light Doping* and where to look.

## The short version

1. All five theorems of the paper are proved: Theorem 1.1, Theorem 1.2, Theorem 1.3, Theorem 2.1 and Theorem 5.3. Those on energies and ground states speak about the actual Hubbard and projected t-J Hamiltonians on the fermionic Fock space of the torus $(\mathbb{Z}/L\mathbb{Z})^3$.
2. Everything is proved from Lean's three axioms alone. No outside result is assumed. This includes Proposition 5.5, the positivity of the pair function $\Xi_0(K)$ for $K \ne 0$, which the paper verifies with a computer. Lean's kernel checks a certificate for it (see below).
3. To trust the result you need to read the statements in `RegistryChallenge.lean`, with the definitions at its beginning. `HubbardTexture/Defs.lean` has the same definitions. Lean checks the rest.

All hypotheses of a theorem stand in its Lean statement and in the definitions that it uses. The comments of the library, also those above the compared theorems and at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment. In `HubbardCoexistence/` and `HubbardDoping/`, the numbers of theorems and sections are those of two earlier papers.

## The compared statements

`RegistryChallenge.lean` has the definitions and sixteen theorems with open proofs. It imports Mathlib only. `RegistrySolution.lean` imports the library, which proves the same statements under the same names.

| Paper | Lean |
| --- | --- |
| Theorem 1.1, and the sentence after it on the upper limit | `theorem_1_1` |
| Theorem 1.2, energies | `theorem_1_2_energy` |
| Theorem 1.2, states | `theorem_1_2_states` |
| After Theorem 1.2: the thermodynamic limit first | `theorem_1_2_energy_iterated`, `theorem_1_2_states_iterated` |
| Theorem 1.3 | `theorem_1_3` |
| Theorem 5.3, for $X = \mathbb{R}^d$ and for $X = \mathbb{Z}^d$ | `theorem_5_3_continuum`, `theorem_5_3_lattice` |
| Theorem 2.1 | `theorem_2_1` |
| The exchange density $a$, the limit of $-F_0/(JN)$, exists and is positive | `section_1_1_exchange_density` |
| $a$ is the limit of $-F_0/(JN)$: the ground energy without holes is $-J$ times the largest expectation of the exchange sum | `section_1_3_undoped_energy` |
| $\omega_{\mathrm{AF}}$ has the minimal energy density: $a$ is the largest singlet density of translation invariant spin states, and it is attained | `section_1_3_minimal_energy` |
| Not in the paper: $e_\infty(\rho)$ is a lower limit of a bounded quantity for all small $\rho > 0$; sequences and local spin limits as in Theorem 1.2 exist | `eInfty_genuine`, `scalingSequence_exists`, `joint_limits_exist`, `iterated_limits_exist` |

Four remarks on the statements.

- **Theorem 5.3.** The paper has projections $P(x)$ of rank at most one. The proof does not need this, and the Lean statement has projections of any rank. In its second part the paper assumes $\Xi(K) \ge 0$ for all $K$, Lean only for almost all $K$. The bound for $\Phi$ in the hypotheses follows from $\mathcal{U} \ge 0$. The functions $\mathcal{U}$, $\mathcal{V}$ and $\Xi$ of the paper are `pairU`, `pairE` and `pairJ` in Lean, after the letters $U$, $E$ and $J$ of version 1. The integral of $\mathrm{tr}\,|\widehat{P}(K)|^2\, \Xi(K)$ over $K$ is taken in $[-\infty, \infty)$, with the convention $0 \cdot (-\infty) = 0$ as in the paper.
- **Theorem 1.3.** The numbers $\lambda_j$ are the values of the variational principle, over the $j$-dimensional spaces of smooth functions with compact support in $\Omega$. The paper allows this reading. That for nonempty $\Omega$ of finite volume these values are the eigenvalues of the operator with Dirichlet conditions is a standard fact, and it is not proved here. The Lean statement holds for every open $\Omega$ of finite volume.
- **Theorem 2.1** is stated for all states with $1 \le h \le N$ holes and no doubly occupied site, pure or mixed, as positive operators of trace one on Fock space.
- **The limits with the thermodynamic limit first** are stated without the claim that the inner limit exists for each fixed $\delta_k$ and $U_k$. Let $R_k = (U_k/4)^{1/5} \to \infty$ and $\delta_k R_k^3 \to c$ with $0 < c < \rho_*$. Then, for every $\varepsilon > 0$ and all large $k$, $R_k^2 X_h/h$ and $R_k^2 Y_h/h$ are within $\varepsilon$ of $\kappa_3$, where $X_h = E_h - E_0 - h(U/2 - 6)$ and $Y_h = F_h - F_0 + 6h$ are the doping energies, for all large even $L$ with $h/N$ close to $\delta_k$.

**Values that Lean fills in.** Lean gives a fixed value to the infimum of an empty set of real numbers, to the lower or upper limit of an unbounded quantity, to the integral of a function that is not integrable and to a quotient with denominator zero. None of these values matters for the theorems. The ground energies are infima over nonempty sets, because $h \le N$. The lower and the upper limit in Theorem 1.1 are taken of a bounded quantity along a nontrivial filter for all small $\rho > 0$ (`eInfty_genuine`), and only these $\rho$ matter for $\rho \to 0$. The limit that defines $a$ exists (`section_1_1_exchange_density`). In the limits of Theorem 1.2 one has $h \ge 1$ eventually, because $c > 0$ and $\delta_k > 0$, so the energy per hole is a true quotient. In Theorem 5.3 the entries of $P$ and, almost everywhere, the functions $\psi_j$ are zero outside of a set of finite volume, because the trace of a projection $P(x) \ne 0$ is at least 1. So their Fourier integrals and sums converge. The integral in $\mathcal{Q}_\theta$ converges, because $\widehat\psi_j$ decreases fast, $\widehat P$ is bounded and $w$ grows at most like $|p|^2$. For $\mathcal{U} = 0$ the function $\beta$ is defined as in the paper (`pairBetaE`). The form in Theorem 1.3 is an integral of a continuous function with compact support.

## The computation in Proposition 5.5

Let $\Xi_0$ be the pair function for $w(p) = |p|^2$, $\mu = 1$, $\theta = 0.347$ and the map $\Phi_0$ of equation (5.6), an integral over $p \in \mathbb{R}^3$ with $dp/(2\pi)^3$. The paper needs that $\Xi_0(K)$ is positive for all $K \ne 0$, with a lower bound that is a positive constant times $\min(1, |K|^{-2}) |K|^2$. The Lean proof has the following steps. All files are in `HubbardTexture/Pair/`.

1. *Two radii.* The integrand depends on $|p|$ and $|p+K|$ only, so the integral becomes one over $A = |p|^2$ and $B = |p+K|^2$ (`TwoRadii`, `Reduce`). It is $P(K) - \int \varphi$ with an explicit $P(K)$ (`Exact`) and $\varphi = b^2/(4U) \ge 0$.
2. *Cells.* On a rectangle in $(A, B)$ the functions $b$ and $U$ are bilinear up to a small error, and $t^2/(4u)$ is jointly convex in $t$ and $u > 0$. So the integral of $\varphi$ is at most the area times the mean of the four corner values, with $|b|$ enlarged and $U$ reduced by the error. In $K^2$ the function $\varphi$ is convex, so that the two ends of an interval of $|K|$ are enough.
3. *Certificate.* `Check` is a function on natural numbers. It adds up the bounds for a cover by cells and compares the sum with $P(K)$. The data in `Data/` have 384 intervals of $|K|$, which cover $1/100 \le |K| \le 100$, and more than 100,000 cells. The theorem that a positive answer implies the inequality for every $|K|$ in the interval is proved in Lean (`SoundEnd`). The answer itself is found by Lean's kernel (`decide +kernel`), so that no compiled program is trusted and `native_decide` is not used.
4. *Small and large $|K|$.* For $|K| \le 1/100$ and $|K| \ge 100$ the inequality is proved by estimates (`Small`, `Large`).

## The definitions

All definitions of the compared theorems are in `HubbardTexture/Defs.lean`.

| Content | Paper |
| --- | --- |
| Torus, $J = 4/U$, $R$, hole density, $X_h$ and $Y_h$; Fock space, the two Hamiltonians, ground energies at fixed electron number | 1.2 |
| The exchange density $a$; ground states (pure or mixed), spin states on $\mathbb{Z}^d$, saturated states, antiferromagnetic energy minimizers, translation-averaged limits | 1.2 |
| $e_\infty(\rho)$, $K_3$, $\rho_*$, $\kappa_3$ | 1.2 |
| $\mathcal{U}$, $\mathcal{V}$, $\beta$, $\Xi(K)$ and the form $\mathcal{Q}_\theta$ | 5 |
| Textures, the Berry connection, $W$, the values $\lambda_j$ | 1.4 |
| The kinetic energy of holes, the projection $p_x$, states with $h$ holes | 2 |

The definitions of the model are stated for $d = 2$ and $d = 3$, because the library of the earlier papers treats both. The theorems of this paper use $d = 3$.

## How the proofs are organized

`HubbardCoexistence` and `HubbardDoping` are the libraries of two earlier papers on the same model. They have the Hamiltonians, the comparison of the two models, the splitting of ground states into two phases, the directions of cells and flipped spins, and the bounds for loops of a hole. `HubbardTexture` adds the following.

| Paper | Files in `HubbardTexture/` |
| --- | --- |
| Theorem 5.3 and its lemmas | `Pair/Kernel`, `Core`, `Continuum`, `Lattice`, `Theorem` |
| The pair function, Lemma 5.4 and Proposition 5.5 | `Pair/Certificate` with the files named above, `Box/` |
| Lemma 5.2 and Theorem 1.3 | `Texture/` |
| The bounded form on the lattice, Proposition A.4 | `Limit/` |
| Lines with a turning direction, Lemma A.5 and Lemma A.6 | `Line/` |
| Flipped spins, Lemma 4.1 to Proposition 4.4 | `Flip/` |
| Walls, Proposition A.1 | `Wall/` |
| The angle between neighboring cells, Proposition A.2 | `Angle/` |
| The general lower bound | `Body/`, and `Main/Kinetic`, `Main/States` for Theorem 2.1 |
| The main theorems | `Main/Infinite`, `Main/StrongPhases`, `Main/Strong` |

## Which steps are proved differently

None of these changes a statement of the five theorems.

1. **Walls.** A wall of weak type has at most $\varkappa^2 l^2$ flipped sites in each of its two cells, where the paper allows $\varkappa^2 |D|$. Here $\varkappa$ is a small constant that is chosen after $\delta$. The number of marked sites is of the same order. With this choice almost every line through two cells meets no flipped site, so Lemma D.3, the general part of Lemma D.1 and the estimate for a layer are not needed.
2. **Lines.** The lines are cycles with a phase on every bond. The covering by quasi-periodic functions is not used.
3. **Lemma 4.3.** The estimate for the harmonic extension comes from the random walk. It has a weaker power of the distance than the one in the paper, which is enough.
4. **Proposition A.4.** The parameter $\zeta$ leaves room, so that it is enough to know that the pair function of the lattice is at least $-\varepsilon$ in the relevant range. Lemma B.2 is not needed.
5. **Proposition 5.5.** The computation is a new one, described above. It does not use the program of the paper.
6. **Long moves of a hole.** A hole goes around unit squares on a ladder. For an odd distance $m$ this exchanges it with the spin at that distance in at most $11 m$ steps, and all other spins stay at their places. An even distance is the sum of two odd ones.

## What is not formalized

- That the values $\lambda_j$ are the eigenvalues of the Friedrichs extension.
- After Theorem 1.2: the energy for $\rho_* \le c < 1$, and that the convergence is uniform for $c$ in a closed interval inside $(0, \rho_*)$.
- The other remarks, the values that the paper gives as decimals ($\rho_* \approx 0.458$, $\kappa_3 \approx 9.02$, $\alpha_3 = 0.6531\ldots$), the limit (F.1) and the table of the pair function, the discussion, and the relation to earlier work.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
