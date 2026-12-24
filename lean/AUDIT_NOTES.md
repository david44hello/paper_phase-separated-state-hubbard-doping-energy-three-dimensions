# Notes on scope

## No outside input

No theorem has an outside result as a hypothesis. Proposition 5.5, which the paper verifies with a computer, is proved with a certificate that Lean's kernel evaluates. `native_decide` is not used. [WHAT_TO_READ.md](WHAT_TO_READ.md) describes the certificate.

## Conventions

- The torus has even side $L \ge 4$. The hopping amplitude is 1, $J = 4/U$ and $R = J^{-1/5}$. The definitions of the model cover $d = 2$ and $d = 3$, the theorems here use $d = 3$.
- `torusE d L U h` and `torusF d L U h` are ground energies at $N - h$ electrons, for $h \le N$.
- `kineticMin d L h` is the ground energy of the projected model at $J = 0$ with $h$ holes, plus $2dh$.
- `eInfty d ρ` is a lower limit of real numbers. `eInfty_genuine` proves for all small $\rho > 0$ that the filter $L \to \infty$, $h/N \to \rho$ is nontrivial and that the quantity is bounded along it.
- The exchange density $a$ is defined as an upper limit along even tori. `section_1_1_exchange_density` proves that the limit exists and is positive.
- A ground state is a positive operator of trace one on Fock space, carried by the sector, with the lowest energy. So mixed states are included.
- A spin state on $\mathbb{Z}^d$ is a consistent family of density matrices on finite windows. Limits are limits of all matrix entries on every window.
- `texLambda Ω χ α j` is the infimum over the $j$-dimensional spaces of test functions of the largest value of the form on unit vectors. It has values in $[0, \infty]$, and the sum in Theorem 1.3 is one in $[0, \infty]$.
- `pairJ` has values in $[-\infty, \infty]$, and under the hypotheses of Theorem 5.3 in $[-\infty, \infty)$. `eintegral` is the integral of the positive part minus that of the negative part. The positive part is integrable in Theorem 5.3, so $\infty - \infty$ does not occur.
- In Theorem 5.3 the projection $\Gamma \le P$ is given by an orthonormal basis of its range (`IsFrame`, `IsLatFrame`). For $\mathbb{R}^d$ the Fourier transforms of these functions decrease faster than every power, as in the paper.

## Reading Theorem 1.2

The theorems on energies are about sequences of even tori, couplings and hole numbers with $R \to \infty$, $L/R \to \infty$ and $\delta R^3 \to c$. A subsequence of such a sequence is again one, so limits along subsequences are included. The theorems on states say that every local limit of translation-averaged ground states is the mixture with the weight $c/\rho_*$. They do not describe the shape of the ferromagnetic region.

## Differences between the proofs

The main statements are those of the paper, with weaker hypotheses in Theorem 5.3. Some steps are stated or proved differently; see [WHAT_TO_READ.md](WHAT_TO_READ.md).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
