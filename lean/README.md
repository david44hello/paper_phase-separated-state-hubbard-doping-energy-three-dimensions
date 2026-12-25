<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000169](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000169&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Splitting into Two Magnetic Phases Minimizes the 3D Hubbard Doping Energy to Leading Order at Strong Repulsion and Light Doping

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/


Checked with lake comparator and nanoda.

Theorem numbers as in version 2 of the paper. (Theorems 2.1 and 5.3 are Theorems 9.1 and 2.3 of version 1.)

This folder proves the five theorems of the paper. The statements on energies and ground states are about the actual Hubbard and projected t-J Hamiltonians on the fermionic Fock space of the torus.

- **Theorem 1.1** (lowest kinetic energy at infinite repulsion and low hole density): proved.
- **Theorem 1.2** (doping energy and ground states at strong repulsion): proved, for joint limits and with the thermodynamic limit first (without the claim that the inner limit of the energies exists).
- **Theorem 1.3** (an inequality for Schrödinger operators in a texture): proved, for the values of the variational principle.
- **Theorem 5.3** (a bound by pairs of momenta, on $\mathbb{R}^d$ and on $\mathbb{Z}^d$): proved.
- **Theorem 2.1** (the general lower bound for holes): proved.

Everything is proved from Lean's three axioms alone. No outside result is assumed. The computer-assisted step of the paper, Proposition 5.5, is proved with a certificate that Lean's kernel evaluates.

Not formalized: that the values of the variational principle in Theorem 1.3 are the eigenvalues of the operator with Dirichlet conditions, the other remarks (among them the energy for $\rho_* \le c < 1$ and the uniform convergence in $c$), the relation to earlier work, and the discussion.

Lemma 4.3 is proved with a weaker power of the distance than in the paper. That is enough for the theorems.

The one file with open proofs is `RegistryChallenge.lean`. It states the sixteen compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the libraries and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately. The certificate for Proposition 5.5 takes most of the time.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
