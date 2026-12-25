# Splitting into Two Magnetic Phases Minimizes the 3D Hubbard Doping Energy to Leading Order at Strong Repulsion and Light Doping

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/ZQKPK.GLXHJ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25610743  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25583913

## Abstract

When a few electrons are taken out of an antiferromagnet with strong repulsion, the holes may gather in a ferromagnetic region and leave the rest undoped. This picture goes back to Visscher and to Emery, Kivelson and Lin. The energy of such a state is only an upper bound, and it remained open whether another state has lower energy. We prove for the Hubbard model on the simple cubic lattice that, to leading order, no state has lower energy: the first correction to the energy -6t of each hole is exactly that of this state. This holds in the thermodynamic limit, for repulsion U → ∞ and a hole density of order U^(-3/5) at which the ferromagnetic region does not fill the lattice. In the ground states, a small window at a random place then shows a ferromagnet or an antiferromagnet, with probabilities equal to the fractions of the lattice in the two phases. Many separate ferromagnetic regions are not excluded. At infinite repulsion, also in the thermodynamic limit, no state of a dilute gas of holes has a lower kinetic energy than the polarized one, to leading order in the density. The proof uses a new inequality for fermions in a turning spin background and is partly computer-assisted.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). All main theorems (Theorems 1.1, 1.2, 1.3, 2.1 and 5.3) are proved in Lean, with no step of this paper and no result of the literature assumed. This includes the statements after Theorem 1.2 on the thermodynamic limit at fixed δ and U (without the claim that this first limit exists), and Proposition 5.5, which the paper verifies with a computer. The Lean proof does not use the program of the paper: it has a computation of its own, which Lean's kernel checks. The results of the two earlier papers of the author (doi:10.5281/zenodo.25442552 and doi:10.5281/zenodo.25581877) that the proofs use are proved in Lean as well. In Theorem 1.3 the numbers λ_j are the values of the variational principle, and in Theorem 5.3 the projections P(x) may have any rank. The lemmas and propositions are proved in the form that the main theorems need, Lemma 4.3 with a weaker power of the distance. Not formalized: Lemmas B.2 and D.3 and the general part of Lemma D.1, which the Lean proof does not need, that the λ_j are the eigenvalues of the operator, the energy for ρ_* ≤ c < 1 and the uniform convergence in c (after Theorem 1.2), the limit (F.1) of the pair function for large |K| and its table, the values that the paper gives as decimals, and the other remarks.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000169&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/

## Contents

- `paper/phase_separated_state_hubbard_doping_energy_three_dimensions_v2.pdf`: the paper (v2, 40 pages).
- `paper/phase_separated_state_hubbard_doping_energy_three_dimensions_v2.tex`: its LaTeX source.
- `paper/figure1_d3_red.pdf, paper/fig2_energy_3d.pdf, paper/fig3_mechanism.pdf, paper/fig4_pair.pdf, paper/fig3_hat.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 23:50:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981362** (`2026-12-23 23:53:42 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 23:00:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981485** (`2026-12-24 23:50:10 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
