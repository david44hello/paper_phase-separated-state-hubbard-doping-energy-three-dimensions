# Cryptographic Timestamp Proof — paper_phase-separated-state-hubbard-doping-energy-three-dimensions (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_phase-separated-state-hubbard-doping-energy-three-dimensions (v2)`
- **Proof Package Generated:** `2026-12-24 23:00:40 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b49204992c768c38034fddf4e9bc80f11540d4a786aa4f929557087db37700a2`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 23:00:38 UTC** (signed by DigiCert, serial `0xE9E3C4544C8DE545DFF985EA51668F87`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 23:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `phase_separated_state_hubbard_doping_energy_three_dimensions_v2.pdf` | 1,201,384 | `b1e768e9ec431eaa5426c4e72d62cfac9292f204dfb3607067d153ea08fc99b6` |
| `phase_separated_state_hubbard_doping_energy_three_dimensions_v2.tex` | 167,341 | `bfe0c3436dd9dd37005a41e2749b139d8807300f4ef6a1311eb6cd0c7b1b5748` |
| `phase_separated_state_hubbard_doping_energy_three_dimensions_v2_source.zip` | 2,103,311 | `ca6f0a9f9d31ec78becb8178c61da6bf94a47e3f06dc7b74d6408bf5af65492d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b49204992c768c38034fddf4e9bc80f11540d4a786aa4f929557087db37700a2`) at **`2026-12-24 23:00:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `phase_separated_state_hubbard_doping_energy_three_dimensions_v2.pdf.tsr` certifies `phase_separated_state_hubbard_doping_energy_three_dimensions_v2.pdf` (SHA-256 `b1e768e9ec431eaa5426c4e72d62cfac9292f204dfb3607067d153ea08fc99b6`) at **`2026-12-24 23:00:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b49204992c768c38034fddf4e9bc80f11540d4a786aa4f929557087db37700a2`) — **Pending Bitcoin confirmation — submitted 2026-12-24 23:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `phase_separated_state_hubbard_doping_energy_three_dimensions_v2.pdf.ots` certifies `phase_separated_state_hubbard_doping_energy_three_dimensions_v2.pdf` (SHA-256 `b1e768e9ec431eaa5426c4e72d62cfac9292f204dfb3607067d153ea08fc99b6`) — **Pending Bitcoin confirmation — submitted 2026-12-24 23:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25610743
- **GitHub:** https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25610743`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_phase-separated-state-hubbard-doping-energy-three-dimensions (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `phase_separated_state_hubbard_doping_energy_three_dimensions_v2.pdf` and `phase_separated_state_hubbard_doping_energy_three_dimensions_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
