# Cryptographic Timestamp Proof — paper_phase-separated-state-hubbard-doping-energy-three-dimensions (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_phase-separated-state-hubbard-doping-energy-three-dimensions (v1)`
- **Proof Package Generated:** `2026-12-23 23:50:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `24286b7e0426019cfacc573b6479e682b9c0bc66c376812a6915bd0044bc4ce5`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 23:50:16 UTC** (signed by DigiCert, serial `0x49C2116625A4824F29DCC7F8012F40AD`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 23:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `phase_separated_state_hubbard_doping_energy_three_dimensions_v1.pdf` | 562,548 | `ea67b4ddd3b8299e229b1736534cc7a81dd65d5308b401d6fe5778c654fc3b8b` |
| `phase_separated_state_hubbard_doping_energy_three_dimensions_v1.tex` | 110,096 | `7c7058044982cba1c0ed755ed8dfa8887a684eb57eb50c32aca26e1584c4ac4a` |
| `phase_separated_state_hubbard_doping_energy_three_dimensions_v1_source.zip` | 37,025 | `6643e1eaf420e4ecc9a56db02c73bb0a021da491fc56f8d3ef1b469bc894fbd9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `24286b7e0426019cfacc573b6479e682b9c0bc66c376812a6915bd0044bc4ce5`) at **`2026-12-23 23:50:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `phase_separated_state_hubbard_doping_energy_three_dimensions_v1.pdf.tsr` certifies `phase_separated_state_hubbard_doping_energy_three_dimensions_v1.pdf` (SHA-256 `ea67b4ddd3b8299e229b1736534cc7a81dd65d5308b401d6fe5778c654fc3b8b`) at **`2026-12-23 23:50:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `24286b7e0426019cfacc573b6479e682b9c0bc66c376812a6915bd0044bc4ce5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 23:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `phase_separated_state_hubbard_doping_energy_three_dimensions_v1.pdf.ots` certifies `phase_separated_state_hubbard_doping_energy_three_dimensions_v1.pdf` (SHA-256 `ea67b4ddd3b8299e229b1736534cc7a81dd65d5308b401d6fe5778c654fc3b8b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 23:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25583914
- **GitHub:** https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25583914`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-three-dimensions`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_phase-separated-state-hubbard-doping-energy-three-dimensions (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `phase_separated_state_hubbard_doping_energy_three_dimensions_v1.pdf` and `phase_separated_state_hubbard_doping_energy_three_dimensions_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
