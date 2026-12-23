# Cryptographic Timestamp Proof — paper_time-varying-wave-absorption-causal-limits (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_time-varying-wave-absorption-causal-limits (v4)`
- **Proof Package Generated:** `2026-12-23 04:12:00 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0a93b7621dfb3218352160b2201ee097998315f64ea1bc4ad7a1dda1c60a8d55`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:11:59 UTC** (signed by DigiCert, serial `0x1F8D5794A37A93F6E2F6E082AC5E281B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `time_varying_wave_absorption_causal_limits_v4_frozen.pdf` | 1,014,311 | `614eb8c912f006ed9beae918283b67fafe30d87334e264dffd75942e6260c637` |
| `time_varying_wave_absorption_causal_limits_v4.tex` | 144,444 | `261dba3ea9e9509dd77521a1ec2e136f8d135458650037efa36e5312ebfcd17b` |
| `time_varying_wave_absorption_causal_limits_v4_source.zip` | 48,200 | `7026d36882e94daede737f2db21cc9e5eaf8087d3f701dd6b97bc691e0f63e2b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0a93b7621dfb3218352160b2201ee097998315f64ea1bc4ad7a1dda1c60a8d55`) at **`2026-12-23 04:11:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `time_varying_wave_absorption_causal_limits_v4_frozen.pdf.tsr` certifies `time_varying_wave_absorption_causal_limits_v4_frozen.pdf` (SHA-256 `614eb8c912f006ed9beae918283b67fafe30d87334e264dffd75942e6260c637`) at **`2026-12-23 04:11:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0a93b7621dfb3218352160b2201ee097998315f64ea1bc4ad7a1dda1c60a8d55`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `time_varying_wave_absorption_causal_limits_v4_frozen.pdf.ots` certifies `time_varying_wave_absorption_causal_limits_v4_frozen.pdf` (SHA-256 `614eb8c912f006ed9beae918283b67fafe30d87334e264dffd75942e6260c637`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551205
- **GitHub:** https://github.com/david44hello/paper_time-varying-wave-absorption-causal-limits/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551205`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_time-varying-wave-absorption-causal-limits/tree/v4`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_time-varying-wave-absorption-causal-limits`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `time_varying_wave_absorption_causal_limits_v4_frozen.pdf` and `time_varying_wave_absorption_causal_limits_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
