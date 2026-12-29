# Every d-Dimensional Polytope with at Most d+2 Facet Directions Satisfies Hadwiger's (1957) Illumination Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/WGNQP.XFDPW  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25733973  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25724869

## Abstract

Hadwiger's illumination conjecture asks whether the boundary of every d-dimensional convex body can be illuminated by at most 2ᵈ directions, with equality precisely for parallelotopes. We prove this conjecture, including its equality statement, for every real d-polytope (d ≥ 1) with at most d + 2 facet directions (counting parallel facets once; allowing up to 2d + 4 facets), using one vector in each of 2ᵈ − 1 open orthants for every nonparallelotope. Under full coordinate range (each coordinate attaining 0 and 1), we settle the conjecture for common-value positively weighted disjoint block-sum cube sections, determine the exact illumination number b + ν of a single positively weighted hyperplane section, split locally simple three-level polytopes with parallel facet mates into products of segments and such sections, and prove the conjecture for compact convex constraints on positively weighted disjoint block sums (normalized to maximum weight 1 per block) inside the block-sum image whenever the constraint contains a translated unit cube. For a surjective linear map A : ℝᵈ → ℝʳ and a compact convex body Y ⊂ ℝʳ containing a common translate c + Z_B of every column-basis box (c ∈ A(int C)), K = C ∩ A⁻¹(Y) satisfies I(K) ≤ 2ᵈ with equality precisely for axis-parallel boxes, face-omission savings under additional image or shifted-box hypotheses, exact equality I(K) = τ(K) under doubled basis boxes (versus exponential separation below factor two), and sharp rank-one bounds I(K) ≤ (d + 1)τ(K) in general and I(K) ≤ (1 + d/(d + 2))τ(K) when c = 0 or Y ⊆ A(C). Beyond d + 2 facet directions, for full-range d-polytopes cut from a unit cube by three normalized slabs we prove the full conjecture when all |a_ij| ≤ 2/3 + η (for an absolute η > 0) or |a_ij| < 1 with any two moduli in the same row summing to at most 1, and prove I(K) ≤ 2ᵈ when all |a_ij| ≤ 8/11 or when in each column the two largest moduli sum to at most 32/25. For full-range, nonempty-interior polytopes over a (d − 1)-cube cut by four moving intervals of constant lengths, the full conjecture holds whenever every coordinate spread is at most the shortest length (with separate weighted spread-sum tests for m ≥ 4 intervals); for m ≥ 2 slabs we obtain I(K) ≤ 2ᵈ when the column sums of absolute values are at most (1 + 1/√ν)² / max(2, m − 1) (ν = min(d, m − 1)), derived from a sharp one-sided rounding theorem with optimal bound (1 + 1/√ν)² on column sums of absolute values. Finally, we prove the full conjecture for every full-range cube section cut by at most three independent linear equations whose nonzero maximal minors share one absolute value (including all totally unimodular matrices with arbitrary real right-hand sides), and hence for every d-polytope with d + 3 facet directions whose normalized height relations have this property, via full-range graph allocation polytopes with at most six vertices, outerplanar underlying graphs, at most five nonintegral totals (or six whose fractional parts are not all equal), or fractional spanning tree packings of weight nine (four when centered). The general conjecture, including for arbitrary polytopes with d + 3 facet directions, remains open.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_hadwiger_illumination_facet_directions/tree/main/lean

Complete formalization for version 2 of the paper: Lean proves all 23 introductory results (Theorems 1.1–1.21 and Corollaries 1.9, 1.22, 1.23, including the stronger open-orthant form of Theorem 1.1) together with three later graph-allocation theorems (Theorems 25.4, 27.2, and 28.2) in 35 comparison statements (35 direct, 0 conditional) using only Lean's three standard axioms, verified against their stated Lean declarations with `lake comparator` and independently checked with `nanoda`. No step of the paper's own argument is assumed, no external literature result is assumed, no custom Lean axiom is declared, and no external computer check is used. The general illumination conjecture beyond the stated cases remains open. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_facet_directions/

## Contents

- `paper/hadwiger_illumination_facet_directions_v2.pdf`: the paper (v2, 71 pages).
- `paper/hadwiger_illumination_facet_directions_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_facet_directions/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_facet_directions/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 18:00:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982046** (`2026-12-28 18:41:45 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_facet_directions/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_facet_directions/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 00:58:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982087** (`2026-12-29 01:12:09 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_facet_directions/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_facet_directions/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (28 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 17:51:55 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 17:51 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_facet_directions/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_facet_directions/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (158 files: lean/) | RFC 3161 (DigiCert): `2026-12-29 15:57:54 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 15:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
