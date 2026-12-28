# Every d-Dimensional Polytope with at Most d+2 Facet Directions Satisfies Hadwiger's (1957) Illumination Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/WGNQP.XFDPW  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25724870  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25724869

## Abstract

Hadwiger's illumination conjecture asks whether the boundary of every $d$-dimensional convex body can be illuminated by at most $2^d$ directions, with equality precisely for parallelotopes. We prove this conjecture, including its equality statement, for every real $d$-polytope with at most $d+2$ facet directions, counting parallel facet hyperplanes once (allowing up to $2d+4$ individual facets, with no symmetry, level, or simplicity assumptions). In suitable coordinates, every nonparallelotope in this class is illuminated by one vector in each of $2^d-1$ open orthants, omitting any cube corner with greatest excess beyond the remaining slabs. Assuming every coordinate attains both endpoints on the section, we also establish the conjecture for cube sections equating positively weighted sums with offsets on disjoint blocks, determine the exact illumination number of a single positively weighted hyperplane section of a cube from its binary vertices and a maximum matching of crossing edges, and show that three-level polytopes in which every facet has a parallel opposite facet split affinely into products of segments and such hyperplane sections under a local simplicity condition. We further prove Hadwiger's bound, with equality precisely when the constraint is the entire block-sum image, for compact convex constraints on positively weighted disjoint block sums (normalized to unit maximum weight per block) inside the block-sum image of the cube whenever the constraint contains a translate of a unit cube. Finally, we study cube sections $K = C \cap A^{-1}(Y)$ cut out by a surjective linear measurement map $A \colon \mathbb{R}^d \to \mathbb{R}^r$ and a compact convex body $Y \subset \mathbb{R}^r$. Whenever $Y$ contains a common translate $`c + Z_B`$ of every column-basis box $`Z_B`$ with $c$ in the image of the open cube, we prove $I(K) \le 2^d$, with equality precisely for axis-parallel boxes, and obtain face-omission savings for one or several missing cube faces under additional image or shifted-box hypotheses. Under doubled basis boxes, $I(K)$ equals the minimum number $\tau(K)$ of cube corners hitting every cube face meeting $K$, yielding an exact matching formula and product multiplicativity in ranks one and two, whereas for every dilation factor from one up to but excluding two the ratio $I(K)/\tau(K)$ can grow exponentially in the rank. In rank one without doubling, $I(K) \le (d+1)\tau(K)$ in general, and $I(K) \le (1 + d/(d+2))\tau(K)$ when $c=0$ or $Y$ lies in the image of the cube, with the first bound sharp in every dimension and the second sharp in every even dimension.

## Contents

- `paper/hadwiger_illumination_facet_directions_v1.pdf`: the paper (v1, 17 pages).
- `paper/hadwiger_illumination_facet_directions_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of Theorems 1.1–1.5 (see [`lean/README.md`](lean/README.md)).
- `LICENSE`: repository license terms.
- `SHA256SUMS`: checksums of the files.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_hadwiger_illumination_facet_directions/tree/main/lean

Partial proof for version 1 of the paper: Lean proves Theorems 1.1–1.5, including the stronger open-orthant form of Theorem 1.1, in nine comparison statements (9 direct, 0 conditional) using only Lean's three standard axioms, verified against their stated Lean declarations with `lake comparator` and independently checked with `nanoda`. No step of the paper's own argument is assumed, no external literature result is assumed, no custom Lean axiom is declared, and no external computer check is used. This proof does not cover Theorems 1.6–1.8, Corollary 1.9, or Theorem 1.10 on general linear measurements of a cube. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_facet_directions/

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 18:00:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982046** (`2026-12-28 18:41:45 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](timestamps/lean_v1/SHA256SUMS.txt) (28 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 17:51:55 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 17:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
