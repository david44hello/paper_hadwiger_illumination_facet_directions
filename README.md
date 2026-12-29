# Every d-Dimensional Polytope with at Most d+2 Facet Directions Satisfies Hadwiger's (1957) Illumination Conjecture

What is in this repository:

- `lean/`: the Lean 4 formalization, claim map, comparator configuration, and verification commands for all 35 comparison statements (see [`lean/README.md`](lean/README.md)).
- `LICENSE`: CC BY-NC-SA 4.0 license text for this package.

This formalization proves all 23 introductory results (Theorems 1.1–1.21 and Corollaries 1.9, 1.22, 1.23, including the stronger open-orthant form of Theorem 1.1) together with three main structural graph-allocation theorems (Theorems 25.4, 27.2, and 28.2) of version 2 of the manuscript *Every $d$-Dimensional Polytope with at Most $d+2$ Facet Directions Satisfies Hadwiger's (1957) Illumination Conjecture* (dated December 29, 2026) in 35 comparison statements, unconditionally from Mathlib `v4.37.1` using only Lean's three standard axioms.

- **Polytopes with at most `d + 2` facet directions and cube sections (Theorems 1.1–1.5, 9 statements):** `theorem_1_1`, `theorem_1_1_stronger`, `theorem_1_2`, `theorem_1_3`, `theorem_1_3_products`, `theorem_1_4_local`, `theorem_1_4_global`, `theorem_1_4_uniform_count`, and `theorem_1_5`.
- **Basis-box carrier bodies (Theorems 1.6–1.10 and Corollary 1.9, 8 statements):** `theorem_1_6`, `theorem_1_7_exact`, `theorem_1_7_sharp`, `theorem_1_8_bounds`, `theorem_1_8_sharp`, `corollary_1_9_count`, `corollary_1_9_products`, and `theorem_1_10`.
- **Three-slab cube bodies (Theorems 1.11–1.12, 2 statements):** `theorem_1_11` and `theorem_1_12`.
- **Moving-interval polytopes (Theorems 1.13–1.15, 3 statements):** `theorem_1_13`, `theorem_1_14`, and `theorem_1_15`.
- **Sharp one-sided rounding and general `m`-slab bodies (Theorems 1.16–1.20, 7 statements):** `theorem_1_16_round_stmt`, `theorem_1_16_sharp_stmt`, `theorem_1_17_general`, `theorem_1_17_explicit`, `theorem_1_18`, `theorem_1_19`, and `theorem_1_20`.
- **Graph allocations, equal-modulus minors, and `d + 3` facet directions (Theorem 1.21, Corollaries 1.22–1.23, and Theorems 25.4, 27.2, 28.2, 6 statements):** `theorem_1_21`, `corollary_1_22`, `corollary_1_23`, `theorem_25_4`, `theorem_27_2`, and `theorem_28_2`.

No external literature results are assumed, no custom Lean axioms are declared, and no external computer checks are used.

Copyright (C) Dave Goel 2026–now. Available under [CC BY-NC-SA 4.0](LICENSE).
