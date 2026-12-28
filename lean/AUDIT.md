# Kernel axiom audit

Lean reported dependencies for 9 distinct declarations in 9 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SlabsIllumination.Paper.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SlabsIllumination.Paper.theorem_1_1_stronger` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SlabsIllumination.Paper.theorem_1_2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SlabsIllumination.Paper.theorem_1_3` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SlabsIllumination.Paper.theorem_1_3_products` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SlabsIllumination.Paper.theorem_1_4_global` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SlabsIllumination.Paper.theorem_1_4_local` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SlabsIllumination.Paper.theorem_1_4_uniform_count` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SlabsIllumination.Paper.theorem_1_5` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
