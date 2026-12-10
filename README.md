# The Smallest Non-Abelian Finite Quotient of the Handlebody Group Is PSL_g(2) — Lean 4 Formalization

Author: Dave Goel
ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)

Lean `v4.35.0` formalization of *The smallest non-abelian finite quotient of the handlebody group is $\mathrm{PSL}_g(2)$* (Zenodo Concept DOI [10.5281/zenodo.24986594](https://doi.org/10.5281/zenodo.24986594), Hexagon [2612.00846](https://hexagonmath.org/2612.00846)).

## Headline Palomar Registry Targets (`lean/RegistryChallenge.lean`)

Four standalone, pure-Mathlib algebraic theorems proved unconditionally in `lean/Handlebody081/` and `lean/RegistrySolution.lean` from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms and zero external hypotheses:

1. `Handlebody081Registry.thm_1_5_genus2_fibonacci_psl4` (**Theorems 1.5(2)–(3), 6.2, Proposition 6.3 at `g = 2`, Appendix B**): On Popescu's concrete 6-generator, 17-relation presentation `PopescuG2`, the rescaled $\mathbb{Z}[\zeta_5]$ Fibonacci representation yields surjections $[\mathrm{PopescuG2}, \mathrm{PopescuG2}] \twoheadrightarrow \mathrm{PSL}_4(\mathbb{F}_p)$ (via $\mathrm{SL}_4(\mathbb{F}_p)$) with non-scalar meridian twist $a_1$ for every prime $p \equiv 1 \pmod 5$, and twist-nontrivial surjections $\mathrm{PopescuG2} \twoheadrightarrow \mathrm{PSL}_4(\mathbb{F}_p)$ with a strictly outer order-$2$ algebraic duality automorphism $\tau$ ($X \mapsto H^{-1}(X^{-1})^T H$) for every prime $p \equiv 1 \pmod{40}$, proved via a from-scratch $\mathrm{SL}_2(\mathbb{F}_p)$ generation criterion (for primes $p \equiv 1 \pmod 5$, two elements $A, B \in \mathrm{SL}_2(\mathbb{F}_p)$ of order $5$ with noncommuting projective images in $\mathrm{PSL}_2(\mathbb{F}_p)$, no common invariant line in $\mathbb{F}_p^2$, and $\mathrm{tr}(AB^{-1}) \notin \{0, \pm 1\}$ avoiding the roots of $t^2 \pm t - 1 = 0$ generate $\mathrm{SL}_2(\mathbb{F}_p)$).
2. `Handlebody081Registry.thm_1_2_low_genus_minimal_quotients` (**Theorems 1.2(2)–(3) and 2.3**): Universal minimal finite group orders and uniqueness ($S_3$ of order $6$, $D_8/Q_8$ of order $8$, $A_5$ of order $60$), together with realizations and unconditional $Q_8$ exclusion for $g = 1$ ($D_\infty \times \mathbb{Z}/2$) and $g = 2$ (`PopescuG2` and every $\mathbb{Z}/2$-semidirect extension).
3. `Handlebody081Registry.thm_1_4_siegel_and_outf2` (**Theorem 1.4 boundary-homology congruence criterion & Proposition 5.4**): Exact congruence criterion for extending $\mathrm{SL}_g(\mathbb{Z}) \twoheadrightarrow \mathrm{PSL}_g(\mathbb{F}_p)$ to $\mathrm{GL}_g(\mathbb{Z})$ ($g \ge 3$: $g$ odd, $p = 2$, or $2^{v_2(g)+1} \mid p - 1$), together with the $\mathrm{GL}_2(\mathbb{Z})$ $(2,3)$-real simple-quotient obstruction unconditionally excluding $A_6$ and $\mathrm{PSL}_2(7)$.
4. `Handlebody081Registry.thm_1_6_prank_and_lantern_obstructions` (**Theorem 1.6(3) $p$-ranks, Lemma 3.1(3), Lemma 3.3**): Universal $p$-rank bounds $m(\mathrm{PSL}_3(\mathbb{F}_p)) \le 2$, $m(\mathrm{PSU}_3(\mathbb{F}_p)) \le 2$ ($p$ odd), and $m(A_n) \le \lfloor n/2 \rfloor$, abelian/dihedral element centralizers in $\mathrm{PSL}_2(\mathbb{F}_q)$ ($q \ge 4$), and the 7-conjugate lantern codimension-1 odd orthogonal reflection obstruction ($N \ge 8$, $\mathrm{char} \ne 2$).

All **18/18** numbered results of the paper are formalized in the companion library `lean/Handlebody081/Paper/Statements.lean`: the low-genus topological identifications ($\mathrm{Mod}^+(V_1) \cong \mathbb{Z} \times \mathbb{Z}/2$, $\mathrm{Mod}^\pm(V_1) \cong D_\infty \times \mathbb{Z}/2$, $\mathrm{Mod}^+(V_2) \cong \mathrm{PopescuG2}$, and $\mathrm{Mod}^\pm(V_2)$ as a $\mathbb{Z}/2$-semidirect extension of $\mathrm{PopescuG2}$) are taken from external mathematics (the genus-2 proof in `RegistrySolution.lean` equates two Lean copies of the same presentation), while higher-genus ($g \ge 3$) group data, topological properties, and external literature results enter as explicit named Lean hypothesis structures in `lean/Handlebody081/Defs/ExternalHypotheses.lean` (zero custom Lean axioms).

## Quick Start

```bash
cd lean
lake build
lake env lean PrintAxioms.lean
```

See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT_NOTES.md`](lean/AUDIT_NOTES.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
