# Lean 4 Formalization (`Handlebody081`)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_handlebody-group-smallest-finite-quotient).

Lean `v4.35.0` formalization of *The smallest non-abelian finite quotient of the handlebody group is $\mathrm{PSL}_g(2)$* (Dave Goel) — proving all **4/4** standalone unconditional algebraic flagship theorems in `RegistrySolution.lean` (compared against `RegistryChallenge.lean` by Palomar Comparator) and all **18/18** numbered paper results in `Handlebody081/Paper/Statements.lean` (with low-genus topological identifications taken from external mathematics, and higher-genus group data, topological properties, and external literature results passed explicitly as named structures in `Handlebody081/Defs/ExternalHypotheses.lean`), with zero custom Lean `axiom` declarations, zero `native_decide`, zero `set_option`/`maxHeartbeats` overrides, and zero proof holes outside `RegistryChallenge.lean`.

## Headline Palomar Registry Targets (`RegistryChallenge.lean`)

1. `Handlebody081Registry.thm_1_5_genus2_fibonacci_psl4` (**Theorems 1.5(2)–(3), 6.2, Proposition 6.3 at `g = 2`, Appendix B**): Elementary genus-2 Fibonacci $\mathrm{PSL}_4(\mathbb{F}_p)$ surjections on `PopescuG2` ($p \equiv 1 \pmod 5$ on the commutator subgroup; $p \equiv 1 \pmod{40}$ on `PopescuG2` with strictly outer order-$2$ algebraic duality $\tau$), proved via a from-scratch $\mathrm{SL}_2(\mathbb{F}_p)$ generation criterion (for primes $p \equiv 1 \pmod 5$, two order-$5$ elements $A, B \in \mathrm{SL}_2(\mathbb{F}_p)$ with noncommuting projective images in $\mathrm{PSL}_2(\mathbb{F}_p)$, no common invariant line in $\mathbb{F}_p^2$, and $\mathrm{tr}(AB^{-1})$ avoiding $\{0, \pm 1\}$ and the roots of $t^2 \pm t - 1 = 0$ generate $\mathrm{SL}_2(\mathbb{F}_p)$).
2. `Handlebody081Registry.thm_1_2_low_genus_minimal_quotients` (**Theorems 1.2(2)–(3) and 2.3**): Universal minimal finite group orders and uniqueness ($S_3$, $D_8/Q_8$, $A_5$), together with realizations and unconditional $Q_8$ exclusion for $g = 1$ ($D_\infty \times \mathbb{Z}/2$) and $g = 2$ (`PopescuG2` and every $\mathbb{Z}/2$-semidirect extension).
3. `Handlebody081Registry.thm_1_4_siegel_and_outf2` (**Theorem 1.4 boundary-homology congruence criterion & Proposition 5.4**): Exact congruence criterion for extending $\mathrm{SL}_g(\mathbb{Z}) \twoheadrightarrow \mathrm{PSL}_g(\mathbb{F}_p)$ to $\mathrm{GL}_g(\mathbb{Z})$ ($g \ge 3$: $g$ odd, $p = 2$, or $2^{v_2(g)+1} \mid p - 1$), together with the $\mathrm{GL}_2(\mathbb{Z})$ $(2,3)$-real simple-quotient obstruction unconditionally excluding $A_6$ and $\mathrm{PSL}_2(7)$.
4. `Handlebody081Registry.thm_1_6_prank_and_lantern_obstructions` (**Theorem 1.6(3) $p$-ranks, Lemma 3.1(3), Lemma 3.3**): Universal $p$-rank bounds $m(\mathrm{PSL}_3(\mathbb{F}_p)) \le 2$, $m(\mathrm{PSU}_3(\mathbb{F}_p)) \le 2$ ($p$ odd), and $m(A_n) \le \lfloor n/2 \rfloor$, abelian/dihedral element centralizers in $\mathrm{PSL}_2(\mathbb{F}_q)$ ($q \ge 4$), and the 7-conjugate lantern codimension-1 odd orthogonal reflection obstruction ($N \ge 8$, $\mathrm{char} \ne 2$).

## How to verify

```bash
lake build
```

Expected output (zero errors, zero warnings):

```text
Build completed successfully (2144 jobs).
```

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the full guided tour and verification commands, [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the paper-to-Lean index, and [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for scope and external-hypothesis transparency.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
