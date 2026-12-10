# What to Read (`Handlebody081`)

A concise reader's guide to the Lean `v4.35.0` formalization of *The smallest non-abelian finite quotient of the handlebody group is $\mathrm{PSL}_g(2)$* (`v1.00`, Dave Goel).

## 1. Start Here: Frozen Statements & Comparator Interfaces

| File | Role |
|---|---|
| [`RegistryChallenge.lean`](RegistryChallenge.lean) | Standalone Mathlib-only 3-theorem Comparator challenge (zero library imports, `3` deliberate `sorry` placeholders) |
| [`RegistrySolution.lean`](RegistrySolution.lean) | Complete unconditional proofs matching `RegistryChallenge.lean` verbatim (`0` `sorry`, `0` custom axioms) |
| [`PrintAxioms.lean`](PrintAxioms.lean) | Public `#check` and `#print axioms` verification for the 3 headline registry theorems |
| [`Handlebody081/Paper/Statements.lean`](Handlebody081/Paper/Statements.lean) | All **18/18** numbered paper theorems, propositions, lemmas, and corollaries (`0` `sorry`) |
| [`Handlebody081/Defs/Basic.lean`](Handlebody081/Defs/Basic.lean) | Core algebraic definitions (`PopescuG2`, `PSL`, `toPSL`, `SAutFg`, `minPermDeg`, `bBound`, `verlindeDim`, `IsElemAbelian`, `hermitianJ3`, `IsUnitaryJ3`) |
| [`Handlebody081/Defs/ExternalHypotheses.lean`](Handlebody081/Defs/ExternalHypotheses.lean) | Explicit named hypothesis structures for higher-genus (`g ≥ 3`) group data/topological properties and external literature inputs (zero Lean `axiom` declarations) |
| [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) | Paper-claim to Lean-declaration index with exact TeX line numbers |
| [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv) | Module-by-module proof route index |

## 2. Proof Architecture (`Handlebody081/`)

### Algebraic Core & Minimality (`Handlebody081/Algebra/`)
- [`SAutPerfection.lean`](Handlebody081/Algebra/SAutPerfection.lean) → Unconditional perfection of $\mathrm{SAut}(F_g)$ ($g \ge 3$), Lemma 2.1, Corollary 2.2, and Theorem 1.1.
- [`LowGenus.lean`](Handlebody081/Algebra/LowGenus.lean) → Minimal finite group orders $6, 8, 60$ and uniqueness ($S_3, D_8/Q_8, A_5$), plus exact $g = 1$ and $g = 2$ (`PopescuG2`) realizations and unconditional $Q_8$ exclusion (Theorem 2.3).
- [`CentralizerEngine.lean`](Handlebody081/Algebra/CentralizerEngine.lean) → Lantern distinctness, $3g - 3$ commuting conjugates, non-abelian/non-dihedral centralizer, unconditional $\mathrm{PSL}_2(\mathbb{F}_q)$ centralizer classification, inductive centralizer (Lemma 3.1), codimension-1 odd orthogonal reflection lantern obstruction (Lemma 3.3), and minimal permutation degree doubling & exponential lower bound (Theorem 1.3).
- [`PRanks.lean`](Handlebody081/Algebra/PRanks.lean) → Unconditional $p$-rank bounds $m(\mathrm{PSL}_3(\mathbb{F}_p)) \le 2$, $m(\mathrm{PSU}_3(\mathbb{F}_p)) \le 2$ ($p$ odd), and $m(A_n) \le \lfloor n/2 \rfloor$.
- [`TwistTorus.lean`](Handlebody081/Algebra/TwistTorus.lean) → Exact rank-$g$ twist torus $(\mathbb{Z}/m\mathbb{Z})^g$ and universal exclusion corollaries (Theorem 1.6).
- [`MinimalityCFSG.lean`](Handlebody081/Algebra/MinimalityCFSG.lean) → Inductive unique minimality of $\mathrm{PSL}_g(2)$ across alternating, 26 sporadic, 5 classical, and 10 exceptional families, plus $\mathrm{Aut}(\mathrm{PSL}_g(2))$-uniqueness (Theorems 4.1 and 1.2).

### Boundary Homology & Out(F_2) (`Handlebody081/Homology/`)
- [`BoundaryHomology.lean`](Handlebody081/Homology/BoundaryHomology.lean) → Index-2 extension criterion (Lemma 5.1), characteristic-cover obstruction (Proposition 5.2), $\mathrm{GL}_2(\mathbb{Z})$ $(2,3)$-real obstruction excluding $A_6$ and $\mathrm{PSL}_2(7)$ (Proposition 5.4), and $\mathrm{SL}_g(\mathbb{Z}) \to \mathrm{GL}_g(\mathbb{Z})$ congruence criterion (Theorem 1.4).

### Fibonacci TQFT & Genus-2 Realization (`Handlebody081/TQFT/`)
- [`Zeta5Ring.lean`](Handlebody081/TQFT/Zeta5Ring.lean) → Exact cyclotomic ring $\mathbb{Z}[\zeta_5]$ arithmetic and explicit $4 \times 4$ Popescu generator matrices verifying all 17 relations, determinants in $\mu_{10}$, and Hermitian form preservation.
- [`DicksonPSL2.lean`](Handlebody081/TQFT/DicksonPSL2.lean) → From-scratch proof of the $\mathrm{SL}_2(\mathbb{F}_p)$ generation criterion used in the genus-2 construction (primes $p \equiv 1 \pmod 5$, two order-$5$ elements $A, B \in \mathrm{SL}_2(\mathbb{F}_p)$ with noncommuting projective images in $\mathrm{PSL}_2(\mathbb{F}_p)$, no common invariant line in $\mathbb{F}_p^2$, and $\mathrm{tr}(AB^{-1})$ avoiding $\{0, \pm 1\}$ and the roots of $t^2 \pm t - 1 = 0$).
- [`Genus2PSL4.lean`](Handlebody081/TQFT/Genus2PSL4.lean) → Unconditional genus-2 surjections $[\mathrm{PopescuG2}, \mathrm{PopescuG2}] \twoheadrightarrow \mathrm{PSL}_4(\mathbb{F}_p)$ ($p \equiv 1 \pmod 5$) and $\mathrm{PopescuG2} \twoheadrightarrow \mathrm{PSL}_4(\mathbb{F}_p)$ ($p \equiv 1 \pmod{40}$) with strictly outer order-$2$ algebraic duality (Theorem 6.2 and Proposition 6.3 at $g = 2$).
- [`GeneralGenusTQFT.lean`](Handlebody081/TQFT/GeneralGenusTQFT.lean) → Unconditional Verlinde dimension / non-self-duality bounds $4 D_{g-1} - D_g - 1 > 0$ ($g \ge 2$) and general-genus TQFT synthesis (Theorems 6.1, 1.5, and Proposition 6.3).

## 3. Verification Commands

```bash
lake build                     # builds Handlebody081 + RegistrySolution (0 errors, 0 warnings)
lake env lean PrintAxioms.lean # #check and #print axioms for the 3 headline registry theorems
bash scripts/kernel_replay.sh  # whole-library export replay across 6 checker invocations
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
