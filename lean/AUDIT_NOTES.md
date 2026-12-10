# Audit Notes (`Handlebody081`)

This file records the exact formalization scope, external-hypothesis transparency, and verification summary for the Lean `v4.35.0` formalization of *The smallest non-abelian finite quotient of the handlebody group is $\mathrm{PSL}_g(2)$* (`v1.00`, Dave Goel).

## 1. Zero Custom Axioms & Two-Layer Architecture

Zero custom Lean `axiom` declarations, zero `native_decide`, zero `unsafe`/`extern`/`implemented_by`, zero `set_option`/`maxHeartbeats` overrides, and zero proof holes appear anywhere in `Handlebody081/` or `RegistrySolution.lean`. Every proved theorem depends strictly on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization has two clean layers:

1. **Standalone Unconditional Palomar Registry Flagships (`RegistryChallenge.lean` / `RegistrySolution.lean`, namespace `Handlebody081Registry`):**
   Pure Mathlib statements (zero library imports in `RegistryChallenge.lean`, four deliberate statement-side `sorry` placeholders) proved **100% unconditionally** from Lean's three standard axioms alone:
   - `thm_1_5_genus2_fibonacci_psl4`: On Popescu's concrete 6-generator, 17-relation presentation `PopescuG2`, the rescaled $\mathbb{Z}[\zeta_5]$ Fibonacci representation yields surjections $[\mathrm{PopescuG2}, \mathrm{PopescuG2}] \twoheadrightarrow \mathrm{PSL}_4(\mathbb{F}_p)$ (via $\mathrm{SL}_4(\mathbb{F}_p)$) with non-scalar meridian twist $a_1$ for every prime $p \equiv 1 \pmod 5$, and twist-nontrivial surjections $\mathrm{PopescuG2} \twoheadrightarrow \mathrm{PSL}_4(\mathbb{F}_p)$ with a strictly outer order-$2$ algebraic duality automorphism $\tau$ ($X \mapsto H^{-1}(X^{-1})^T H$) for every prime $p \equiv 1 \pmod{40}$ (including a complete from-scratch proof of Dickson's theorem for $\mathrm{PSL}_2(\mathbb{F}_p)$).
   - `thm_1_2_low_genus_minimal_quotients`: Universal minimal finite group orders and uniqueness ($S_3$ of order $6$, $D_8/Q_8$ of order $8$, $A_5$ of order $60$), together with exact realizations and unconditional $Q_8$ exclusion for $g = 1$ ($D_\infty \times \mathbb{Z}/2$) and $g = 2$ (`PopescuG2` and every semidirect extension $\mathrm{PopescuG2} \rtimes \mathbb{Z}/2$).
   - `thm_1_4_siegel_and_outf2`: Exact boundary-homology congruence criterion for extending $\mathrm{SL}_g(\mathbb{Z}) \twoheadrightarrow \mathrm{PSL}_g(\mathbb{F}_p)$ to $\mathrm{GL}_g(\mathbb{Z})$ ($g \ge 3$: $g$ odd, $p = 2$, or $2^{v_2(g)+1} \mid p - 1$), together with the $\mathrm{GL}_2(\mathbb{Z})$ $(2,3)$-real simple-quotient obstruction unconditionally excluding $A_6$ and $\mathrm{PSL}_2(7)$.
   - `thm_1_6_prank_and_lantern_obstructions`: Universal $p$-rank bounds $m(\mathrm{PSL}_3(\mathbb{F}_p)) \le 2$, $m(\mathrm{PSU}_3(\mathbb{F}_p)) \le 2$ ($p$ odd), and $m(A_n) \le \lfloor n/2 \rfloor$, abelian/dihedral element centralizers in $\mathrm{PSL}_2(\mathbb{F}_q)$ ($q \ge 4$), and the 7-conjugate lantern codimension-1 odd orthogonal reflection obstruction ($N \ge 8$, $\mathrm{char} \ne 2$).

2. **Complete 18/18 Paper Companion Library (`Handlebody081/Paper/Statements.lean`):**
   Formalizes all **18/18** numbered theorems, propositions, lemmas, and corollaries of `v1.00` (Theorems 1.1–1.6, 2.3, 4.1, 6.1, 6.2; Propositions 5.2, 5.4, 6.3; Lemmas 2.1, 3.1, 3.3, 5.1; Corollary 2.2). Results that are unconditional in pure algebra (`thm_2_3_low_genus`, `lem_3_3_codim1_kill`, `lem_5_1_index2_ext`, `prop_5_2_char_cover`, `prop_5_4_outf2`, `thm_6_2_tqft_g2`, plus `SAut(F_g)` perfection, `PSL_2(𝔽_q)` centralizers, the $p$-rank bounds, and the Verlinde/non-self-duality combinatorial bounds) carry zero external hypotheses. Manifold-level 3-topology and classical external literature results enter strictly as explicit named Lean structures in `Handlebody081/Defs/ExternalHypotheses.lean`:
   - `HandlebodyDatum` / `HandlebodyTower`: 3-manifold handlebody mapping class group interface (Luft 1978, Birman exact sequence, lantern relation, cut-system transitivity, inductive subsurface embedding).
   - `BKP2019Input`: Baumeister–Kielak–Pierro (2019) minimal quotient and permutation degree bounds for $\mathrm{SAut}(F_g)$ / $\mathrm{SOut}(F_g)$.
   - `CFSGMinimalityInput`: Classification of finite simple groups dispatch plus published ATLAS/Carter/Liebeck–Seitz centralizer upper bounds for sporadic, classical, and exceptional simple groups.
   - `BMS1967Input`: Bass–Milnor–Serre (1967) congruence subgroup classification of finite simple quotients of $\mathrm{SL}_g(\mathbb{Z})$ ($g \ge 3$).
   - `Non23Generated`: Predicate for non-$(2,3)$-generated simple groups in Proposition 5.4.
   - `TQFTGeneralInput`: General-genus ($g \ge 3$) BHMV Fibonacci $\mathrm{SO}(3)$-TQFT + Vinberg (1971) / Weisfeiler (1984) strong approximation / Chebotarev interface.

`Conjecture 8.1` (`\label{conj:smallest-tw-nontriv}`) is an open conjecture and is recorded as `NOT COUNTED` in `CLAIM_MAP.tsv`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
