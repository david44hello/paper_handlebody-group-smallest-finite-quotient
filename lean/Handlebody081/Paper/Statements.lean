/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Handlebody081.Defs.ExternalHypotheses
public import Handlebody081.Algebra.SAutPerfection
public import Handlebody081.Algebra.LowGenus
public import Handlebody081.Algebra.CentralizerEngine
public import Handlebody081.Algebra.PRanks
public import Handlebody081.Algebra.TwistTorus
public import Handlebody081.Algebra.MinimalityCFSG
public import Handlebody081.Homology.BoundaryHomology
public import Handlebody081.TQFT.Genus2PSL4
public import Handlebody081.TQFT.GeneralGenusTQFT

/-!
# Formal Statements of All 18 Numbered Results

This single-writer statement file records all 18 numbered theorems, propositions, lemmas, and
corollaries of the paper. Every external topological or literature input enters strictly as an
explicit named parameter; zero custom foundational declarations appear anywhere in the project.
-/

@[expose] public section

namespace Handlebody081.Paper

open Handlebody081

/-- **Lemma 2.1** (Transitivity, single-twist normal generation, and perfection):
for every `g ≥ 3` and `b ∈ {false, true}`, `T_{D_1} ∈ [K_{g,b}, K_{g,b}]`,
`Tw(V_g, b) = ⟨⟨T_{D_1}⟩⟩_{K_{g,b}} ≤ [K_{g,b}, K_{g,b}]`, `K_{g,b}` is perfect,
`K_{g,b} = [Mod^+(V_g, b), Mod^+(V_g, b)]`, and `Mod^+(V_g, b) / K_{g,b} ≃* ZMod 2`.
Also includes unconditional perfection of `SAut(F_g)` (`g ≥ 3`). -/
theorem lem_2_1_perfection (g : ℕ) (hg : 3 ≤ g) (b : Bool) (H : HandlebodyDatum g b) :
    commutator (SAutFg g) = ⊤ ∧
    (let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩;
      H.twist (H.cutDisk i0) ∈ commutator H.K ∧
      H.Tw.subgroupOf H.detHom.ker =
        Subgroup.normalClosure ({H.twist (H.cutDisk i0)} : Set H.K) ∧
      H.Tw.subgroupOf H.detHom.ker ≤ commutator H.K) ∧
    commutator H.K = ⊤ ∧
    H.detHom.ker = commutator H.ModPlus ∧
    Nonempty ((H.ModPlus ⧸ H.detHom.ker) ≃* Multiplicative (ZMod 2)) := by
  exact Handlebody081.Algebra.lem_2_1_perfection_proved g hg b H

/-- **Corollary 2.2** (Zero non-abelian soluble quotients and reduction to `K_{g, 0}`):
for `g ≥ 3`, neither `Mod^+(V_g)` nor `Mod^±(V_g)` admits a non-abelian finite solvable
quotient; every non-abelian finite quotient `Q̄` maps `K_{g, 0}` onto a nontrivial perfect
normal subgroup `N` yielding a finite non-abelian simple quotient `S` of `K_{g, 0}` with
`|S| ≤ |N| ≤ |Q̄|` (and equality iff `Q̄ = N = S`); and minimality + twist-triviality on simple
quotients of `K_{g, 0}` propagates to both `Mod^+(V_g)` and `Mod^±(V_g)`. -/
theorem cor_2_2_soluble_reduction (g : ℕ) (hg : 3 ≤ g) (H : HandlebodyDatum g false) :
    (∀ (Q : Type) [Group Q] [Fintype Q], Group.IsSolvable Q →
      (∀ φ : H.ModPlus →* Q, Function.Surjective φ → IsAbelianGroup Q) ∧
      (∀ φ : H.ModPM →* Q, Function.Surjective φ → IsAbelianGroup Q)) ∧
    (∀ (Q : Type) [Group Q] [Fintype Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.ModPlus →* Q, Function.Surjective φ →
        ∃ (S : Type) (_ : Group S) (_ : Fintype S) (_ : IsSimpleGroup S) (ψ : H.K →* S),
          ¬ IsAbelianGroup S ∧ Function.Surjective ψ ∧
          Fintype.card S ≤ Fintype.card Q ∧
          (Fintype.card S = Fintype.card Q →
            Nonempty (Q ≃* S) ∧
            ∀ x : H.K, ∀ y ∈ H.Tw, y = x.1 → ψ x = 1 → φ y = 1)) ∧
    (∀ (Q : Type) [Group Q] [Fintype Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.ModPM →* Q, Function.Surjective φ →
        ∃ (S : Type) (_ : Group S) (_ : Fintype S) (_ : IsSimpleGroup S) (ψ : H.K →* S),
          ¬ IsAbelianGroup S ∧ Function.Surjective ψ ∧
          Fintype.card S ≤ Fintype.card Q ∧
          (Fintype.card S = Fintype.card Q →
            Nonempty (Q ≃* S) ∧
            ∀ x : H.K, ∀ y ∈ H.Tw, y = x.1 → ψ x = 1 →
              φ (SemidirectProduct.inl y) = 1)) := by
  exact Handlebody081.Algebra.cor_2_2_soluble_reduction_proved g hg H

/-- **Theorem 1.1** (Perfection and absence of non-abelian soluble quotients):
for every `g ≥ 3` and `b ∈ {false, true}`, `Tw(V_g, b) = ⟨⟨T_{D_1}⟩⟩_{K_{g,b}} ≤ [K_{g,b}, K_{g,b}]`,
`K_{g,b} = [Mod^+(V_g, b), Mod^+(V_g, b)]` is perfect of index `2`, and neither `Mod^+(V_g)` nor
`Mod^±(V_g)` admits a non-abelian finite solvable quotient. -/
theorem thm_1_1_perfection (g : ℕ) (hg : 3 ≤ g) (b : Bool) (H : HandlebodyDatum g b) :
    (let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩;
      H.Tw.subgroupOf H.detHom.ker =
        Subgroup.normalClosure ({H.twist (H.cutDisk i0)} : Set H.K) ∧
      H.Tw.subgroupOf H.detHom.ker ≤ commutator H.K) ∧
    commutator H.K = ⊤ ∧
    H.detHom.ker = commutator H.ModPlus ∧
    Nonempty ((H.ModPlus ⧸ H.detHom.ker) ≃* Multiplicative (ZMod 2)) ∧
    (∀ (Q : Type) [Group Q] [Fintype Q], Group.IsSolvable Q →
      (∀ φ : H.ModPlus →* Q, Function.Surjective φ → IsAbelianGroup Q) ∧
      (∀ φ : H.ModPM →* Q, Function.Surjective φ → IsAbelianGroup Q)) := by
  exact Handlebody081.Algebra.thm_1_1_perfection_proved g hg b H

/-- **Theorem 2.3** (Exact smallest finite quotients for `g = 1` and `g = 2`):
universal minimal orders and uniqueness of `S_3` (`6`), `D_8`/`Q_8` (`8`), and `A_5` (`60`),
together with exact classification for `g = 1` (`ℤ × ℤ/2`, `D_∞ × ℤ/2`) and `g = 2`
(`PopescuG2` and every reflection extension `PopescuG2 ⋊ ℤ/2`, including unconditional `Q_8`
exclusion). -/
theorem thm_2_3_low_genus :
    (∀ (Q : Type) [Group Q] [Fintype Q],
      (¬ IsAbelianGroup Q →
        6 ≤ Fintype.card Q ∧
        (Fintype.card Q = 6 → Nonempty (Q ≃* Equiv.Perm (Fin 3)))) ∧
      (Group.IsNilpotent Q → ¬ IsAbelianGroup Q →
        8 ≤ Fintype.card Q ∧
        (Fintype.card Q = 8 →
          Nonempty (Q ≃* DihedralGroup 4) ∨ Nonempty (Q ≃* QuaternionGroup 2))) ∧
      (¬ Group.IsSolvable Q →
        60 ≤ Fintype.card Q ∧
        (Fintype.card Q = 60 → Nonempty (Q ≃* alternatingGroup (Fin 5))))) ∧
    (IsAbelianGroup (Multiplicative ℤ × Multiplicative (ZMod 2)) ∧
      Group.IsSolvable (DihedralGroup 0 × Multiplicative (ZMod 2)) ∧
      (∃ φ : DihedralGroup 0 × Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3),
        Function.Surjective φ) ∧
      (∃ φ : DihedralGroup 0 × Multiplicative (ZMod 2) →* DihedralGroup 4,
        Function.Surjective φ) ∧
      (∀ φ : DihedralGroup 0 × Multiplicative (ZMod 2) →* QuaternionGroup 2,
        ¬ Function.Surjective φ)) ∧
    ((∃ φ : PopescuG2 →* Equiv.Perm (Fin 3), Function.Surjective φ) ∧
      (∃ φ : PopescuG2 →* DihedralGroup 4, Function.Surjective φ) ∧
      (∃ φ : PopescuG2 →* alternatingGroup (Fin 5), Function.Surjective φ) ∧
      (∀ φ : PopescuG2 →* QuaternionGroup 2, ¬ Function.Surjective φ) ∧
      (∀ (α : Multiplicative (ZMod 2) →* MulAut PopescuG2)
        (φ : PopescuG2 ⋊[α] Multiplicative (ZMod 2) →* QuaternionGroup 2),
        ¬ Function.Surjective φ)) := by
  exact Handlebody081.Algebra.thm_2_3_low_genus_proved

/-- **Lemma 3.1** (Lantern distinctness, `3g - 3` commuting conjugates, non-abelian/non-dihedral
centralizer + `PSL_2(𝔽_q)` exclusion, and self-closed inductive centralizer for `g ≥ 4`). -/
theorem lem_3_1_centralizer_engine (T : HandlebodyTower) :
    (∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
      ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.K →* Q, Function.Surjective φ → φ (H.twist (H.cutDisk i0)) ≠ 1 →
        -- (1) Lantern distinctness
        (∀ D D' : H.Disk, H.ConnPair D D' → φ (H.twist D) ≠ φ (H.twist D')) ∧
        -- (2) `3g - 3` pairwise distinct commuting conjugates in `C_Q(x_1)`
        (∃ A : Subgroup (Subgroup.centralizer ({φ (H.twist (H.cutDisk i0))} : Set Q)),
          IsAbelianGroup A ∧
          3 * g - 3 ≤ Nat.card { a : A // IsConj (φ (H.twist (H.cutDisk i0))) a.1.1 }) ∧
        -- (3) `C_Q(x_1)` is neither abelian nor dihedral
        ¬ IsAbelianOrDihedral (Subgroup.centralizer ({φ (H.twist (H.cutDisk i0))} : Set Q))) ∧
    -- (3b) Unconditional `PSL_2(𝔽_q)` centralizer obstruction (`q ≥ 4`)
    (∀ (K : Type) [Field K] [Fintype K], 4 ≤ Fintype.card K →
      ∀ x : PSL 2 K, x ≠ 1 →
        IsAbelianOrDihedral (Subgroup.centralizer ({x} : Set (PSL 2 K)))) ∧
    -- (4) Self-closed inductive centralizer for `g ≥ 4`
    (∀ g (hg : 4 ≤ g) (b : Bool),
      let H := T.datum g (Nat.le_of_succ_le hg) b
      let Hprev := T.datum (g - 1) (Nat.le_sub_one_of_lt hg) true
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_of_succ_le hg)⟩
      ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.K →* Q, Function.Surjective φ →
      let x1 := φ (H.twist (H.cutDisk i0))
      x1 ≠ 1 →
      ∀ y : Q, y ∈ Subgroup.zpowers x1 → y ≠ 1 →
        ∃ (S : Type) (_ : Group S) (_ : Fintype S) (_ : IsSimpleGroup S)
          (ψ : Hprev.K →* S),
          ¬ IsAbelianGroup S ∧ Function.Surjective ψ ∧
          HasSimpleCompFactorAbove (Subgroup.centralizer ({x1} : Set Q)) S ∧
          HasSimpleCompFactorAbove (Subgroup.centralizer ({y} : Set Q)) S ∧
          2 * Fintype.card S ≤ Nat.card (Subgroup.centralizer ({x1} : Set Q)) ∧
          2 * Fintype.card S ≤ Nat.card (Subgroup.centralizer ({y} : Set Q))) := by
  exact Handlebody081.Algebra.lem_3_1_centralizer_engine_proved T

/-- **Theorem 1.3** (Minimal permutation degree `M_b(g)`):
exact `M_b(3) = 7`, `M_b(4) = 8`, twist-nontrivial doubling `|Ω| ≥ 2 M_1(g - 1)` for `g ≥ 4`,
and `M_b(g) ≥ b(g)` and `M_b(g) ≥ 2^⌊(g - 1)/2⌋` for all `g ≥ 3`. -/
theorem thm_1_3_perm_deg (T : HandlebodyTower) (hBKP : BKP2019Input T) :
    (∀ b : Bool,
      minPermDeg (T.datum 3 (Nat.le_refl 3) b).K = 7 ∧
      minPermDeg (T.datum 4 (Nat.le_succ 3) b).K = 8) ∧
    (∀ g (hg : 4 ≤ g) (b : Bool),
      let H := T.datum g (Nat.le_of_succ_le hg) b
      let Hprev := T.datum (g - 1) (Nat.le_sub_one_of_lt hg) true
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_of_succ_le hg)⟩
      ∀ (n : ℕ) (φ : H.K →* Equiv.Perm (Fin n)),
        φ (H.twist (H.cutDisk i0)) ≠ 1 →
        2 * minPermDeg Hprev.K ≤ n) ∧
    (∀ g (hg : 3 ≤ g) (b : Bool),
      bBound g ≤ minPermDeg (T.datum g hg b).K ∧
      2 ^ ((g - 1) / 2) ≤ minPermDeg (T.datum g hg b).K) := by
  exact Handlebody081.Algebra.thm_1_3_perm_deg_proved T hBKP

/-- **Lemma 3.3** (Lantern codimension-1 obstruction for odd orthogonal reflections):
over any field `F` with `(2 : F) ≠ 0` and any `N ≥ 8`, no seven mutually conjugate involutions
with 1-dimensional `(+1)`-eigenspace can satisfy the lantern relation in `GL_N(F)`. -/
theorem lem_3_3_codim1_kill (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (N : ℕ) (hN : 8 ≤ N)
    (x1 xa xb xc xd xx xy xz : Matrix.GeneralLinearGroup (Fin N) F)
    (hinv : x1 * x1 = 1)
    (hdim : Module.finrank F (LinearMap.ker (Matrix.toLin' (x1.1 - 1))) = 1)
    (ha : IsConj x1 xa) (hb : IsConj x1 xb) (hc : IsConj x1 xc) (hd : IsConj x1 xd)
    (hx : IsConj x1 xx) (hy : IsConj x1 xy) (hz : IsConj x1 xz) :
    xa * xb * xc * xd ≠ xx * xy * xz := by
  exact Handlebody081.Algebra.lem_3_3_codim1_kill_proved F h2 N hN x1 xa xb xc xd xx xy xz
    hinv hdim ha hb hc hd hx hy hz

/-- **Theorem 4.1** (Unique minimality of `PSL_g(2)` for simple quotients of `K_{g, b}`, `g ≥ 3`),
including uniqueness up to `Aut(PSL_g(2))`. -/
theorem thm_4_1_main_minimality (T : HandlebodyTower)
    (hBKP : BKP2019Input T) (hCFSG : CFSGMinimalityInput) :
    (∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
      ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.K →* Q, Function.Surjective φ → Fintype.card Q ≤ pslOrder g 2 →
        φ (H.twist (H.cutDisk i0)) = 1 ∧
        Fintype.card Q = pslOrder g 2 ∧
        Nonempty (Q ≃* PSL g (ZMod 2))) ∧
    (∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      ∀ φ₁ φ₂ : H.K →* PSL g (ZMod 2),
        Function.Surjective φ₁ → Function.Surjective φ₂ →
        ∃ α : MulAut (PSL g (ZMod 2)), ∀ x, φ₂ x = α (φ₁ x)) := by
  exact Handlebody081.Algebra.thm_4_1_main_minimality_proved T hBKP hCFSG

/-- **Theorem 1.2** (Complete resolution of Problem 24, Part 1):
formalizes Part (1) (`g ≥ 3`: unique minimality of `PSL_g(2)` for `K_{g,b}`, `Mod^+(V_g)`, and
`Mod^±(V_g)`, killing `Tw(V_g)` and planar reflection and factoring uniquely up to
`Aut(PSL_g(2))`); Parts (2)–(3) (`g = 1, 2`) are formalized unconditionally in
`thm_2_3_low_genus`. -/
theorem thm_1_2_part1 (T : HandlebodyTower)
    (hBKP : BKP2019Input T) (hCFSG : CFSGMinimalityInput) :
    (∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      ∀ (Q : Type) [Group Q] [Fintype Q], 1 < Fintype.card Q →
      ∀ φ : H.K →* Q, Function.Surjective φ →
        pslOrder g 2 ≤ Fintype.card Q ∧
        (Fintype.card Q = pslOrder g 2 →
          Nonempty (Q ≃* PSL g (ZMod 2)) ∧
          ∀ t ∈ H.Tw.subgroupOf H.detHom.ker, φ t = 1)) ∧
    (∀ g (hg : 3 ≤ g),
      let H := T.datum g hg false
      ∀ (Q : Type) [Group Q] [Fintype Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.ModPlus →* Q, Function.Surjective φ →
        pslOrder g 2 ≤ Fintype.card Q ∧
        (Fintype.card Q = pslOrder g 2 →
          Nonempty (Q ≃* PSL g (ZMod 2)) ∧
          ∀ t ∈ H.Tw, φ t = 1)) ∧
    (∀ g (hg : 3 ≤ g),
      let H := T.datum g hg false
      ∀ (Q : Type) [Group Q] [Fintype Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.ModPM →* Q, Function.Surjective φ →
        pslOrder g 2 ≤ Fintype.card Q ∧
        (Fintype.card Q = pslOrder g 2 →
          Nonempty (Q ≃* PSL g (ZMod 2)) ∧
          (∀ t ∈ H.Tw, φ (SemidirectProduct.inl t) = 1) ∧
          φ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = 1)) ∧
    (∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      ∀ φ₁ φ₂ : H.K →* PSL g (ZMod 2),
        Function.Surjective φ₁ → Function.Surjective φ₂ →
        ∃ α : MulAut (PSL g (ZMod 2)), ∀ x, φ₂ x = α (φ₁ x)) ∧
    (∀ g (hg : 3 ≤ g),
      let H := T.datum g hg false
      (∀ φ₁ φ₂ : H.ModPlus →* PSL g (ZMod 2),
        Function.Surjective φ₁ → Function.Surjective φ₂ →
        ∃ α : MulAut (PSL g (ZMod 2)), ∀ x, φ₂ x = α (φ₁ x)) ∧
      (∀ φ₁ φ₂ : H.ModPM →* PSL g (ZMod 2),
        Function.Surjective φ₁ → Function.Surjective φ₂ →
        ∃ α : MulAut (PSL g (ZMod 2)), ∀ x, φ₂ x = α (φ₁ x))) := by
  exact Handlebody081.Algebra.thm_1_2_part1_proved T hBKP hCFSG

/-- **Lemma 5.1** (Index-2 extension criterion):
for an index-2 subgroup `K ≤ G` (`G = K ⊔ K r`, `r² ∈ K`) and a finite non-abelian simple group
`Q`, a surjection `φ₀ : K ↠ Q` extends to `G ↠ Q` iff its kernel is `r`-invariant and the
induced conjugation automorphism on `Q` is inner. -/
theorem lem_5_1_index2_ext {G Q : Type} [Group G] [Group Q] [Fintype Q] [IsSimpleGroup Q]
    (hQ : ¬ IsAbelianGroup Q) (K : Subgroup G) (r : G)
    (hr : r ∉ K) (hr2 : r * r ∈ K) (hcov : ∀ x : G, x ∈ K ∨ x * r⁻¹ ∈ K)
    (hKnorm : ∀ k ∈ K, r * k * r⁻¹ ∈ K)
    (φ₀ : K →* Q) (hsurj : Function.Surjective φ₀) :
    (∃ φ : G →* Q, ∀ k : K, φ k.1 = φ₀ k) ↔
    (∃ u : Q, ∀ k : K, φ₀ ⟨r * k.1 * r⁻¹, hKnorm k.1 k.2⟩ = u * φ₀ k * u⁻¹) := by
  exact Handlebody081.Homology.proof_lem_5_1_index2_ext hQ K r hr hr2 hcov hKnorm φ₀ hsurj

/-- **Proposition 5.2** (Characteristic handlebody covers yield no twist-nontrivial simple
quotients): any surjection from a subgroup `G ≤ N_P(D)/D` (with `U ◁ P` abelian torsion-free and
`D ≤ P` finite) onto a finite non-abelian simple group `Q` kills the image of `U ∩ N_P(D)`. -/
theorem prop_5_2_char_cover (P Q : Type) [Group P] [Group Q] [Fintype Q] [IsSimpleGroup Q]
    (hQ : ¬ IsAbelianGroup Q) (U D : Subgroup P) [U.Normal] [Finite D]
    (hUab : ∀ u ∈ U, ∀ v ∈ U, u * v = v * u)
    (hUtf : ∀ u ∈ U, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1) :
    letI : (D.subgroupOf (Subgroup.normalizer (D : Set P))).Normal := D.normal_in_normalizer
    ∀ (G : Subgroup (Subgroup.normalizer (D : Set P) ⧸
        D.subgroupOf (Subgroup.normalizer (D : Set P))))
      (φ : G →* Q), Function.Surjective φ →
      ∀ (x : G) (u : Subgroup.normalizer (D : Set P)),
        u.1 ∈ U → QuotientGroup.mk u = x.1 → φ x = 1 := by
  exact Handlebody081.Homology.proof_prop_5_2_char_cover P Q hQ U D hUab hUtf

/-- **Proposition 5.4** (Exact `Out(F_2) ≅ GL_2(ℤ)` simple-quotient obstruction):
every finite non-abelian simple quotient of `GL_2(ℤ)` admits a `(2,3)`-generating pair `(x, y)`
with `xy` conjugate to `(xy)⁻¹`; unconditionally excludes `A_6` and `PSL_2(7)`, and excludes any
non-`(2,3)`-generated simple group (`PSp_4(3), PSU_3(3), M_11, PSp_4(2^k)`). -/
theorem prop_5_4_outf2 :
    (∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* Q, Function.Surjective φ →
        ∃ x y u : Q,
          x ^ 2 = 1 ∧ y ^ 3 = 1 ∧
          Subgroup.closure ({x, y} : Set Q) = ⊤ ∧
          u * (x * y) * u⁻¹ = (x * y)⁻¹) ∧
    (∀ φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* alternatingGroup (Fin 6),
      ¬ Function.Surjective φ) ∧
    (∀ φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* PSL 2 (ZMod 7),
      ¬ Function.Surjective φ) ∧
    (∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      Non23Generated Q →
      ∀ φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* Q, ¬ Function.Surjective φ) := by
  exact Handlebody081.Homology.proof_prop_5_4_outf2

/-- **Theorem 1.4** (Boundary-homology finite simple quotients, `g ≥ 3`):
given `BMS1967Input`, a finite non-abelian simple group `Q` is a quotient of `SL_g(ℤ)` iff
`Q ≃* PSL_g(𝔽_p)` for some prime `p`, and extends to `GL_g(ℤ)` (equivalently the Siegel
parabolic `Sym_g(ℤ) ⋊ GL_g(ℤ)` and its reflection extension) iff `g` is odd, `p = 2`, or
`2^(v_2(g)+1) ∣ (p - 1)`. -/
theorem thm_1_4_hom (hBMS : BMS1967Input) (g : ℕ) (hg : 3 ≤ g) :
    (∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ((∃ φ : Matrix.SpecialLinearGroup (Fin g) ℤ →* Q, Function.Surjective φ) ↔
        ∃ p : ℕ, Nat.Prime p ∧ Nonempty (Q ≃* PSL g (ZMod p)))) ∧
    (∀ p : ℕ, Nat.Prime p →
      ((∃ Φ : Matrix.GeneralLinearGroup (Fin g) ℤ →* PSL g (ZMod p),
          Φ.comp (slToGL g) = slReductionPSL g p) ↔
        (Odd g ∨ p = 2 ∨ 2 ^ (padicValNat 2 g + 1) ∣ p - 1))) ∧
    (∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ((∃ φ : Matrix.GeneralLinearGroup (Fin g) ℤ →* Q, Function.Surjective φ) ↔
        ∃ p : ℕ, Nat.Prime p ∧
          (Odd g ∨ p = 2 ∨ 2 ^ (padicValNat 2 g + 1) ∣ p - 1) ∧
          Nonempty (Q ≃* PSL g (ZMod p)))) := by
  exact Handlebody081.Homology.proof_thm_1_4_hom hBMS g hg

/-- **Theorem 6.2** (Elementary genus-2 Fibonacci theorem — 100% unconditional on `PopescuG2`):
for every prime `p ≡ 1 (mod 5)`, `[PopescuG2, PopescuG2]` surjects onto `PSL_4(𝔽_p)` via
`SL_4(𝔽_p)` with meridian twist `a_1` non-scalar; for every prime `p ≡ 1 (mod 40)`, `PopescuG2`
itself surjects twist-nontrivially onto `PSL_4(𝔽_p)`. -/
theorem thm_6_2_tqft_g2 :
    (∀ p : ℕ, Nat.Prime p → p % 5 = 1 →
      ∃ φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p),
        ¬ IsScalarMat (φ (popescuGen .a1)).1 ∧
        ∀ M : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
          ∃ g ∈ commutator PopescuG2, (φ g).1 = M.1) ∧
    (∀ p : ℕ, Nat.Prime p → p % 40 = 1 →
      ∃ ψ : PopescuG2 →* PSL 4 (ZMod p),
        Function.Surjective ψ ∧ ψ (popescuGen .a1) ≠ 1) := by
  exact Handlebody081.TQFT.proof_thm_6_2_tqft_g2

/-- **Proposition 6.3** (Extended `Mod^±(V_g)` via purely algebraic duality):
unconditional at `g = 2` for every prime `p ≡ 1 (mod 40)` (`PSL_4(𝔽_p)` with strictly outer
order-2 duality `X ↦ H⁻¹ (X⁻¹)ᵀ H`), and for `g ≥ 3` via `TQFTGeneralInput`. -/
theorem prop_6_3_tqft_duality (T : HandlebodyTower) (hTQFT : TQFTGeneralInput T) :
    (∀ p : ℕ, Nat.Prime p → p % 40 = 1 →
      ∃ (ψ : PopescuG2 →* PSL 4 (ZMod p))
        (τ : MulAut (PSL 4 (ZMod p)))
        (H : Matrix.GeneralLinearGroup (Fin 4) (ZMod p)),
        Function.Surjective ψ ∧ ψ (popescuGen .a1) ≠ 1 ∧
        τ * τ = 1 ∧ IsOuterAut τ ∧
        (∀ g : PopescuGen, τ (ψ (popescuGen g)) = (ψ (popescuGen g))⁻¹) ∧
        (∀ M N : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
          N.1 = H.1⁻¹ * M.1⁻¹.transpose * H.1 →
          τ (toPSL 4 (ZMod p) M) = toPSL 4 (ZMod p) N)) ∧
    (∀ g (hg : 3 ≤ g) (B : ℕ),
      let H := T.datum g hg false
      ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (_ : IsSimpleGroup Q)
        (τ : MulAut Q) (α : Multiplicative (ZMod 2) →* MulAut Q)
        (Φ : H.ModPM →* Q ⋊[α] Multiplicative (ZMod 2)),
        B < Fintype.card Q ∧ ¬ IsAbelianGroup Q ∧
        τ * τ = 1 ∧ IsOuterAut τ ∧
        Function.Surjective Φ ∧
        ∃ t ∈ H.Tw, Φ (SemidirectProduct.inl t) ≠ 1) := by
  exact Handlebody081.TQFT.proof_prop_6_3_tqft_duality T hTQFT

/-- **Theorem 6.1** (Twist-nontrivial simple quotients of Lie type for all `g ≥ 2`):
combines the unconditional combinatorial Verlinde/non-self-duality bounds (`D_g`,
`4 D_{g-1} - D_g - 1 > 0` for all `g ≥ 2`), the unconditional genus-2 `PSL_4(𝔽_p)` family for all
`p ≡ 1 (mod 40)`, and the `g ≥ 3` Fibonacci TQFT family via `TQFTGeneralInput`. -/
theorem thm_6_1_tqft_master (T : HandlebodyTower) (hTQFT : TQFTGeneralInput T) :
    (∀ g : ℕ, 2 ≤ g → 0 < 4 * verlindeDim (g - 1) - verlindeDim g - 1) ∧
    (∀ p : ℕ, Nat.Prime p → p % 40 = 1 →
      ∃ ψ : PopescuG2 →* PSL 4 (ZMod p),
        Function.Surjective ψ ∧ ψ (popescuGen .a1) ≠ 1) ∧
    (∀ g (hg : 3 ≤ g) (B : ℕ),
      let H := T.datum g hg false
      ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (_ : IsSimpleGroup Q)
        (φ : H.ModPlus →* Q),
        B < Fintype.card Q ∧ ¬ IsAbelianGroup Q ∧
        Function.Surjective φ ∧
        (∃ t ∈ H.Tw, φ t ≠ 1) ∧
        (∀ q : Q, ∃ t ∈ H.Tw, φ t = q)) := by
  exact Handlebody081.TQFT.proof_thm_6_1_tqft_master T hTQFT

/-- **Theorem 1.5** (Infinitely many twist-nontrivial simple quotients, `g ≥ 2`):
headline synthesis of Theorems 6.1, 6.2, and Proposition 6.3. -/
theorem thm_1_5_tqft (T : HandlebodyTower) (hTQFT : TQFTGeneralInput T) :
    (∀ g : ℕ, 2 ≤ g → 0 < 4 * verlindeDim (g - 1) - verlindeDim g - 1) ∧
    (∀ p : ℕ, Nat.Prime p → p % 5 = 1 →
      ∃ φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p),
        ¬ IsScalarMat (φ (popescuGen .a1)).1 ∧
        ∀ M : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
          ∃ g ∈ commutator PopescuG2, (φ g).1 = M.1) ∧
    (∀ p : ℕ, Nat.Prime p → p % 40 = 1 →
      ∃ (ψ : PopescuG2 →* PSL 4 (ZMod p)) (τ : MulAut (PSL 4 (ZMod p))),
        Function.Surjective ψ ∧ ψ (popescuGen .a1) ≠ 1 ∧ τ * τ = 1 ∧ IsOuterAut τ) ∧
    (∀ g (hg : 3 ≤ g) (B : ℕ),
      let H := T.datum g hg false
      ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (_ : IsSimpleGroup Q)
        (φ : H.ModPlus →* Q),
        B < Fintype.card Q ∧ ¬ IsAbelianGroup Q ∧
        Function.Surjective φ ∧ (∃ t ∈ H.Tw, φ t ≠ 1) ∧ (∀ q : Q, ∃ t ∈ H.Tw, φ t = q)) := by
  exact Handlebody081.TQFT.proof_thm_1_5_tqft T hTQFT

/-- **Theorem 1.6** (Universal twist-torus and `p`-rank obstructions, `g ≥ 3`):
(1) `⟨x_1, ..., x_g⟩ ≃* (ℤ/mℤ)^g` forcing an elementary abelian `r`-subgroup of order `r^g`
(`m(Q) ≥ g`);
(2) `3g - 3` commuting conjugates in `C_Q(x_1)` and `C_Q(x_1)` neither abelian nor dihedral;
(3) unconditional `p`-rank bounds `m(PSL_3(𝔽_p)) ≤ 2`, `m(PSU_3(𝔽_p)) ≤ 2` (`p` odd),
`m(A_n) ≤ ⌊n/2⌋`, excluding `PSL_2(𝔽_q)` (`q ≥ 4`), `PSL_3(𝔽_p)`, `PSU_3(𝔽_p)` (`p` odd),
`A_n` (`n < 2g`), and any simple group with `m(Q) < g`. -/
theorem thm_1_6_obstructions :
    (∀ g (hg : 3 ≤ g) (b : Bool) (H : HandlebodyDatum g b)
      (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.K →* Q, Function.Surjective φ →
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
      let x1 := φ (H.twist (H.cutDisk i0))
      x1 ≠ 1 →
        let m := orderOf x1
        2 ≤ m ∧
        -- (1) Full rank-`g` twist torus `(ℤ/mℤ)^g` and elementary abelian `r`-subgroup of size `r^g`
        (∃ (f : (Fin g → Multiplicative (ZMod m)) →* Q),
          Function.Injective f ∧
          ∀ i : Fin g, f (Pi.mulSingle i (Multiplicative.ofAdd 1)) = φ (H.twist (H.cutDisk i))) ∧
        (∃ (r : ℕ) (E : Subgroup Q), Nat.Prime r ∧ IsElemAbelian r E ∧ Nat.card E = r ^ g) ∧
        -- (2) `3g - 3` commuting conjugates and non-abelian/non-dihedral centralizer
        (∃ A : Subgroup (Subgroup.centralizer ({x1} : Set Q)),
          IsAbelianGroup A ∧
          3 * g - 3 ≤ Nat.card { a : A // IsConj x1 a.1.1 }) ∧
        ¬ IsAbelianOrDihedral (Subgroup.centralizer ({x1} : Set Q))) ∧
    -- (3a) Unconditional `p`-rank bounds for `PSL_3(𝔽_p)`, `PSU_3(𝔽_p)` (`p` odd), `A_n`
    (∀ p r : ℕ, Nat.Prime p → Nat.Prime r →
      ∀ E : Subgroup (PSL 3 (ZMod p)), IsElemAbelian r E → Nat.card E ≤ r ^ 2) ∧
    (∀ (p r : ℕ) (K : Type) [Field K] [Fintype K],
      Nat.Prime p → Odd p → Fintype.card K = p ^ 2 → Nat.Prime r →
      ∀ E : Subgroup (PSL 3 K),
        (∀ x ∈ E, ∃ A : Matrix.SpecialLinearGroup (Fin 3) K,
          toPSL 3 K A = x ∧ IsUnitaryJ3 p A) →
        IsElemAbelian r E → Nat.card E ≤ r ^ 2) ∧
    (∀ n r : ℕ, Nat.Prime r →
      ∀ E : Subgroup (alternatingGroup (Fin n)), IsElemAbelian r E → Nat.card E ≤ r ^ (n / 2)) ∧
    -- (3b) Direct twist-nontrivial exclusion corollaries (`g ≥ 3`)
    (∀ g (hg : 3 ≤ g) (b : Bool) (H : HandlebodyDatum g b),
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
      -- General `m(Q) < g` exclusion
      (∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
        (∀ (r : ℕ) (E : Subgroup Q), Nat.Prime r → IsElemAbelian r E → Nat.card E < r ^ g) →
        ∀ φ : H.K →* Q, Function.Surjective φ → φ (H.twist (H.cutDisk i0)) = 1) ∧
      -- `PSL_2(𝔽_q)` (`q ≥ 4`) exclusion
      (∀ (K : Type) [Field K] [Fintype K], 4 ≤ Fintype.card K →
        ∀ [IsSimpleGroup (PSL 2 K)], ¬ IsAbelianGroup (PSL 2 K) →
        ∀ φ : H.K →* PSL 2 K, Function.Surjective φ → φ (H.twist (H.cutDisk i0)) = 1) ∧
      -- `PSL_3(𝔽_p)` exclusion
      (∀ p : ℕ, Nat.Prime p →
        ∀ [IsSimpleGroup (PSL 3 (ZMod p))], ¬ IsAbelianGroup (PSL 3 (ZMod p)) →
        ∀ φ : H.K →* PSL 3 (ZMod p), Function.Surjective φ → φ (H.twist (H.cutDisk i0)) = 1) ∧
      -- `A_n` (`n < 2g`) exclusion
      (∀ n : ℕ, n < 2 * g →
        ∀ [IsSimpleGroup (alternatingGroup (Fin n))], ¬ IsAbelianGroup (alternatingGroup (Fin n)) →
        ∀ φ : H.K →* alternatingGroup (Fin n), Function.Surjective φ →
          φ (H.twist (H.cutDisk i0)) = 1)) := by
  exact Handlebody081.Algebra.thm_1_6_obstructions_proved

end Handlebody081.Paper

end
