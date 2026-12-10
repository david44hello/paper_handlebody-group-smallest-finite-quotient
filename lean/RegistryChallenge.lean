/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Standalone Palomar Registry Challenge — Handlebody Group Minimal Quotients & Obstructions

This file is the statement-side Comparator challenge scaffold (with four deliberate open-proof
placeholders) for the four standalone, unconditional algebraic theorems verified from Lean's
three standard foundations alone:

1. `thm_1_5_genus2_fibonacci_psl4`: On Popescu's concrete 6-generator, 17-relation presentation
   `PopescuG2` of the genus-2 handlebody group, the rescaled Fibonacci representation yields
   surjections `[PopescuG2, PopescuG2] ↠ PSL_4(𝔽_p)` (via `SL_4(𝔽_p)`) with non-scalar meridian
   twist for every prime `p ≡ 1 (mod 5)`, and twist-nontrivial surjections
   `PopescuG2 ↠ PSL_4(𝔽_p)` together with a strictly outer order-2 algebraic duality
   automorphism `τ` (`X ↦ H⁻¹ (X⁻¹)ᵀ H`) for every prime `p ≡ 1 (mod 40)`.
2. `thm_1_2_low_genus_minimal_quotients`: Exact universal minimal finite group orders and
   uniqueness (`S_3` of order `6`, `D_8`/`Q_8` of order `8`, `A_5` of order `60`), together
   with realizations and unconditional `Q_8` exclusion for `g = 1` (`D_∞ × ℤ/2`) and `g = 2`
   (`PopescuG2` and every `ℤ/2`-semidirect extension).
3. `thm_1_4_siegel_and_outf2`: Exact boundary-homology congruence criterion for extending
   `SL_g(ℤ) ↠ PSL_g(𝔽_p)` to `GL_g(ℤ)` (`g ≥ 3`: `g` odd, `p = 2`, or `2^(v_2(g)+1) ∣ p - 1`),
   together with the `GL_2(ℤ)` `(2,3)`-real simple-quotient obstruction (Proposition 5.4)
   unconditionally excluding `A_6` and `PSL_2(7)`.
4. `thm_1_6_prank_and_lantern_obstructions`: Universal `p`-rank bounds `m(PSL_3(𝔽_p)) ≤ 2`,
   `m(PSU_3(𝔽_p)) ≤ 2` (`p` odd), and `m(A_n) ≤ ⌊n/2⌋`, abelian/dihedral element centralizers
   in `PSL_2(𝔽_q)` (`q ≥ 4`), and the 7-conjugate lantern codimension-1 odd orthogonal
   reflection obstruction (Lemma 3.3, `N ≥ 8`, `char ≠ 2`).

## Algebraic Models, Low-Genus External Identifications, and Higher-Genus Hypotheses

* **Genus-2 presentation equivalence in Lean:** `RegistrySolution.lean` transports the genus-2
  proofs via an explicit algebraic isomorphism (`popescuIso`) between two Lean copies of the same
  6-generator, 17-relation presentation: the standalone challenge copy
  `Handlebody081Registry.PopescuG2` and the companion-library copy `Handlebody081.PopescuG2`.
* **Low-genus topological identifications (external mathematics, not machine-checked in Lean):**
  The identifications of the 3-manifold handlebody groups with the algebraic models used here —
  `Mod^+(V_1) ≅ ℤ × ℤ/2` and `Mod^±(V_1) ≅ D_∞ × ℤ/2` for `g = 1`, and `Mod^+(V_2) ≅ PopescuG2`
  (Popescu 2011, Theorem 6) with `Mod^±(V_2)` realized as a semidirect extension `PopescuG2 ⋊ ℤ/2`
  for `g = 2` — are taken from external mathematics rather than proved from homeomorphisms of `V_g`.
* **Higher-genus (`g ≥ 3`) group data and topological properties (assumed as hypotheses):**
  The companion library `Handlebody081/` does not build 3-manifold handlebody groups from
  topology. Instead, its higher-genus results assume an abstract package of group data and
  topological properties via the explicit named Lean structures `HandlebodyDatum g b` and
  `HandlebodyTower` in `Handlebody081/Defs/ExternalHypotheses.lean`: abstract groups `ModPlus`
  and `SQuot`, surjective determinant map `detHom : ModPlus →* ℤ/2`, orientation-reversing
  reflection action `reflAction` preserving `detHom`, normal twist subgroup `Tw ≤ ker(detHom)`
  (containing `[ρ, ModPlus]`) with `ker(detHom)/Tw ≅ SQuot` and a surjection `SAut(F_g) ↠ SQuot`,
  non-separating meridian disks `Disk` and Dehn twists `twist : Disk → ker(detHom)`, conjugation
  transitivity on single disks and connected pairs, the 7-meridian lantern relation, normal
  generation of `Tw` by a single twist (Luft 1978 / Birman exact sequence), a `3g - 3` pants
  decomposition, centralizer swap witness, connectedness of the non-separating meridian graph,
  cut-system swap and replacement symmetries, and (for `g ≥ 4`) the inductive subsurface embedding
  `K_{g-1,1} → C_{K_{g,b}}(T_{D_1})`. External literature deductions (BKP 2019, CFSG centralizer
  bounds, BMS 1967, non-(2,3)-generation, and general-genus BHMV Fibonacci TQFT) likewise enter
  as explicit named hypothesis structures (`BKP2019Input`, `CFSGMinimalityInput`, `BMS1967Input`,
  `Non23Generated`, `TQFTGeneralInput`).
-/

@[expose] public section

namespace Handlebody081Registry

/-- Generators of Popescu's simplified genus-2 handlebody presentation (`a_1, a_2, d, o, t, r`). -/
inductive PopescuGen : Type
  | a1 | a2 | d | o | t | r
  deriving DecidableEq

/-- Free-group generator helper for `PopescuGen`. -/
abbrev fg (g : PopescuGen) : FreeGroup PopescuGen := FreeGroup.of g

/-- Auxiliary word `z = a_1⁻¹ a_2⁻¹ o t o d` in Popescu's presentation. -/
def popescuZWord : FreeGroup PopescuGen :=
  (fg .a1)⁻¹ * (fg .a2)⁻¹ * fg .o * fg .t * fg .o * fg .d

/-- Auxiliary word `e = o z o⁻¹ z` in Popescu's presentation. -/
def popescuEWord : FreeGroup PopescuGen :=
  fg .o * popescuZWord * (fg .o)⁻¹ * popescuZWord

/-- The 17 expanded relations of Popescu's Theorem 6 presentation of `Mod^+(V_2)`. -/
def popescuRelList : List (FreeGroup PopescuGen) :=
  let a1 := fg .a1
  let a2 := fg .a2
  let d := fg .d
  let o := fg .o
  let t := fg .t
  let r := fg .r
  let oto := o * t * o
  let e := popescuEWord
  [ d * oto * (oto * d)⁻¹
  , o * d * o * d * (a1 ^ 2 * a2 ^ 2)⁻¹
  , o ^ 2 * (t⁻¹ * d) * (t⁻¹ * d * o ^ 2)⁻¹
  , a1 * a2 * (a2 * a1)⁻¹
  , a1 * d * (d * a1)⁻¹
  , a2 * d * (d * a2)⁻¹
  , t ^ 2 * (d ^ 2 * (a1 ^ 2)⁻¹ * (a2 ^ 2)⁻¹)⁻¹
  , o * a1 * (a1 * o)⁻¹
  , o * a2 * (a2 * o)⁻¹
  , t * a1 * t⁻¹ * a2⁻¹
  , t * d * (d * t)⁻¹
  , o * t * o * t * (t * o * t * o)⁻¹
  , r ^ 2 * ((d ^ 2)⁻¹ * a1 ^ 2 * (a2 ^ 2)⁻¹)⁻¹
  , r * a2 * r⁻¹ * d⁻¹
  , r * a1 * (a1 * r)⁻¹
  , r * e * (e * r)⁻¹
  , r * t * r * (t * r * t)⁻¹
  ]

/-- Relation set for `PopescuG2`. -/
def popescuRels : Set (FreeGroup PopescuGen) := { w | w ∈ popescuRelList }

/-- Popescu's finitely presented genus-2 handlebody group. -/
abbrev PopescuG2 : Type := PresentedGroup popescuRels

/-- Canonical generator image in `PopescuG2`. -/
def popescuGen (g : PopescuGen) : PopescuG2 := PresentedGroup.of g

/-- Projective special linear group `PSL_n(R) = SL_n(R) / Z(SL_n(R))`. -/
abbrev PSL (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  Matrix.SpecialLinearGroup (Fin n) R ⧸ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) R)

/-- Canonical projection `SL_n(R) →* PSL_n(R)`. -/
abbrev toPSL (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin n) R →* PSL n R :=
  QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) R))

/-- Predicate that a square matrix is a scalar multiple of the identity. -/
def IsScalarMat {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ c : R, M = Matrix.scalar (Fin n) c

/-- Predicate that a group automorphism is strictly outer (not inner conjugation). -/
def IsOuterAut {G : Type*} [Group G] (τ : MulAut G) : Prop :=
  ∀ g : G, τ ≠ MulAut.conj g

/-- Predicate that a group is abelian. -/
def IsAbelianGroup (G : Type*) [Group G] : Prop :=
  ∀ x y : G, x * y = y * x

/-- Predicate that a group is isomorphic to some finite dihedral group `D_{2m}`. -/
def IsDihedralGroup (G : Type*) [Group G] : Prop :=
  ∃ m : ℕ, Nonempty (G ≃* DihedralGroup m)

/-- Standard antidiagonal Hermitian form `J_3` on `K^3`. -/
def hermitianJ3 (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  fun i j => if (i : ℕ) + (j : ℕ) = 2 then 1 else 0

/-- Predicate that `A ∈ SL_3(K)` preserves the Hermitian form `J_3` under `x ↦ x^p`. -/
def IsUnitaryJ3 {K : Type*} [CommRing K] (p : ℕ) (A : Matrix.SpecialLinearGroup (Fin 3) K) : Prop :=
  (A.1.map (fun x => x ^ p)).transpose * hermitianJ3 K * A.1 = hermitianJ3 K

/-- Predicate that a subgroup `E ≤ G` is an elementary abelian `r`-subgroup. -/
def IsElemAbelian (r : ℕ) {G : Type*} [Group G] (E : Subgroup G) : Prop :=
  (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧ (∀ x ∈ E, x ^ r = 1)

/-- Canonical reduction homomorphism `SL_g(ℤ) →* PSL_g(𝔽_p)`. -/
noncomputable def slReductionPSL (g p : ℕ) :
    Matrix.SpecialLinearGroup (Fin g) ℤ →* PSL g (ZMod p) :=
  (toPSL g (ZMod p)).comp (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)))

/-- Canonical inclusion `SL_g(ℤ) →* GL_g(ℤ)`. -/
def slToGL (g : ℕ) :
    Matrix.SpecialLinearGroup (Fin g) ℤ →* Matrix.GeneralLinearGroup (Fin g) ℤ :=
  Matrix.SpecialLinearGroup.toGL

/-- **Flagship 1 (Paper Theorems 1.5(2)–(3), 6.2, Proposition 6.3 at `g = 2`, Appendix B):**
Elementary genus-2 Fibonacci `PSL_4(𝔽_p)` theorem and strictly outer algebraic duality on
`PopescuG2`, unconditionally from Lean's three standard foundations alone. -/
theorem thm_1_5_genus2_fibonacci_psl4 :
    (∀ p : ℕ, Nat.Prime p → p % 5 = 1 →
      ∃ φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p),
        ¬ IsScalarMat (φ (popescuGen .a1)).1 ∧
        ∀ M : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
          ∃ g ∈ commutator PopescuG2, (φ g).1 = M.1) ∧
    (∀ p : ℕ, Nat.Prime p → p % 40 = 1 →
      ∃ (ψ : PopescuG2 →* PSL 4 (ZMod p))
        (τ : MulAut (PSL 4 (ZMod p)))
        (H : Matrix.GeneralLinearGroup (Fin 4) (ZMod p)),
        Function.Surjective ψ ∧
        ψ (popescuGen .a1) ≠ 1 ∧
        τ * τ = 1 ∧
        IsOuterAut τ ∧
        (∀ g : PopescuGen, τ (ψ (popescuGen g)) = (ψ (popescuGen g))⁻¹) ∧
        (∀ M N : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
          N.1 = H.1⁻¹ * M.1⁻¹.transpose * H.1 →
          τ (toPSL 4 (ZMod p) M) = toPSL 4 (ZMod p) N)) := sorry

/-- **Flagship 2 (Paper Theorems 1.2(2)–(3) and 2.3):**
Universal minimal orders and uniqueness of `S_3`, `D_8`/`Q_8`, and `A_5`, together with
realizations and unconditional `Q_8` exclusion for `g = 1` and `g = 2` (`PopescuG2` and every
`ℤ/2`-semidirect extension). -/
theorem thm_1_2_low_genus_minimal_quotients :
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
    (Group.IsSolvable (DihedralGroup 0 × Multiplicative (ZMod 2)) ∧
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
        ¬ Function.Surjective φ)) := sorry

/-- **Flagship 3 (Paper Theorem 1.4 boundary-homology congruence criterion & Proposition 5.4):**
Exact boundary-homology congruence criterion for extending `SL_g(ℤ) ↠ PSL_g(𝔽_p)` to `GL_g(ℤ)`
(`g ≥ 3`), together with the `GL_2(ℤ)` `(2,3)`-real simple-quotient obstruction unconditionally
excluding `A_6` and `PSL_2(7)`. -/
theorem thm_1_4_siegel_and_outf2 :
    (∀ (g p : ℕ), 3 ≤ g → Nat.Prime p →
      ((∃ Φ : Matrix.GeneralLinearGroup (Fin g) ℤ →* PSL g (ZMod p),
          Φ.comp (slToGL g) = slReductionPSL g p) ↔
        (Odd g ∨ p = 2 ∨ 2 ^ (padicValNat 2 g + 1) ∣ p - 1))) ∧
    ((∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q],
        ¬ IsAbelianGroup Q →
        ∀ φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* Q, Function.Surjective φ →
          ∃ x y u : Q,
            x ^ 2 = 1 ∧ y ^ 3 = 1 ∧
            Subgroup.closure ({x, y} : Set Q) = ⊤ ∧
            u * (x * y) * u⁻¹ = (x * y)⁻¹) ∧
      (∀ φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* alternatingGroup (Fin 6),
        ¬ Function.Surjective φ) ∧
      (∀ φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* PSL 2 (ZMod 7),
        ¬ Function.Surjective φ)) := sorry

/-- **Flagship 4 (Paper Theorem 1.6(3) `p`-ranks, Lemma 3.1(3) `PSL_2(𝔽_q)` centralizers, Lemma 3.3):**
Universal `p`-rank bounds `m(PSL_3(𝔽_p)) ≤ 2`, `m(PSU_3(𝔽_p)) ≤ 2` (`p` odd), `m(A_n) ≤ ⌊n/2⌋`,
abelian/dihedral element centralizers in `PSL_2(𝔽_q)` (`q ≥ 4`), and the 7-conjugate lantern
codimension-1 odd orthogonal reflection obstruction (`N ≥ 8`, `char ≠ 2`). -/
theorem thm_1_6_prank_and_lantern_obstructions :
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
    (∀ (K : Type) [Field K] [Fintype K], 4 ≤ Fintype.card K →
      ∀ x : PSL 2 K, x ≠ 1 →
        IsAbelianGroup (Subgroup.centralizer ({x} : Set (PSL 2 K))) ∨
        IsDihedralGroup (Subgroup.centralizer ({x} : Set (PSL 2 K)))) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      ∀ N : ℕ, 8 ≤ N →
      ∀ (x1 xa xb xc xd xx xy xz : Matrix.GeneralLinearGroup (Fin N) F),
        x1 * x1 = 1 →
        Module.finrank F (LinearMap.ker (Matrix.toLin' (x1.1 - 1))) = 1 →
        IsConj x1 xa → IsConj x1 xb → IsConj x1 xc → IsConj x1 xd →
        IsConj x1 xx → IsConj x1 xy → IsConj x1 xz →
        xa * xb * xc * xd ≠ xx * xy * xz) := sorry

end Handlebody081Registry

end
