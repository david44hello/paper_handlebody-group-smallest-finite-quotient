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
import Handlebody081.TQFT.Genus2PSL4
import Handlebody081.Algebra.LowGenus
import Handlebody081.Homology.BoundaryHomology
import Handlebody081.Algebra.PRanks
import Handlebody081.Algebra.CentralizerEngine

/-!
# Standalone Palomar Registry Solution — Handlebody Group Minimal Quotients & Obstructions

Proves all four standalone, unconditional flagship theorems declared in `RegistryChallenge.lean`
purely from Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`), with
zero proof holes and zero custom foundations.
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

/-! ### Private transport isomorphism between `Handlebody081Registry.PopescuG2` and `Handlebody081.PopescuG2` -/

private def toLibGen : PopescuGen → Handlebody081.PopescuGen
  | .a1 => .a1 | .a2 => .a2 | .d => .d | .o => .o | .t => .t | .r => .r

private def ofLibGen : Handlebody081.PopescuGen → PopescuGen
  | .a1 => .a1 | .a2 => .a2 | .d => .d | .o => .o | .t => .t | .r => .r

private lemma ofLib_toLib (g : PopescuGen) : ofLibGen (toLibGen g) = g := by cases g <;> rfl
private lemma toLib_ofLib (g : Handlebody081.PopescuGen) : toLibGen (ofLibGen g) = g := by cases g <;> rfl

private def toLibFree : FreeGroup PopescuGen →* FreeGroup Handlebody081.PopescuGen :=
  FreeGroup.lift (fun g => FreeGroup.of (toLibGen g))

private def ofLibFree : FreeGroup Handlebody081.PopescuGen →* FreeGroup PopescuGen :=
  FreeGroup.lift (fun g => FreeGroup.of (ofLibGen g))

private lemma toLibFree_rels : ∀ w ∈ popescuRels, toLibFree w ∈ Handlebody081.popescuRels := by
  intro w hw
  have hmap : popescuRelList.map toLibFree = Handlebody081.popescuRelList := by
    simp [popescuRelList, Handlebody081.popescuRelList, popescuEWord, Handlebody081.popescuEWord,
      popescuZWord, Handlebody081.popescuZWord, fg, Handlebody081.fg, toLibFree, toLibGen]
  have hmem : toLibFree w ∈ popescuRelList.map toLibFree := List.mem_map_of_mem hw
  rw [hmap] at hmem
  exact hmem

private lemma ofLibFree_rels : ∀ w ∈ Handlebody081.popescuRels, ofLibFree w ∈ popescuRels := by
  intro w hw
  have hmap : Handlebody081.popescuRelList.map ofLibFree = popescuRelList := by
    simp [popescuRelList, Handlebody081.popescuRelList, popescuEWord, Handlebody081.popescuEWord,
      popescuZWord, Handlebody081.popescuZWord, fg, Handlebody081.fg, ofLibFree, ofLibGen]
  have hmem : ofLibFree w ∈ Handlebody081.popescuRelList.map ofLibFree := List.mem_map_of_mem hw
  rw [hmap] at hmem
  exact hmem

private def toLibHom : PopescuG2 →* Handlebody081.PopescuG2 :=
  PresentedGroup.toGroup (f := fun g => Handlebody081.popescuGen (toLibGen g)) (by
    intro r hr
    have h1 : FreeGroup.lift (fun g => Handlebody081.popescuGen (toLibGen g)) r =
        PresentedGroup.mk Handlebody081.popescuRels (toLibFree r) := by
      have heq : FreeGroup.lift (fun g => Handlebody081.popescuGen (toLibGen g)) =
          (PresentedGroup.mk Handlebody081.popescuRels).comp toLibFree := by
        apply FreeGroup.ext_hom; intro g
        simp [toLibFree, Handlebody081.popescuGen, PresentedGroup.of]
      exact congrArg (fun f => f r) heq
    rw [h1]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (toLibFree_rels r hr)))

private def ofLibHom : Handlebody081.PopescuG2 →* PopescuG2 :=
  PresentedGroup.toGroup (f := fun g => popescuGen (ofLibGen g)) (by
    intro r hr
    have h1 : FreeGroup.lift (fun g => popescuGen (ofLibGen g)) r =
        PresentedGroup.mk popescuRels (ofLibFree r) := by
      have heq : FreeGroup.lift (fun g => popescuGen (ofLibGen g)) =
          (PresentedGroup.mk popescuRels).comp ofLibFree := by
        apply FreeGroup.ext_hom; intro g
        simp [ofLibFree, popescuGen, PresentedGroup.of]
      exact congrArg (fun f => f r) heq
    rw [h1]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (ofLibFree_rels r hr)))

private lemma ofLib_comp_toLib : ofLibHom.comp toLibHom = MonoidHom.id PopescuG2 := by
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom; intro g
  change ofLibHom (toLibHom (PresentedGroup.of g)) = PresentedGroup.of g
  simp [toLibHom, ofLibHom, popescuGen, Handlebody081.popescuGen, ofLib_toLib]

private lemma toLib_comp_ofLib : toLibHom.comp ofLibHom = MonoidHom.id Handlebody081.PopescuG2 := by
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom; intro g
  change toLibHom (ofLibHom (PresentedGroup.of g)) = PresentedGroup.of g
  simp [toLibHom, ofLibHom, popescuGen, Handlebody081.popescuGen, toLib_ofLib]

private def popescuIso : PopescuG2 ≃* Handlebody081.PopescuG2 :=
  { toFun := toLibHom
    invFun := ofLibHom
    left_inv := fun x => congrArg (fun f => f x) ofLib_comp_toLib
    right_inv := fun x => congrArg (fun f => f x) toLib_comp_ofLib
    map_mul' := toLibHom.map_mul }

private lemma popescuIso_gen (g : PopescuGen) :
    popescuIso (popescuGen g) = Handlebody081.popescuGen (toLibGen g) := by
  change toLibHom (PresentedGroup.of g) = Handlebody081.popescuGen (toLibGen g)
  simp [toLibHom]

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
          τ (toPSL 4 (ZMod p) M) = toPSL 4 (ZMod p) N)) := by
  refine ⟨?_, ?_⟩
  · intro p hp hp5
    obtain ⟨φ, hns, hsurj⟩ := Handlebody081.TQFT.proof_thm_6_2_tqft_g2.1 p hp hp5
    refine ⟨φ.comp popescuIso.toMonoidHom, ?_, ?_⟩
    · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, popescuIso_gen]
      exact hns
    · intro M
      obtain ⟨g, hg, hM⟩ := hsurj M
      refine ⟨popescuIso.symm g, ?_, ?_⟩
      · have hcomm : (commutator Handlebody081.PopescuG2).map popescuIso.symm.toMonoidHom ≤
            commutator PopescuG2 := by
          rw [Subgroup.map_le_iff_le_comap, commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨a, b, rfl⟩
          rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
            commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
            ← commutatorElement_def, commutator_eq_closure]
          exact Subgroup.subset_closure ⟨popescuIso.symm a, popescuIso.symm b, rfl⟩
        exact hcomm ⟨g, hg, rfl⟩
      · simpa using hM
  · intro p hp hp40
    obtain ⟨ψ, τ, H, hsurj, ha1, htau2, houter, hgens, hmat⟩ :=
      Handlebody081.TQFT.proof_prop_6_3_g2 p hp hp40
    refine ⟨ψ.comp popescuIso.toMonoidHom, τ, H, hsurj.comp popescuIso.surjective, ?_,
      htau2, houter, ?_, hmat⟩
    · simpa [popescuIso_gen, toLibGen] using ha1
    · intro g
      simpa [popescuIso_gen] using hgens (toLibGen g)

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
        ¬ Function.Surjective φ)) := by
  have h := Handlebody081.Algebra.thm_2_3_low_genus_proved
  refine ⟨h.1, h.2.1.2, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := h.2.2.1
    exact ⟨φ.comp popescuIso.toMonoidHom, hφ.comp popescuIso.surjective⟩
  · obtain ⟨φ, hφ⟩ := h.2.2.2.1
    exact ⟨φ.comp popescuIso.toMonoidHom, hφ.comp popescuIso.surjective⟩
  · obtain ⟨φ, hφ⟩ := h.2.2.2.2.1
    exact ⟨φ.comp popescuIso.toMonoidHom, hφ.comp popescuIso.surjective⟩
  · intro φ hφ
    exact h.2.2.2.2.2.1 (φ.comp popescuIso.symm.toMonoidHom) (hφ.comp popescuIso.symm.surjective)
  · intro α φ hφ
    let conjAut (τ : MulAut PopescuG2) : MulAut Handlebody081.PopescuG2 :=
      popescuIso.symm.trans (τ.trans popescuIso)
    let α' : Multiplicative (ZMod 2) →* MulAut Handlebody081.PopescuG2 :=
      { toFun := fun g => conjAut (α g)
        map_one' := by ext x; simp [conjAut]
        map_mul' := fun g₁ g₂ => by ext x; simp [conjAut] }
    let toSD : Handlebody081.PopescuG2 ⋊[α'] Multiplicative (ZMod 2) →*
        PopescuG2 ⋊[α] Multiplicative (ZMod 2) :=
      { toFun := fun p => ⟨popescuIso.symm p.left, p.right⟩
        map_one' := by ext <;> simp
        map_mul' := fun a b => by
          ext
          · change popescuIso.symm (a.left * (α' a.right) b.left) =
              popescuIso.symm a.left * (α a.right) (popescuIso.symm b.left)
            simp [α', conjAut]
          · rfl }
    have htoSD_surj : Function.Surjective toSD := by
      intro p
      refine ⟨⟨popescuIso p.left, p.right⟩, ?_⟩
      ext <;> simp [toSD]
    exact h.2.2.2.2.2.2 α' (φ.comp toSD) (hφ.comp htoSD_surj)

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
        ¬ Function.Surjective φ)) := by
  have h54 := Handlebody081.Homology.proof_prop_5_4_outf2
  refine ⟨fun g p hg hp => ?_, h54.1, h54.2.1, h54.2.2.1⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  exact Handlebody081.Homology.gl_extension_iff g p hg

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
        xa * xb * xc * xd ≠ xx * xy * xz) := by
  exact ⟨Handlebody081.Algebra.prank_psl3_le_two,
    Handlebody081.Algebra.prank_psu3_le_two,
    Handlebody081.Algebra.prank_alternating_le_half,
    (fun K _ _ _ x hx => Handlebody081.Algebra.psl2_centralizer_abelian_or_dihedral K x hx),
    Handlebody081.Algebra.lem_3_3_codim1_kill_proved⟩

end Handlebody081Registry

end
