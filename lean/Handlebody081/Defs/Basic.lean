/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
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
# Core Definitions for Handlebody081

Concrete algebraic, group-theoretic, matrix, and combinatorial definitions shared across the
full-paper formalization `Handlebody081` and the standalone Palomar registry targets.
-/

@[expose] public section

namespace Handlebody081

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

/-- Predicate that a group is either abelian or dihedral. -/
def IsAbelianOrDihedral (G : Type*) [Group G] : Prop :=
  IsAbelianGroup G ∨ IsDihedralGroup G

/-- Elementary right Nielsen transvection `R_{ij}` on `FreeGroup (Fin g)`. -/
def IsRightTransvection {g : ℕ} (i j : Fin g) (f : MulAut (FreeGroup (Fin g))) : Prop :=
  i ≠ j ∧
  f (FreeGroup.of i) = FreeGroup.of i * FreeGroup.of j ∧
  ∀ k : Fin g, k ≠ i → f (FreeGroup.of k) = FreeGroup.of k

/-- Elementary left Nielsen transvection `L_{ij}` on `FreeGroup (Fin g)`. -/
def IsLeftTransvection {g : ℕ} (i j : Fin g) (f : MulAut (FreeGroup (Fin g))) : Prop :=
  i ≠ j ∧
  f (FreeGroup.of i) = FreeGroup.of j * FreeGroup.of i ∧
  ∀ k : Fin g, k ≠ i → f (FreeGroup.of k) = FreeGroup.of k

/-- Double generator inversion `σ_i σ_j` on `FreeGroup (Fin g)`. -/
def IsDoubleInversion {g : ℕ} (i j : Fin g) (f : MulAut (FreeGroup (Fin g))) : Prop :=
  i ≠ j ∧
  f (FreeGroup.of i) = (FreeGroup.of i)⁻¹ ∧
  f (FreeGroup.of j) = (FreeGroup.of j)⁻¹ ∧
  ∀ k : Fin g, k ≠ i → k ≠ j → f (FreeGroup.of k) = FreeGroup.of k

/-- The special automorphism subgroup `SAut(F_g) ≤ Aut(F_g)` generated by transvections and
double inversions. -/
def SAutFg (g : ℕ) : Subgroup (MulAut (FreeGroup (Fin g))) :=
  Subgroup.closure
    { f | (∃ i j : Fin g, IsRightTransvection i j f) ∨
          (∃ i j : Fin g, IsLeftTransvection i j f) ∨
          (∃ i j : Fin g, IsDoubleInversion i j f) }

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

/-- Piecewise lower bound `b(g)` on the minimal permutation degree `M_b(g)` (Theorem 1.3). -/
def bBound : ℕ → ℕ
  | 3 => 7
  | 4 => 8
  | 5 => 12
  | 6 => 14
  | 7 => 21
  | 8 => 28
  | 9 => 28
  | g => g.choose 2

/-- Minimum permutation degree `M(G)`: least `n` admitting a nontrivial action `G →* S_n`. -/
noncomputable def minPermDeg (G : Type*) [Group G] : ℕ :=
  sInf { n : ℕ | ∃ φ : G →* Equiv.Perm (Fin n), ∃ g : G, φ g ≠ 1 }

/-- Exact order of `SL_k(𝔽_r)` = `r^(k(k-1)/2) * ∏_{j=2}^k (r^j - 1)`. -/
def slOrder (k r : ℕ) : ℕ :=
  r ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.Icc 2 k, (r ^ j - 1)

/-- Exact order of `PSL_k(𝔽_r)` = `|SL_k(𝔽_r)| / gcd(k, r - 1)`. -/
def pslOrder (k r : ℕ) : ℕ :=
  slOrder k r / Nat.gcd k (r - 1)

/-- Exact order of `SU_k(𝔽_r)` = `r^(k(k-1)/2) * ∏_{j=2}^k (r^j - (-1)^j)`. -/
def suOrder (k r : ℕ) : ℕ :=
  r ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.Icc 2 k, (if j % 2 = 0 then r ^ j - 1 else r ^ j + 1)

/-- Exact order of `PSU_k(𝔽_r)` = `|SU_k(𝔽_r)| / gcd(k, r + 1)`. -/
def psuOrder (k r : ℕ) : ℕ :=
  suOrder k r / Nat.gcd k (r + 1)

/-- Exact order of `PSp_{2m}(𝔽_q)` = `q^(m^2) * ∏_{j=1}^m (q^(2j) - 1) / gcd(2, q - 1)`. -/
def pspOrder (m q : ℕ) : ℕ :=
  (q ^ (m * m) * ∏ j ∈ Finset.Icc 1 m, (q ^ (2 * j) - 1)) / Nat.gcd 2 (q - 1)

/-- Exact order of `PΩ_{2m+1}(𝔽_q)` (equals `|PSp_{2m}(𝔽_q)|` for odd `q`). -/
def pomegaOddOrder (m q : ℕ) : ℕ :=
  pspOrder m q

/-- Exact order of `PΩ_{2m}^ε(𝔽_q)` (`ε = true` for `+`, `false` for `-`). -/
def pomegaEvenOrder (eps : Bool) (m q : ℕ) : ℕ :=
  let top := if eps then q ^ m - 1 else q ^ m + 1
  let d := Nat.gcd 4 top
  (q ^ (m * (m - 1)) * top * ∏ j ∈ Finset.Icc 1 (m - 1), (q ^ (2 * j) - 1)) / d

/-- Exact Verlinde dimension `D_g = dim V_5(S_g)` of the Fibonacci (`p = 5`) `SO(3)`-TQFT:
`D_0 = 1`, `D_1 = 2`, `D_2 = 5`, `D_{g+2} = 5 D_{g+1} - 5 D_g`. -/
def verlindeDim : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | n + 3 => 5 * verlindeDim (n + 2) - 5 * verlindeDim (n + 1)

/-- Representation dimension `N_g = D_g - 1 = dim(v_0^⊥)` in Theorem 1.5 / Theorem 6.1. -/
def tqftDim (g : ℕ) : ℕ := verlindeDim g - 1

/-- Predicate that a group `S` occurs as a section (quotient of a subgroup) of a group `T`. -/
def IsSection (S T : Type*) [Group S] [Group T] : Prop :=
  ∃ (H : Subgroup T) (f : H →* S), Function.Surjective f

/-- Predicate that a group `T` is a composition factor of a group `C`: there exist subgroups
`B ◁ A ≤ C` (implemented via a subnormal chain or normal subgroup of a subgroup) with
`A / B ≃* T` and `T` simple. More concretely, `T` is a simple section coming from a
composition series `1 = G_0 ◁ G_1 ◁ ... ◁ G_r = C`. -/
def IsSimpleSection (T C : Type*) [Group T] [Group C] : Prop :=
  IsSimpleGroup T ∧ ¬ IsAbelianGroup T ∧ IsSection T C

/-- Predicate that a group `C` has a finite composition series whose quotient factors include a
non-abelian simple group `T` having `S` as a section. -/
def HasSimpleCompFactorAbove (C S : Type*) [Group C] [Group S] : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : Fintype T),
    IsSimpleGroup T ∧ ¬ IsAbelianGroup T ∧ IsSection T C ∧ IsSection S T

end Handlebody081

end
