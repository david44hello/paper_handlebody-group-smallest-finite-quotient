/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Cyclotomic Ring `ℤ[ζ_5]` and Explicit Genus-2 Fibonacci Realization in `GL_4(ℤ[ζ_5])`

Implements `ℤ[ζ_5] = ℤ[z]/(z^4 + z^3 + z^2 + z + 1)` as a lightweight 4-tuple ring `(c0, c1, c2, c3)`,
constructs the six explicit Appendix B Popescu generator matrices `A_1, A_2, D, O, T, R` in
`GL_4(ℤ[ζ_5])`, verifies all 17 expanded Popescu Theorem 6 relations, `H`-unitarity, algebraic
duality `H⁻¹ (M⁻¹)ᵀ H = M⁻¹`, determinants in `μ_10`, and the exact words `M'` and `σ_12` used in
Theorem 6.2 and Proposition 6.3.
-/

public section

namespace Handlebody081.TQFT

open Handlebody081

/-- Lightweight 4-tuple representation of `ℤ[ζ_5] = ℤ[z]/(z^4 + z^3 + z^2 + z + 1)`:
`⟨c0, c1, c2, c3⟩` denotes `c0 + c1 z + c2 z^2 + c3 z^3`. -/
@[ext]
structure Zeta5 : Type where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving DecidableEq

private def zeta5Beq (a b : Zeta5) : Bool :=
  (a.c0 == b.c0) && (a.c1 == b.c1) && (a.c2 == b.c2) && (a.c3 == b.c3)

private lemma zeta5Beq_iff_eq (a b : Zeta5) : zeta5Beq a b = true ↔ a = b := by
  cases a; cases b
  simp [zeta5Beq, and_assoc]

namespace Zeta5

/-- Zero element of `ℤ[ζ_5]`. -/
@[expose] def zero : Zeta5 := ⟨0, 0, 0, 0⟩

/-- Multiplicative identity `1` of `ℤ[ζ_5]`. -/
@[expose] def one : Zeta5 := ⟨1, 0, 0, 0⟩

/-- Primitive 5th root of unity `z = ζ_5`. -/
@[expose] def z : Zeta5 := ⟨0, 1, 0, 0⟩

/-- Golden ratio `φ = -(z^2 + z^3) = 1 + z + z^4`. -/
@[expose] def phi : Zeta5 := ⟨0, 0, -1, -1⟩

/-- Inverse golden ratio `φ⁻¹ = z + z^4 = -1 - z^2 - z^3`. -/
@[expose] def phiInv : Zeta5 := ⟨-1, 0, -1, -1⟩

/-- Square inverse golden ratio `φ⁻² = 2 + z^2 + z^3`. -/
@[expose] def phiInv2 : Zeta5 := ⟨2, 0, 1, 1⟩

/-- Addition in `ℤ[ζ_5]`. -/
@[expose] def add (a b : Zeta5) : Zeta5 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

/-- Negation in `ℤ[ζ_5]`. -/
@[expose] def neg (a : Zeta5) : Zeta5 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩

/-- Subtraction in `ℤ[ζ_5]`. -/
@[expose] def sub (a b : Zeta5) : Zeta5 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩

/-- Multiplication in `ℤ[ζ_5]` reducing `z^5 = 1` and `z^4 = -1 - z - z^2 - z^3`. -/
@[expose] def mul (a b : Zeta5) : Zeta5 :=
  let p0 := a.c0 * b.c0
  let p1 := a.c0 * b.c1 + a.c1 * b.c0
  let p2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let p3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let p4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  let p5 := a.c2 * b.c3 + a.c3 * b.c2
  let p6 := a.c3 * b.c3
  ⟨p0 + p5 - p4, p1 + p6 - p4, p2 - p4, p3 - p4⟩

/-- Complex conjugation `z ↦ z^4 = -1 - z - z^2 - z^3` on `ℤ[ζ_5]`. -/
@[expose] def conj (a : Zeta5) : Zeta5 :=
  ⟨a.c0 - a.c1, -a.c1, a.c3 - a.c1, a.c2 - a.c1⟩

/-- Natural-number cast into `ℤ[ζ_5]`. -/
@[expose] def natCast (n : ℕ) : Zeta5 := ⟨(n : ℤ), 0, 0, 0⟩

/-- Integer cast into `ℤ[ζ_5]`. -/
@[expose] def intCast (n : ℤ) : Zeta5 := ⟨n, 0, 0, 0⟩

instance : Zero Zeta5 := ⟨zero⟩
instance : One Zeta5 := ⟨one⟩
instance : Add Zeta5 := ⟨add⟩
instance : Neg Zeta5 := ⟨neg⟩
instance : Sub Zeta5 := ⟨sub⟩
instance : Mul Zeta5 := ⟨mul⟩
instance : NatCast Zeta5 := ⟨natCast⟩
instance : IntCast Zeta5 := ⟨intCast⟩

@[simp] private lemma zero_c0 : (0 : Zeta5).c0 = 0 := rfl
@[simp] private lemma zero_c1 : (0 : Zeta5).c1 = 0 := rfl
@[simp] private lemma zero_c2 : (0 : Zeta5).c2 = 0 := rfl
@[simp] private lemma zero_c3 : (0 : Zeta5).c3 = 0 := rfl
@[simp] private lemma one_c0 : (1 : Zeta5).c0 = 1 := rfl
@[simp] private lemma one_c1 : (1 : Zeta5).c1 = 0 := rfl
@[simp] private lemma one_c2 : (1 : Zeta5).c2 = 0 := rfl
@[simp] private lemma one_c3 : (1 : Zeta5).c3 = 0 := rfl
@[simp] private lemma add_c0 (a b : Zeta5) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private lemma add_c1 (a b : Zeta5) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] private lemma add_c2 (a b : Zeta5) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] private lemma add_c3 (a b : Zeta5) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] private lemma neg_c0 (a : Zeta5) : (-a).c0 = -a.c0 := rfl
@[simp] private lemma neg_c1 (a : Zeta5) : (-a).c1 = -a.c1 := rfl
@[simp] private lemma neg_c2 (a : Zeta5) : (-a).c2 = -a.c2 := rfl
@[simp] private lemma neg_c3 (a : Zeta5) : (-a).c3 = -a.c3 := rfl
@[simp] private lemma sub_c0 (a b : Zeta5) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] private lemma sub_c1 (a b : Zeta5) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] private lemma sub_c2 (a b : Zeta5) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] private lemma sub_c3 (a b : Zeta5) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] private lemma mul_c0 (a b : Zeta5) :
    (a * b).c0 = a.c0 * b.c0 + (a.c2 * b.c3 + a.c3 * b.c2) -
      (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl
@[simp] private lemma mul_c1 (a b : Zeta5) :
    (a * b).c1 = (a.c0 * b.c1 + a.c1 * b.c0) + a.c3 * b.c3 -
      (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl
@[simp] private lemma mul_c2 (a b : Zeta5) :
    (a * b).c2 = (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) -
      (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl
@[simp] private lemma mul_c3 (a b : Zeta5) :
    (a * b).c3 = (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0) -
      (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl

instance : CommRing Zeta5 where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast := natCast
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp [natCast]
  intCast := intCast
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    apply Zeta5.ext
    · change Int.negSucc n = -((n + 1 : ℕ) : ℤ); exact Int.negSucc_eq n
    · rfl
    · rfl
    · rfl
  mul_comm a b := by ext <;> simp <;> ring

/-- Ring evaluation homomorphism `ℤ[ζ_5] →+* R` sending `z ↦ ζ` for any 5th root of unity
satisfying `ζ^4 + ζ^3 + ζ^2 + ζ + 1 = 0`. -/
@[expose] def evalHom {R : Type*} [CommRing R] (ζ : R)
    (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) : Zeta5 →+* R where
  toFun a := (a.c0 : R) + (a.c1 : R) * ζ + (a.c2 : R) * ζ ^ 2 + (a.c3 : R) * ζ ^ 3
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [mul_c0, mul_c1, mul_c2, mul_c3, Int.cast_add, Int.cast_sub, Int.cast_mul]
    have hdiff :
        ((a.c0 : R) * b.c0 + (a.c2 * b.c3 + a.c3 * b.c2) -
          (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)) +
        ((a.c0 * b.c1 + a.c1 * b.c0) + a.c3 * b.c3 -
          (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)) * ζ +
        ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) -
          (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)) * ζ ^ 2 +
        ((a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0) -
          (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)) * ζ ^ 3 -
        ((a.c0 : R) + a.c1 * ζ + a.c2 * ζ ^ 2 + a.c3 * ζ ^ 3) *
        ((b.c0 : R) + b.c1 * ζ + b.c2 * ζ ^ 2 + b.c3 * ζ ^ 3) =
        -((a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) +
          (a.c2 * b.c3 + a.c3 * b.c2) * (ζ - 1) +
          (a.c3 * b.c3) * ζ * (ζ - 1)) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) := by ring
    rw [hζ, mul_zero] at hdiff
    exact sub_eq_zero.mp hdiff

@[simp] lemma evalHom_z {R : Type*} [CommRing R] (ζ : R)
    (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    evalHom ζ hζ z = ζ := by
  simp [evalHom, z]

@[simp] lemma evalHom_phi {R : Type*} [CommRing R] (ζ : R)
    (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    evalHom ζ hζ phi = -(ζ ^ 2 + ζ ^ 3) := by
  simp [evalHom, phi]; ring

lemma z_pow_five : z ^ 5 = 1 := by
  change z * (z * (z * (z * (z * 1)))) = 1; rfl

lemma phi_mul_phiInv : phi * phiInv = 1 := rfl
lemma phi_sq : phi ^ 2 = phi + 1 := by
  change phi * (phi * 1) = phi + 1; rfl
lemma phiInv_add_phiInv2 : phiInv + phiInv2 = 1 := rfl

end Zeta5

open Zeta5

/-- Fast `O(1)` 4×4 matrix constructor via direct pattern match on `Fin 4`. -/
@[expose] def mat4
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Zeta5) : Matrix (Fin 4) (Fin 4) Zeta5
  | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, 3 => a03
  | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12 | 1, 3 => a13
  | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 | 2, 3 => a23
  | 3, 0 => a30 | 3, 1 => a31 | 3, 2 => a32 | 3, 3 => a33

/-- Hermitian form `H = diag(1, 1, 1, φ)` in `M_4(ℤ[ζ_5])`. -/
@[expose] def matH : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ phi

/-- Inverse Hermitian form `H⁻¹ = diag(1, 1, 1, φ⁻¹)` in `M_4(ℤ[ζ_5])`. -/
@[expose] def matHInv : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ phiInv

/-- Appendix B generator matrix `A_1 = diag(z^2, 1, z^2, z^2)`. -/
@[expose] def matA1 : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩

/-- Appendix B generator matrix `A_2 = diag(1, z^2, z^2, z^2)`. -/
@[expose] def matA2 : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩

/-- Appendix B generator matrix `D = F' diag(z^2, z^2, 1, z^2) F'`. -/
@[expose] def matD : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨2, 1, 1, 2⟩ ⟨-1, -1, -1, -2⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨2, 1, 0, 2⟩ ⟨-1, -1, 0, -2⟩

/-- Appendix B generator matrix `O = diag(1, 1, 1, -z)`. -/
@[expose] def matO : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, -1, 0, 0⟩

/-- Appendix B generator matrix `T` (with verified `(4,4)`-entry `2 + z + z^2 + 2z^3`). -/
@[expose] def matT : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-2, 0, -1, -1⟩ ⟨2, 1, 1, 1⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-2, 0, -1, -2⟩ ⟨2, 1, 1, 2⟩

/-- Appendix B generator matrix `R`. -/
@[expose] def matR : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ phiInv ⟨1, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ z ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    phiInv ⟨0, 0, 0, 0⟩ ⟨-1, -1, 0, -1⟩ ⟨1, 1, 0, 1⟩
    phiInv ⟨0, 0, 0, 0⟩ ⟨-1, -1, 0, -2⟩ ⟨1, 1, 0, 2⟩

/-- Separating bridge twist `A = O^2 = diag(1, 1, 1, z^2)`. -/
@[expose] def matTb : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩

/-- Handle-swap matrix `σ_12 = (A_1 A_2 D^4) T`. -/
@[expose] def matSig12 : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩

/-- Handle-slide matrix `M' = F' σ_23 F' = (A_1^4 A_2 D) R`. -/
@[expose] def matM' : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ phiInv ⟨1, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    phiInv ⟨0, 0, 0, 0⟩ phiInv ⟨1, 0, 1, 1⟩
    phiInv ⟨0, 0, 0, 0⟩ ⟨-2, 0, -1, -1⟩ ⟨2, 0, 1, 1⟩

/-- Elementwise complex-conjugate `fun i j => Zeta5.conj (M i j)`. -/
@[expose] def matConj (M : Matrix (Fin 4) (Fin 4) Zeta5) : Matrix (Fin 4) (Fin 4) Zeta5 :=
  fun i j => Zeta5.conj (M i j)

/-- Identity 4×4 matrix via `mat4`. -/
private def matI4 : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩

private lemma matI4_eq_one : matI4 = 1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- Pure computational 4×4 dot product (bypasses typeclass unfolding in kernel!). -/
private def dot4 (A B : Matrix (Fin 4) (Fin 4) Zeta5) (i j : Fin 4) : Zeta5 :=
  Zeta5.add (Zeta5.add (Zeta5.add
    (Zeta5.mul (A i 0) (B 0 j))
    (Zeta5.mul (A i 1) (B 1 j)))
    (Zeta5.mul (A i 2) (B 2 j)))
    (Zeta5.mul (A i 3) (B 3 j))

private def checkEq4 (A B : Matrix (Fin 4) (Fin 4) Zeta5) : Bool :=
  zeta5Beq (A 0 0) (B 0 0) && zeta5Beq (A 0 1) (B 0 1) &&
  zeta5Beq (A 0 2) (B 0 2) && zeta5Beq (A 0 3) (B 0 3) &&
  zeta5Beq (A 1 0) (B 1 0) && zeta5Beq (A 1 1) (B 1 1) &&
  zeta5Beq (A 1 2) (B 1 2) && zeta5Beq (A 1 3) (B 1 3) &&
  zeta5Beq (A 2 0) (B 2 0) && zeta5Beq (A 2 1) (B 2 1) &&
  zeta5Beq (A 2 2) (B 2 2) && zeta5Beq (A 2 3) (B 2 3) &&
  zeta5Beq (A 3 0) (B 3 0) && zeta5Beq (A 3 1) (B 3 1) &&
  zeta5Beq (A 3 2) (B 3 2) && zeta5Beq (A 3 3) (B 3 3)

private lemma eq_of_checkEq4 {A B : Matrix (Fin 4) (Fin 4) Zeta5} (h : checkEq4 A B = true) :
    A = B := by
  simp only [checkEq4, Bool.and_eq_true, zeta5Beq_iff_eq] at h
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [h]

private lemma mul4_entry (A B : Matrix (Fin 4) (Fin 4) Zeta5) (i j : Fin 4) :
    (A * B) i j = dot4 A B i j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  rfl

private lemma eq_mul4 {A B C : Matrix (Fin 4) (Fin 4) Zeta5}
    (h : checkEq4 (dot4 A B) C = true) : A * B = C := by
  have h' := eq_of_checkEq4 h
  apply Matrix.ext; intro i j; rw [mul4_entry]; exact congrFun (congrFun h' i) j

private lemma eq_mul4_mul4 {A B C D : Matrix (Fin 4) (Fin 4) Zeta5}
    (h : checkEq4 (dot4 A B) (dot4 C D) = true) : A * B = C * D := by
  have h' := eq_of_checkEq4 h
  apply Matrix.ext; intro i j; rw [mul4_entry, mul4_entry]; exact congrFun (congrFun h' i) j

private def matOTO : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-2, 0, -1, -1⟩ ⟨1, -1, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-2, 0, -2, -1⟩ ⟨1, -1, 1, 0⟩

private def matA1Sq : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩

private def matA2Sq : Matrix (Fin 4) (Fin 4) Zeta5 :=
  mat4
    ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩

private lemma matH_mul_inv : matH * matHInv = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl

private lemma matHInv_mul_H : matHInv * matH = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl

private lemma matA1_inv_right : matA1 * matConj matA1 = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matA1_inv_left : matConj matA1 * matA1 = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matA2_inv_right : matA2 * matConj matA2 = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matA2_inv_left : matConj matA2 * matA2 = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matD_inv_right : matD * matConj matD = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matD_inv_left : matConj matD * matD = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matO_inv_right : matO * matConj matO = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matO_inv_left : matConj matO * matO = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matT_inv_right : matT * matConj matT = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matT_inv_left : matConj matT * matT = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matR_inv_right : matR * matConj matR = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl
private lemma matR_inv_left : matConj matR * matR = 1 := by
  rw [← matI4_eq_one]; exact eq_mul4 rfl

/-- Pack each Appendix B generator as a unit in `GL_4(ℤ[ζ_5])`. -/
def glGen : PopescuGen → Matrix.GeneralLinearGroup (Fin 4) Zeta5
  | .a1 => ⟨matA1, matConj matA1, matA1_inv_right, matA1_inv_left⟩
  | .a2 => ⟨matA2, matConj matA2, matA2_inv_right, matA2_inv_left⟩
  | .d  => ⟨matD,  matConj matD,  matD_inv_right,  matD_inv_left⟩
  | .o  => ⟨matO,  matConj matO,  matO_inv_right,  matO_inv_left⟩
  | .t  => ⟨matT,  matConj matT,  matT_inv_right,  matT_inv_left⟩
  | .r  => ⟨matR,  matConj matR,  matR_inv_right,  matR_inv_left⟩

/-- `H` as a unit in `GL_4(ℤ[ζ_5])`. -/
def glH : Matrix.GeneralLinearGroup (Fin 4) Zeta5 :=
  ⟨matH, matHInv, matH_mul_inv, matHInv_mul_H⟩

@[simp] lemma glH_val : glH.1 = matH := by rfl
@[simp] lemma glH_inv_val : glH⁻¹.1 = matHInv := by rfl
@[simp] lemma glGen_a1_val : (glGen .a1).1 = matA1 := by rfl
@[simp] lemma glGen_a2_val : (glGen .a2).1 = matA2 := by rfl
@[simp] lemma glGen_d_val  : (glGen .d).1  = matD  := by rfl
@[simp] lemma glGen_o_val  : (glGen .o).1  = matO  := by rfl
@[simp] lemma glGen_t_val  : (glGen .t).1  = matT  := by rfl
@[simp] lemma glGen_r_val  : (glGen .r).1  = matR  := by rfl

lemma glGen_inv_val (g : PopescuGen) : (glGen g)⁻¹.1 = matConj (glGen g).1 := by
  cases g <;> rfl

private lemma matO_mul_T_mul_O : matO * matT * matO = matOTO := by
  have h1 : matO * matT = mat4
      ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-2, 0, -1, -1⟩ ⟨2, 1, 1, 1⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-2, 0, -2, -1⟩ ⟨2, 0, 1, 1⟩ := eq_mul4 rfl
  rw [h1]; exact eq_mul4 rfl

private lemma matA1_sq : matA1 * matA1 = matA1Sq := eq_mul4 rfl
private lemma matA2_sq : matA2 * matA2 = matA2Sq := eq_mul4 rfl
private lemma matO_sq  : matO * matO = matTb     := eq_mul4 rfl

private lemma matA1_inv_A2_inv : matConj matA1 * matConj matA2 = mat4
    ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ := eq_mul4 rfl

private lemma matZ_eq_sig12 :
    matConj matA1 * matConj matA2 * matOTO * matD = matSig12 := by
  rw [matA1_inv_A2_inv]
  have h1 : mat4
      ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ * matOTO = mat4
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, -1, 1, 0⟩ ⟨0, 1, -1, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, -1, 1, -1⟩ ⟨0, 1, -1, 1⟩ := eq_mul4 rfl
  rw [h1]; exact eq_mul4 rfl

private lemma matE_eq_one :
    matO * matSig12 * matConj matO * matSig12 = 1 := by
  have h1 : matO * matSig12 = mat4
      ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, -1, 0, 0⟩ := eq_mul4 rfl
  have h2 : mat4
      ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, -1, 0, 0⟩ * matConj matO = matSig12 :=
    eq_mul4 rfl
  rw [h1, h2, ← matI4_eq_one]; exact eq_mul4 rfl

private lemma rel_01 : matD * matOTO = matOTO * matD := eq_mul4_mul4 rfl

private lemma rel_02 : matO * matD * matO * matD = matA1Sq * matA2Sq := by
  have hOD : matO * matD = mat4
      ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨2, 1, 1, 2⟩ ⟨-1, -1, -1, -2⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨2, 0, 1, 2⟩ ⟨-2, -1, -1, -2⟩ := eq_mul4 rfl
  have hLHS : matO * matD * matO * matD = (matO * matD) * (matO * matD) := by
    simp [Matrix.mul_assoc]
  rw [hLHS, hOD]; exact eq_mul4_mul4 rfl

private lemma rel_03 : matTb * (matConj matT * matD) = (matConj matT * matD) * matTb := by
  have hTD : matConj matT * matD = mat4
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ := eq_mul4 rfl
  rw [hTD]; exact eq_mul4_mul4 rfl

private lemma rel_04 : matA1 * matA2 = matA2 * matA1 := eq_mul4_mul4 rfl
private lemma rel_05 : matA1 * matD = matD * matA1 := eq_mul4_mul4 rfl
private lemma rel_06 : matA2 * matD = matD * matA2 := eq_mul4_mul4 rfl

private lemma matD_sq_val : matD * matD = mat4
    ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨3, 0, 1, 2⟩ ⟨-2, 0, -1, -2⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨4, 1, 2, 3⟩ ⟨-3, -1, -2, -3⟩ := eq_mul4 rfl

private lemma matDInv_sq_val : matConj matD * matConj matD = mat4
    ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨3, 0, 2, 1⟩ ⟨-2, 0, -2, -1⟩
    ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨3, -1, 2, 1⟩ ⟨-2, 1, -2, -1⟩ := eq_mul4 rfl

private lemma rel_07 : matT * matT =
    matD * matD * (matConj matA1 * matConj matA1) * (matConj matA2 * matConj matA2) := by
  have hA1i2 : matConj matA1 * matConj matA1 = mat4
      ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ := eq_mul4 rfl
  have hA2i2 : matConj matA2 * matConj matA2 = mat4
      ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ := eq_mul4 rfl
  have hD2A1 : mat4
      ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨3, 0, 1, 2⟩ ⟨-2, 0, -1, -2⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨4, 1, 2, 3⟩ ⟨-3, -1, -2, -3⟩ * mat4
      ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ = mat4
      ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-2, 1, -2, -1⟩ ⟨2, 0, 2, 1⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-3, 1, -2, -1⟩ ⟨3, 0, 2, 1⟩ := eq_mul4 rfl
  rw [matD_sq_val, hA1i2, hA2i2, hD2A1]; exact eq_mul4_mul4 rfl

private lemma rel_08 : matO * matA1 = matA1 * matO := eq_mul4_mul4 rfl
private lemma rel_09 : matO * matA2 = matA2 * matO := eq_mul4_mul4 rfl
private lemma rel_10 : matT * matA1 = matA2 * matT := eq_mul4_mul4 rfl
private lemma rel_11 : matT * matD = matD * matT := eq_mul4_mul4 rfl

private lemma rel_12 : matO * matT * matO * matT = matT * matO * matT * matO := by
  have h1 : matO * matT * matO * matT = matOTO * matT := by rw [matO_mul_T_mul_O]
  have h2 : matT * matO * matT * matO = matT * matOTO := by
    rw [← matO_mul_T_mul_O]; simp [Matrix.mul_assoc]
  rw [h1, h2]; exact eq_mul4_mul4 rfl

private lemma rel_13 : matR * matR =
    (matConj matD * matConj matD) * matA1Sq * (matConj matA2 * matConj matA2) := by
  have hA2i2 : matConj matA2 * matConj matA2 = mat4
      ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ := eq_mul4 rfl
  have h1 : mat4
      ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨3, 0, 2, 1⟩ ⟨-2, 0, -2, -1⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨3, -1, 2, 1⟩ ⟨-2, 1, -2, -1⟩ * matA1Sq = mat4
      ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-3, -1, -2, -3⟩ ⟨2, 0, 1, 2⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-4, -1, -2, -3⟩ ⟨3, 0, 1, 2⟩ := eq_mul4 rfl
  rw [matDInv_sq_val, hA2i2, h1]; exact eq_mul4_mul4 rfl

private lemma rel_14 : matR * matA2 = matD * matR := eq_mul4_mul4 rfl
private lemma rel_15 : matR * matA1 = matA1 * matR := eq_mul4_mul4 rfl

private lemma rel_17 : matR * matT * matR = matT * matR * matT := by
  have hRT : matR * matT = mat4
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩
      ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨-1, 0, -1, -1⟩ ⟨1, 0, 1, 0⟩ ⟨-1, 0, -1, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨-1, 0, -1, -1⟩ ⟨1, -1, 1, 0⟩ ⟨-1, 1, -1, 0⟩ := eq_mul4 rfl
  have hTR : matT * matR = mat4
      ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, 0, -1, -1⟩ ⟨1, 0, 0, 0⟩
      ⟨1, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 1, 0⟩ ⟨-1, 0, -1, 0⟩
      ⟨1, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, -1, 1, 0⟩ ⟨-1, 1, -1, 0⟩ := eq_mul4 rfl
  rw [hRT, hTR]; exact eq_mul4_mul4 rfl

private lemma gl_eq_of_val {u v : Matrix.GeneralLinearGroup (Fin 4) Zeta5} (h : u.1 = v.1) :
    u = v := Units.ext h

private lemma gl_sq_val (u : Matrix.GeneralLinearGroup (Fin 4) Zeta5) :
    (u ^ 2).1 = u.1 * u.1 := by
  rw [sq]; rfl

private lemma gl_mul_inv_eq_one {u v : Matrix.GeneralLinearGroup (Fin 4) Zeta5}
    (h : u.1 = v.1) : u * v⁻¹ = 1 := by
  rw [gl_eq_of_val h, mul_inv_cancel]

private lemma gl_rel_holds : ∀ r ∈ popescuRels, FreeGroup.lift glGen r = 1 := by
  intro r hr
  have hmem : r ∈ popescuRelList := hr
  simp only [popescuRelList, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one
    change matD * (matO * matT * matO) = matO * matT * matO * matD
    rw [matO_mul_T_mul_O]; exact rel_01
  · simp only [fg, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one
    change matO * matD * matO * matD = (glGen .a1 ^ 2).1 * (glGen .a2 ^ 2).1
    rw [gl_sq_val, gl_sq_val, glGen_a1_val, glGen_a2_val, matA1_sq, matA2_sq]; exact rel_02
  · simp only [fg, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one
    change (glGen .o ^ 2).1 * ((glGen .t)⁻¹.1 * matD) =
      (glGen .t)⁻¹.1 * matD * (glGen .o ^ 2).1
    rw [gl_sq_val, glGen_o_val, glGen_inv_val, glGen_t_val, matO_sq]; exact rel_03
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one; exact rel_04
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one; exact rel_05
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one; exact rel_06
  · simp only [fg, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one
    change (glGen .t ^ 2).1 = (glGen .d ^ 2).1 * ((glGen .a1 ^ 2)⁻¹).1 * ((glGen .a2 ^ 2)⁻¹).1
    rw [gl_sq_val, gl_sq_val, ← inv_pow, ← inv_pow, gl_sq_val, gl_sq_val,
      glGen_t_val, glGen_d_val, glGen_inv_val, glGen_inv_val, glGen_a1_val, glGen_a2_val]
    exact rel_07
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one; exact rel_08
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one; exact rel_09
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    have h : glGen .t * glGen .a1 = glGen .a2 * glGen .t := gl_eq_of_val rel_10
    calc glGen .t * glGen .a1 * (glGen .t)⁻¹ * (glGen .a2)⁻¹
        = glGen .a2 * glGen .t * (glGen .t)⁻¹ * (glGen .a2)⁻¹ := by rw [h]
      _ = 1 := by group
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one; exact rel_11
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one; exact rel_12
  · simp only [fg, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one
    change (glGen .r ^ 2).1 = ((glGen .d ^ 2)⁻¹).1 * (glGen .a1 ^ 2).1 * ((glGen .a2 ^ 2)⁻¹).1
    rw [gl_sq_val, ← inv_pow, ← inv_pow, gl_sq_val, gl_sq_val, gl_sq_val,
      glGen_r_val, glGen_a1_val, glGen_inv_val, glGen_inv_val, glGen_d_val, glGen_a2_val, matA1_sq]
    exact rel_13
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    have h : glGen .r * glGen .a2 = glGen .d * glGen .r := gl_eq_of_val rel_14
    calc glGen .r * glGen .a2 * (glGen .r)⁻¹ * (glGen .d)⁻¹
        = glGen .d * glGen .r * (glGen .r)⁻¹ * (glGen .d)⁻¹ := by rw [h]
      _ = 1 := by group
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one; exact rel_15
  · simp only [popescuEWord, popescuZWord, fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    have hE : (glGen .o * ((glGen .a1)⁻¹ * (glGen .a2)⁻¹ * glGen .o * glGen .t * glGen .o * glGen .d) *
        (glGen .o)⁻¹ * ((glGen .a1)⁻¹ * (glGen .a2)⁻¹ * glGen .o * glGen .t * glGen .o * glGen .d)) = 1 := by
      apply gl_eq_of_val
      have hZ : ((glGen .a1)⁻¹ * (glGen .a2)⁻¹ * glGen .o * glGen .t * glGen .o * glGen .d).1 =
          matSig12 := by
        change (glGen .a1)⁻¹.1 * (glGen .a2)⁻¹.1 * matO * matT * matO * matD = matSig12
        rw [glGen_inv_val, glGen_inv_val, glGen_a1_val, glGen_a2_val]
        have hassoc : matConj matA1 * matConj matA2 * matO * matT * matO * matD =
            matConj matA1 * matConj matA2 * (matO * matT * matO) * matD := by
          simp [Matrix.mul_assoc]
        rw [hassoc, matO_mul_T_mul_O]; exact matZ_eq_sig12
      change matO * ((glGen .a1)⁻¹ * (glGen .a2)⁻¹ * glGen .o * glGen .t * glGen .o * glGen .d).1 *
        (glGen .o)⁻¹.1 * ((glGen .a1)⁻¹ * (glGen .a2)⁻¹ * glGen .o * glGen .t * glGen .o * glGen .d).1 = 1
      rw [hZ, glGen_inv_val, glGen_o_val]; exact matE_eq_one
    rw [hE, mul_one, one_mul, mul_inv_cancel]
  · simp only [fg, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply gl_mul_inv_eq_one; exact rel_17

/-- Exact integral genus-2 Fibonacci representation `PopescuG2 →* GL_4(ℤ[ζ_5])`. -/
def popescuToGL4Zeta5 : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) Zeta5 :=
  PresentedGroup.toGroup gl_rel_holds

@[simp] lemma popescuToGL4Zeta5_gen (g : PopescuGen) :
    popescuToGL4Zeta5 (popescuGen g) = glGen g :=
  PresentedGroup.toGroup.of gl_rel_holds (x := g)

/-- Algebraic duality identity `H⁻¹ (M⁻¹)ᵀ H = M⁻¹` holds literally for all 6 generators. -/
lemma glGen_duality (g : PopescuGen) :
    matHInv * (glGen g)⁻¹.1.transpose * matH = (glGen g)⁻¹.1 := by
  rw [glGen_inv_val]
  cases g
  · rw [glGen_a1_val]
    have h1 : matHInv * (matConj matA1).transpose = matConj matA1 * matHInv := eq_mul4_mul4 rfl
    rw [h1, Matrix.mul_assoc, matHInv_mul_H, Matrix.mul_one]
  · rw [glGen_a2_val]
    have h1 : matHInv * (matConj matA2).transpose = matConj matA2 * matHInv := eq_mul4_mul4 rfl
    rw [h1, Matrix.mul_assoc, matHInv_mul_H, Matrix.mul_one]
  · rw [glGen_d_val]
    have h1 : matHInv * (matConj matD).transpose = matConj matD * matHInv := eq_mul4_mul4 rfl
    rw [h1, Matrix.mul_assoc, matHInv_mul_H, Matrix.mul_one]
  · rw [glGen_o_val]
    have h1 : matHInv * (matConj matO).transpose = matConj matO * matHInv := eq_mul4_mul4 rfl
    rw [h1, Matrix.mul_assoc, matHInv_mul_H, Matrix.mul_one]
  · rw [glGen_t_val]
    have h1 : matHInv * (matConj matT).transpose = matConj matT * matHInv := eq_mul4_mul4 rfl
    rw [h1, Matrix.mul_assoc, matHInv_mul_H, Matrix.mul_one]
  · rw [glGen_r_val]
    have h1 : matHInv * (matConj matR).transpose = matConj matR * matHInv := eq_mul4_mul4 rfl
    rw [h1, Matrix.mul_assoc, matHInv_mul_H, Matrix.mul_one]

/-- Pure computational 4×4 determinant matching `Matrix.det_succ_row_zero` + `Matrix.det_fin_three`
syntactically (zero `ring` overhead!). -/
private def det3Raw (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Zeta5) : Zeta5 :=
  Zeta5.sub
    (Zeta5.add
      (Zeta5.add
        (Zeta5.sub
          (Zeta5.sub
            (Zeta5.mul (Zeta5.mul a00 a11) a22)
            (Zeta5.mul (Zeta5.mul a00 a12) a21))
          (Zeta5.mul (Zeta5.mul a01 a10) a22))
        (Zeta5.mul (Zeta5.mul a01 a12) a20))
      (Zeta5.mul (Zeta5.mul a02 a10) a21))
    (Zeta5.mul (Zeta5.mul a02 a11) a20)

private def det4Raw (M : Matrix (Fin 4) (Fin 4) Zeta5) : Zeta5 :=
  let d0 := det3Raw (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)
  let d1 := det3Raw (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3)
  let d2 := det3Raw (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3)
  let d3 := det3Raw (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)
  Zeta5.add
    (Zeta5.add
      (Zeta5.add
        (Zeta5.mul (M 0 0) d0)
        (Zeta5.mul (Zeta5.neg (M 0 1)) d1))
      (Zeta5.mul (M 0 2) d2))
    (Zeta5.mul (Zeta5.neg (M 0 3)) d3)

private lemma det3_eq_det3Raw (A : Matrix (Fin 3) (Fin 3) Zeta5) :
    A.det = det3Raw (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) := by
  rw [Matrix.det_fin_three]; rfl

private lemma det_eq_det4Raw (M : Matrix (Fin 4) (Fin 4) Zeta5) : M.det = det4Raw M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hp2 : (-1 : Zeta5) ^ (2 : ℕ) = 1 := rfl
  have hp3 : (-1 : Zeta5) ^ (3 : ℕ) = -1 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one, hp2, hp3, one_mul, neg_one_mul]
  rw [det3_eq_det3Raw, det3_eq_det3Raw, det3_eq_det3Raw, det3_eq_det3Raw]
  simp only [Matrix.submatrix_apply]
  have hs00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have hs01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have hs02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have hs10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have hs11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have hs12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have hs20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have hs21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have hs22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have hs30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have hs31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have hs32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have hf0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hf1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hf2 : Fin.succ (2 : Fin 3) = 3 := rfl
  simp only [hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32, hf0, hf1, hf2]
  rfl

/-- Exact determinants of all six Appendix B generators lie in `μ_10`. -/
lemma glGen_det_pow_ten (g : PopescuGen) : (glGen g).1.det ^ 10 = 1 := by
  have h10 : ∀ x : Zeta5, x ^ 10 = (x ^ 5) ^ 2 := fun x => by rw [← pow_mul]
  rw [det_eq_det4Raw]
  cases g
  · have h : det4Raw (glGen .a1).1 = z := rfl
    rw [h, h10, z_pow_five, one_pow]
  · have h : det4Raw (glGen .a2).1 = z := rfl
    rw [h, h10, z_pow_five, one_pow]
  · have h : det4Raw (glGen .d).1 = z := rfl
    rw [h, h10, z_pow_five, one_pow]
  · have h : det4Raw (glGen .o).1 = -z := rfl
    rw [h, neg_pow, show (-1 : Zeta5) ^ 10 = 1 by norm_num, one_mul, h10, z_pow_five, one_pow]
  · have h : det4Raw (glGen .t).1 = -⟨-1, -1, -1, -1⟩ := rfl
    have h4 : (⟨-1, -1, -1, -1⟩ : Zeta5) = z ^ 4 := by
      change (⟨-1, -1, -1, -1⟩ : Zeta5) = z * (z * (z * (z * 1))); rfl
    rw [h, h4, neg_pow, show (-1 : Zeta5) ^ 10 = 1 by norm_num, one_mul,
      ← pow_mul, show 4 * 10 = 5 * 8 by norm_num, pow_mul, z_pow_five, one_pow]
  · have h : det4Raw (glGen .r).1 = -⟨-1, -1, -1, -1⟩ := rfl
    have h4 : (⟨-1, -1, -1, -1⟩ : Zeta5) = z ^ 4 := by
      change (⟨-1, -1, -1, -1⟩ : Zeta5) = z * (z * (z * (z * 1))); rfl
    rw [h, h4, neg_pow, show (-1 : Zeta5) ^ 10 = 1 by norm_num, one_mul,
      ← pow_mul, show 4 * 10 = 5 * 8 by norm_num, pow_mul, z_pow_five, one_pow]

/-- Exact Popescu word for the separating bridge twist `A = O^2 = diag(1, 1, 1, z^2)`. -/
lemma popescu_word_Tb :
    (popescuToGL4Zeta5 (popescuGen .o ^ 2)).1 = matTb := by
  simp only [map_pow, popescuToGL4Zeta5_gen, gl_sq_val, glGen_o_val]
  exact matO_sq

/-- Exact Popescu word for the handle swap `σ_12 = (a_1 a_2 d^4) t`. -/
lemma popescu_word_sig12 :
    (popescuToGL4Zeta5 (popescuGen .a1 * popescuGen .a2 * popescuGen .d ^ 4 * popescuGen .t)).1 =
      matSig12 := by
  simp only [map_mul, map_pow, popescuToGL4Zeta5_gen]
  have hd4 : ((glGen .d) ^ 4).1 = matConj matD := by
    have h4 : (glGen .d) ^ 4 = ((glGen .d) ^ 2) * ((glGen .d) ^ 2) := by
      rw [← pow_add]
    rw [h4]; change ((glGen .d) ^ 2).1 * ((glGen .d) ^ 2).1 = matConj matD
    rw [gl_sq_val, glGen_d_val, matD_sq_val]; exact eq_mul4 rfl
  change (glGen .a1).1 * (glGen .a2).1 * ((glGen .d) ^ 4).1 * (glGen .t).1 = matSig12
  rw [glGen_a1_val, glGen_a2_val, glGen_t_val, hd4]
  have h1 : matA1 * matA2 = mat4
      ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ := eq_mul4 rfl
  have h2 : mat4
      ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ * matConj matD = mat4
      ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-2, 0, -1, -1⟩ ⟨1, -1, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨-2, 0, -2, -1⟩ ⟨1, -1, 1, 0⟩ := eq_mul4 rfl
  rw [h1, h2]; exact eq_mul4 rfl

/-- Exact Popescu word for the handle slide `M' = (a_1^4 a_2 d) r`. -/
lemma popescu_word_M' :
    (popescuToGL4Zeta5 (popescuGen .a1 ^ 4 * popescuGen .a2 * popescuGen .d * popescuGen .r)).1 =
      matM' := by
  simp only [map_mul, map_pow, popescuToGL4Zeta5_gen]
  have ha14 : ((glGen .a1) ^ 4).1 = matConj matA1 := by
    have h4 : (glGen .a1) ^ 4 = ((glGen .a1) ^ 2) * ((glGen .a1) ^ 2) := by
      rw [← pow_add]
    rw [h4]; change ((glGen .a1) ^ 2).1 * ((glGen .a1) ^ 2).1 = matConj matA1
    rw [gl_sq_val, glGen_a1_val, matA1_sq]; exact eq_mul4 rfl
  change ((glGen .a1) ^ 4).1 * (glGen .a2).1 * (glGen .d).1 * (glGen .r).1 = matM'
  rw [ha14, glGen_a2_val, glGen_d_val, glGen_r_val]
  have h1 : matConj matA1 * matA2 = mat4
      ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ := eq_mul4 rfl
  have h2 : mat4
      ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ * matD = mat4
      ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨-1, -1, -1, -1⟩ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨2, 1, 1, 2⟩ ⟨-1, -1, -1, -2⟩
      ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ⟨2, 1, 0, 2⟩ ⟨-1, -1, 0, -2⟩ := eq_mul4 rfl
  rw [h1, h2]; exact eq_mul4 rfl

/-- `D^5 = 1` in `GL_4(ℤ[ζ_5])`. -/
lemma glGen_d_pow_five : glGen .d ^ 5 = 1 := by
  have hd4 : ((glGen .d) ^ 4).1 = matConj matD := by
    have h4 : (glGen .d) ^ 4 = ((glGen .d) ^ 2) * ((glGen .d) ^ 2) := by rw [← pow_add]
    rw [h4]; change ((glGen .d) ^ 2).1 * ((glGen .d) ^ 2).1 = matConj matD
    rw [gl_sq_val, glGen_d_val, matD_sq_val]; exact eq_mul4 rfl
  have hd4' : (glGen .d) ^ 4 = (glGen .d)⁻¹ := gl_eq_of_val (by rw [hd4, glGen_inv_val, glGen_d_val])
  calc (glGen .d) ^ 5 = (glGen .d) ^ 4 * glGen .d := by rw [pow_succ]
    _ = (glGen .d)⁻¹ * glGen .d := by rw [hd4']
    _ = 1 := inv_mul_cancel _

/-- Exact `2`-plane trace and determinant of `A|_P B|_P⁻¹ = (matTb * matD⁻¹)|_P`:
`det = 1` and `tr = 3 - 2 φ = 2 - √5`. -/
lemma matTb_mul_matDInv_blockP :
    let X := matTb * matConj matD
    X 2 2 + X 3 3 = 3 - 2 * phi ∧
    X 2 2 * X 3 3 - X 2 3 * X 3 2 = 1 := by
  dsimp only
  have h22 : (matTb * matConj matD) 2 2 = ⟨1, -1, 1, 0⟩ := by rw [mul4_entry]; rfl
  have h23 : (matTb * matConj matD) 2 3 = ⟨0, 1, -1, 0⟩ := by rw [mul4_entry]; rfl
  have h32 : (matTb * matConj matD) 3 2 = ⟨-2, -1, 0, -2⟩ := by rw [mul4_entry]; rfl
  have h33 : (matTb * matConj matD) 3 3 = ⟨2, 1, 1, 2⟩ := by rw [mul4_entry]; rfl
  rw [h22, h23, h32, h33]
  constructor
  · change Zeta5.add ⟨1, -1, 1, 0⟩ ⟨2, 1, 1, 2⟩ = Zeta5.sub ⟨3, 0, 0, 0⟩ (Zeta5.mul ⟨2, 0, 0, 0⟩ phi)
    rfl
  · change Zeta5.sub (Zeta5.mul ⟨1, -1, 1, 0⟩ ⟨2, 1, 1, 2⟩) (Zeta5.mul ⟨0, 1, -1, 0⟩ ⟨-2, -1, 0, -2⟩) = 1
    rfl

end Handlebody081.TQFT

end
