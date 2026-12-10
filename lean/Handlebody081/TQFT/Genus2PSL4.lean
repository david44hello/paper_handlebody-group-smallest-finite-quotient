/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Handlebody081.TQFT.Zeta5Ring
public import Handlebody081.TQFT.DicksonPSL2
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases

/-!
# Elementary Genus-2 Fibonacci `PSL_4(𝔽_p)` Theorem and Outer Algebraic Duality

Proves Theorem 6.2 and the genus-2 half of Proposition 6.3 unconditionally from Lean's three
standard foundations alone:
- For every prime `p ≡ 1 (mod 5)`, the reduction of `popescuToGL4Zeta5` modulo `p` sends `a_1`
  to a non-scalar matrix and maps `[PopescuG2, PopescuG2]` onto all of `SL_4(𝔽_p)`.
- For every prime `p ≡ 1 (mod 40)`, all six generator determinants are 4th powers in `𝔽_pˣ`,
  inducing a twist-nontrivial surjection `ψ : PopescuG2 ↠ PSL_4(𝔽_p)` together with the strictly
  outer order-2 algebraic duality automorphism `τ(M) = H⁻¹ (M⁻¹)ᵀ H` inverting every generator.
-/

public section

namespace Handlebody081.TQFT

open Handlebody081
open scoped commutatorElement

section SL4Helpers

variable {F : Type*} [Field F]

/-- Elementary transvection `I_4 + t E_{ij}` in `SL_4(F)` for `i ≠ j`. -/
private abbrev trans4 {i j : Fin 4} (hij : i ≠ j) (t : F) :
    Matrix.SpecialLinearGroup (Fin 4) F :=
  Matrix.SpecialLinearGroup.transvection hij t

/-- Elementary matrix multiplication `E_{ab}(x) * E_{cd}(y) = δ_{bc} E_{ad}(x * y)`. -/
private lemma single_mul_single_eq {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Semiring R]
    (a b c d : n) (x y : R) :
    Matrix.single a b x * Matrix.single c d y =
      if b = c then Matrix.single a d (x * y) else 0 := by
  apply Matrix.ext; intro r s
  simp only [Matrix.mul_apply, Matrix.single]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · by_cases har : a = r <;> by_cases hds : d = s <;> simp [har, hds]
    · intro k _ hkb; simp [Ne.symm hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hbk : b = k
    · subst hbk; simp [Ne.symm hbc]
    · simp [hbk]

/-- Entrywise formula `(A * E_{ab}(t) * B) r s = t * A r a * B b s`. -/
private lemma mul_single_mul_apply {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (A B : Matrix n n R) (a b r s : n) (t : R) :
    (A * Matrix.single a b t * B) r s = t * A r a * B b s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [Matrix.single]; ring
    · intro k _ hka; simp [Matrix.single, Ne.symm hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro k _ hkb
    have : (A * Matrix.single a b t) r k = 0 := by
      rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro x _; simp [Matrix.single, Ne.symm hkb]
    rw [this, zero_mul]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Every subgroup of `SL_4(F)` containing all elementary transvections is all of `SL_4(F)`. -/
private lemma sl4_eq_top_of_transvections (K : Subgroup (Matrix.SpecialLinearGroup (Fin 4) F))
    (hT : ∀ (i j : Fin 4) (hij : i ≠ j) (t : F), trans4 hij t ∈ K) : K = ⊤ := by
  rw [eq_top_iff]
  intro M _
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' (fun X => X ∈ K) M ?_ hT
    (fun A B hA hB => K.mul_mem hA hB)
  intro i j hij c hc
  have htr3 : ∀ (a : F), a ≠ 0 →
      (trans4 hij a).1 * (trans4 hij.symm (-a⁻¹)).1 * (trans4 hij a).1 =
        (1 : Matrix (Fin 4) (Fin 4) F) - Matrix.single i i 1 - Matrix.single j j 1 +
        Matrix.single i j a + Matrix.single j i (-a⁻¹) := by
    intro a ha
    have hneg1 : ∀ u v : Fin 4, Matrix.single u v (-1 : F) = -Matrix.single u v 1 := fun u v => by
      apply Matrix.ext; intro r s; by_cases h : u = r ∧ v = s <;> simp [Matrix.single, h]
    have hnega : Matrix.single i j (-a) = -Matrix.single i j a := by
      apply Matrix.ext; intro r s; by_cases h : i = r ∧ j = s <;> simp [Matrix.single, h]
    simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, single_mul_single_eq, hij.symm, ↓reduceIte,
      mul_neg, neg_mul, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha, one_mul, add_zero]
    rw [hneg1 i i, hneg1 j j, hnega]
    abel
  have hfac : Matrix.SpecialLinearGroup.diag2n hij c hc =
      trans4 hij c * trans4 hij.symm (-c⁻¹) * trans4 hij c *
      (trans4 hij 1 * trans4 hij.symm (-1) * trans4 hij 1)⁻¹ := by
    apply eq_mul_inv_of_mul_eq
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [htr3 c hc, show (-1 : F) = -(1 : F)⁻¹ by simp, htr3 1 one_ne_zero, inv_one]
    apply Matrix.ext; intro r s
    rw [Matrix.SpecialLinearGroup.diag2n_coe, Matrix.diagonal_mul]
    by_cases hri : r = i
    · subst r
      by_cases hsi : s = i
      · subst s; simp [Matrix.single, hij.symm]
      · by_cases hsj : s = j
        · subst s; simp [Matrix.single, hij, hij.symm]
        · simp [Matrix.single, Ne.symm hsi, Ne.symm hsj, hij.symm]
    · by_cases hrj : r = j
      · subst r
        by_cases hsi : s = i
        · subst s; simp [Matrix.single, hij, hij.symm]
        · by_cases hsj : s = j
          · subst s; simp [Matrix.single, hij]
          · simp [Matrix.single, Ne.symm hsi, Ne.symm hsj, hij]
      · simp [Matrix.single, Matrix.one_apply, hri, hrj, Ne.symm hri, Ne.symm hrj]
  rw [hfac]
  exact K.mul_mem (K.mul_mem (K.mul_mem (hT i j hij c) (hT j i hij.symm (-c⁻¹))) (hT i j hij c))
    (K.inv_mem (K.mul_mem (K.mul_mem (hT i j hij 1) (hT j i hij.symm (-1))) (hT i j hij 1)))

/-- Commutator identity `⁅E_{ij}(t), E_{jk}(1)⁆ = E_{ik}(t)` for pairwise distinct `i, j, k : Fin 4`. -/
private lemma trans4_comm {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (t : F) :
    trans4 hij t * trans4 hjk 1 * (trans4 hij t)⁻¹ * (trans4 hjk 1)⁻¹ = trans4 hik t := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
    single_mul_single_eq, hjk.symm, hik.symm, ↓reduceIte, mul_one, add_zero]
  abel

/-- Embed `X ∈ SL_2(F)` into the bottom-right `(2, 3)` block `diag(I_2, X) ∈ SL_4(F)`. -/
private def blockDiagSL4 (X : Matrix.SpecialLinearGroup (Fin 2) F) :
    Matrix.SpecialLinearGroup (Fin 4) F :=
  ⟨!![1, 0, 0, 0;
      0, 1, 0, 0;
      0, 0, X.1 0 0, X.1 0 1;
      0, 0, X.1 1 0, X.1 1 1], by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    rw [← Matrix.det_fin_two]
    exact X.2⟩

private def blockDiagSL4Hom :
    Matrix.SpecialLinearGroup (Fin 2) F →* Matrix.SpecialLinearGroup (Fin 4) F where
  toFun := blockDiagSL4
  map_one' := by
    apply Subtype.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [blockDiagSL4]
  map_mul' X Y := by
    apply Subtype.ext; apply Matrix.ext; intro i j
    change (blockDiagSL4 (X * Y)).1 i j = ((blockDiagSL4 X).1 * (blockDiagSL4 Y).1) i j
    fin_cases i <;> fin_cases j <;>
      simp [blockDiagSL4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

/-- Embed `λ • I_2 ⊕ μ • X` into `M_4(F)`. -/
private def blockDiagMat4 (lam mu : F) (X : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 4) (Fin 4) F :=
  !![lam, 0, 0, 0;
     0, lam, 0, 0;
     0, 0, mu * X 0 0, mu * X 0 1;
     0, 0, mu * X 1 0, mu * X 1 1]

private lemma blockDiagMat4_mul (l1 m1 l2 m2 : F) (X Y : Matrix (Fin 2) (Fin 2) F) :
    blockDiagMat4 l1 m1 X * blockDiagMat4 l2 m2 Y =
      blockDiagMat4 (l1 * l2) (m1 * m2) (X * Y) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiagMat4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private lemma blockDiagMat4_one :
    blockDiagMat4 (1 : F) 1 (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [blockDiagMat4]

private lemma blockDiagSL4_val (X : Matrix.SpecialLinearGroup (Fin 2) F) :
    (blockDiagSL4 X).1 = blockDiagMat4 1 1 X.1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [blockDiagSL4, blockDiagMat4]

/-- Central elements of `SL_4(F)` are scalar matrices `c • I_4`. -/
private lemma sl4_mem_center_iff (M : Matrix.SpecialLinearGroup (Fin 4) F) :
    M ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) F) ↔ IsScalarMat M.1 := by
  constructor
  · intro hM
    rw [Subgroup.mem_center_iff] at hM
    have hcomm : ∀ (i j : Fin 4) (hij : i ≠ j),
        (trans4 hij 1).1 * M.1 = M.1 * (trans4 hij 1).1 :=
      fun i j hij => congrArg Subtype.val (hM (trans4 hij 1))
    have hoff : ∀ i j : Fin 4, i ≠ j → M.1 i j = 0 := by
      intro i j hij
      have h := congrFun (congrFun (hcomm j i hij.symm) j) j
      simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply,
        Matrix.mul_apply, Fin.sum_univ_four, Matrix.single] at h
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp_all
    have hdiag : ∀ i : Fin 4, M.1 i i = M.1 0 0 := by
      intro i
      by_cases hi : i = 0
      · rw [hi]
      · have h := congrFun (congrFun (hcomm 0 i (Ne.symm hi)) 0) i
        simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply,
          Matrix.mul_apply, Fin.sum_univ_four, Matrix.single] at h
        have h01 := hoff 0 1 (by decide)
        have h02 := hoff 0 2 (by decide)
        have h03 := hoff 0 3 (by decide)
        fin_cases i
        · exact absurd rfl hi
        · simp_all
        · simp_all
        · simp_all
    refine ⟨M.1 0 0, ?_⟩
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply, hdiag i]
    · simp [Matrix.scalar_apply, hij, hoff i j hij]
  · rintro ⟨c, hc⟩
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    change g.1 * M.1 = M.1 * g.1
    rw [hc, Matrix.scalar_apply]
    apply Matrix.ext; intro i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- Central elements of `GL_4(F)` are scalar matrices `c • I_4`. -/
private lemma gl4_mem_center_of_scalar (M : Matrix.GeneralLinearGroup (Fin 4) F)
    (h : IsScalarMat M.1) : M ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 4) F) := by
  rcases h with ⟨c, hc⟩
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  change g.1 * M.1 = M.1 * g.1
  rw [hc, Matrix.scalar_apply]
  apply Matrix.ext; intro i j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- Canonical injective homomorphism `PSL_4(F) →* GL_4(F) / Z(GL_4(F))`. -/
private def pslToPGL :
    PSL 4 F →* Matrix.GeneralLinearGroup (Fin 4) F ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 4) F) :=
  QuotientGroup.map
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) F))
    (Subgroup.center (Matrix.GeneralLinearGroup (Fin 4) F))
    Matrix.SpecialLinearGroup.toGL
    (by
      intro M hM
      rw [Subgroup.mem_comap]
      exact gl4_mem_center_of_scalar (Matrix.SpecialLinearGroup.toGL M)
        ((sl4_mem_center_iff M).mp hM))

private lemma pslToPGL_injective : Function.Injective (pslToPGL (F := F)) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  refine QuotientGroup.induction_on x (fun M hM => ?_) hx
  change QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL M) = 1 at hM
  rw [QuotientGroup.eq_one_iff] at hM
  have hMcent : M ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) F) := by
    rw [Subgroup.mem_center_iff]
    intro g
    have h1 := (Subgroup.mem_center_iff.mp hM) (Matrix.SpecialLinearGroup.toGL g)
    exact Subtype.ext (congrArg Units.val h1)
  exact (QuotientGroup.eq_one_iff M).mpr hMcent

end SL4Helpers

section Genus2Proof

/-- Existence of a primitive 5th root of unity in `ZMod p` for prime `p ≡ 1 (mod 5)`. -/
private lemma exists_zeta5_zmod {p : ℕ} [Fact (Nat.Prime p)] (hp5 : p % 5 = 1) :
    ∃ ζ : ZMod p, ζ ^ 5 = 1 ∧ ζ ≠ 1 ∧ ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have h5dvd : 5 ∣ Fintype.card (ZMod p)ˣ := by rw [hcard]; omega
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨u, huord⟩ := exists_prime_orderOf_dvd_card 5 h5dvd
  have hu5 : u ^ 5 = 1 := by rw [← huord]; exact pow_orderOf_eq_one u
  have hune : u ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at huord; omega
  refine ⟨u.1, congrArg Units.val hu5, fun h => hune (Units.ext h), ?_⟩
  have hfac : (u.1 - 1) * (u.1 ^ 4 + u.1 ^ 3 + u.1 ^ 2 + u.1 + 1) = 0 := by
    have h5 : u.1 ^ 5 = 1 := congrArg Units.val hu5
    linear_combination h5
  have hne0 : u.1 - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hune (Units.ext h))
  exact (mul_eq_zero.mp hfac).resolve_left hne0

/-- For prime `p ≡ 1 (mod 40)`, every 10th root of unity in `(ZMod p)ˣ` is a 4th power. -/
private lemma exists_fourth_root_of_pow_ten {p : ℕ} [Fact (Nat.Prime p)] (hp40 : p % 40 = 1)
    (u : (ZMod p)ˣ) (hu10 : u ^ 10 = 1) :
    ∃ c : (ZMod p)ˣ, c ^ 4 = u := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hp_pos : 0 < p - 1 := by
    have := (Fact.out : Nat.Prime p).two_le; omega
  set m : ℕ := (k % ((p - 1 : ℕ) : ℤ)).toNat
  have hm_eq : g ^ m = u := by
    rw [← hk]
    have hnn : 0 ≤ k % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg k (by omega)
    have hdiv : k = ((p - 1 : ℕ) : ℤ) * (k / ((p - 1 : ℕ) : ℤ)) + k % ((p - 1 : ℕ) : ℤ) :=
      (Int.mul_ediv_add_emod k _).symm
    have hgp : g ^ (p - 1) = 1 := by rw [← hord_g]; exact pow_orderOf_eq_one g
    calc g ^ m = g ^ (m : ℤ) := (zpow_natCast g m).symm
      _ = g ^ (k % ((p - 1 : ℕ) : ℤ)) := by rw [Int.toNat_of_nonneg hnn]
      _ = g ^ (((p - 1 : ℕ) : ℤ) * (k / ((p - 1 : ℕ) : ℤ))) * g ^ (k % ((p - 1 : ℕ) : ℤ)) := by
          rw [zpow_mul, zpow_natCast, hgp, one_zpow, one_mul]
      _ = g ^ k := by rw [← zpow_add, ← hdiv]
  have h10m : g ^ (10 * m) = 1 := by
    rw [mul_comm, pow_mul, hm_eq, hu10]
  have hdvd : (p - 1) ∣ 10 * m := by
    rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one h10m
  have h4dvd : 4 ∣ m := by
    rcases hdvd with ⟨q, hq⟩
    have h40 : 40 ∣ p - 1 := by omega
    rcases h40 with ⟨r, hr⟩
    rw [hr] at hq
    exact ⟨r * q, by linarith⟩
  rcases h4dvd with ⟨j, hj⟩
  refine ⟨g ^ j, ?_⟩
  rw [← pow_mul, mul_comm, ← hj, hm_eq]

/-- Helper in `Zeta5`: the `(2, 3)` block of `matD` has determinant `z^2`. -/
private lemma matD_blockP_det :
    matD 2 2 * matD 3 3 - matD 2 3 * matD 3 2 = Zeta5.z ^ 2 := by
  change Zeta5.sub (Zeta5.mul (matD 2 2) (matD 3 3)) (Zeta5.mul (matD 2 3) (matD 3 2)) =
    Zeta5.mul Zeta5.z (Zeta5.mul Zeta5.z Zeta5.one)
  rfl

/-- Helper in `Zeta5`: `matD 2 3 = (1 - z^2) * phiInv` and `matD 3 2 = (1 - z^2) * phiInv2`. -/
private lemma matD_offdiag_factored :
    matD 2 3 = (1 - Zeta5.z ^ 2) * Zeta5.phiInv ∧
    matD 3 2 = (1 - Zeta5.z ^ 2) * Zeta5.phiInv2 := by
  constructor
  · change matD 2 3 = Zeta5.mul (Zeta5.sub 1 (Zeta5.mul Zeta5.z (Zeta5.mul Zeta5.z 1))) Zeta5.phiInv
    rfl
  · change matD 3 2 = Zeta5.mul (Zeta5.sub 1 (Zeta5.mul Zeta5.z (Zeta5.mul Zeta5.z 1))) Zeta5.phiInv2
    rfl

/-- Step 1a: construct `A0, B0 ∈ SL_2(ZMod p)` and prove `⟨A0, B0⟩ = SL_2(ZMod p)` and perfect via `DicksonPSL2`. -/
private lemma genus2_mod5_dickson_gen {p : ℕ} [Fact (Nat.Prime p)] (hp5 : p % 5 = 1)
    (ζ : ZMod p) (hζ5 : ζ ^ 5 = 1) (hζne : ζ ≠ 1) (hζ4 : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    let ev := Zeta5.evalHom ζ hζ4
    let φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p) :=
      (Matrix.GeneralLinearGroup.map ev).comp popescuToGL4Zeta5
    ¬ IsScalarMat (φ (popescuGen .a1)).1 ∧
    ∃ A0 B0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
      A0.1 = !![ζ⁻¹, 0; 0, ζ] ∧
      B0.1 = !![ζ⁻¹ * ev (matD 2 2), ζ⁻¹ * ev (matD 2 3);
                ζ⁻¹ * ev (matD 3 2), ζ⁻¹ * ev (matD 3 3)] ∧
      Subgroup.closure ({A0, B0} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))) = ⊤ ∧
      commutator (Subgroup.closure ({A0, B0} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)))) = ⊤ := by
  intro ev φ
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ge11 : 11 ≤ p := by
    by_contra hlt
    have h2 := hp_prime.two_le
    interval_cases p <;> first | exact absurd hp_prime (by decide) | omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdv
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdv : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdv
    omega
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have hdv : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdv
    omega
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, zero_pow (by decide : 5 ≠ 0)] at hζ5; exact zero_ne_one hζ5
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := by
    intro h2
    have h1 : ζ = 1 := by
      calc ζ = ζ ^ 5 * (ζ ^ 2)⁻¹ * (ζ ^ 2)⁻¹ := by field_simp [hζ0]
        _ = 1 := by rw [hζ5, h2]; simp
    exact hζne h1
  have hζ2_nem1 : ζ ^ 2 ≠ -1 := by
    intro hm1
    have h4 : ζ ^ 4 = 1 := by
      calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hm1]
        _ = 1 := by ring
    have h1 : ζ = 1 := by
      calc ζ = ζ ^ 5 * (ζ ^ 4)⁻¹ := by field_simp [hζ0]
        _ = 1 := by rw [hζ5, h4]; simp
    exact hζne h1
  set φp : ZMod p := ev Zeta5.phi
  set φInv : ZMod p := ev Zeta5.phiInv
  set φInv2 : ZMod p := ev Zeta5.phiInv2
  have hφ_mul : φp * φInv = 1 := by
    rw [← map_mul, Zeta5.phi_mul_phiInv, map_one]
  have hφ_sq : φp ^ 2 = φp + 1 := by
    rw [← map_pow, Zeta5.phi_sq, map_add, map_one]
  have hφInv_add : φInv + φInv2 = 1 := by
    rw [← map_add, Zeta5.phiInv_add_phiInv2, map_one]
  have hφInv2_eq : φInv2 = φInv ^ 2 := by
    have : Zeta5.phiInv2 = Zeta5.phiInv ^ 2 := by
      change Zeta5.phiInv2 = Zeta5.mul Zeta5.phiInv (Zeta5.mul Zeta5.phiInv 1); rfl
    rw [show φInv2 = ev Zeta5.phiInv2 from rfl, this, map_pow]
  have hφInv_sq : φInv + φInv ^ 2 = 1 := by rw [← hφInv2_eq]; exact hφInv_add
  have hφ0 : φp ≠ 0 := fun h => by rw [h, zero_mul] at hφ_mul; exact zero_ne_one hφ_mul
  have hφInv0 : φInv ≠ 0 := fun h => by rw [h, mul_zero] at hφ_mul; exact zero_ne_one hφ_mul
  have hφInv2_0 : φInv2 ≠ 0 := by rw [hφInv2_eq]; exact pow_ne_zero 2 hφInv0
  -- 1. Non-scalarity of φ(a_1)
  have hnonscalar : ¬ IsScalarMat (φ (popescuGen .a1)).1 := by
    rintro ⟨c, hc⟩
    have h00 : (φ (popescuGen .a1)).1 0 0 = ζ ^ 2 := by
      simp [φ, ev, Matrix.GeneralLinearGroup.map, Zeta5.evalHom, matA1, mat4]
    have h11 : (φ (popescuGen .a1)).1 1 1 = 1 := by
      simp [φ, ev, Matrix.GeneralLinearGroup.map, Zeta5.evalHom, matA1, mat4]
    have hc00 : (φ (popescuGen .a1)).1 0 0 = c := by rw [hc]; simp [Matrix.scalar_apply]
    have hc11 : (φ (popescuGen .a1)).1 1 1 = c := by rw [hc]; simp [Matrix.scalar_apply]
    exact hζ2_ne1 (by rw [← h00, hc00, ← hc11, h11])
  refine ⟨hnonscalar, ?_⟩
  -- 2. Step A: Build A0, B0 ∈ SL_2(ZMod p) and invoke `commutator_eq_top_of_order5_noncomm`.
  set A0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
    ⟨!![ζ⁻¹, 0; 0, ζ], by simp [Matrix.det_fin_two, inv_mul_cancel₀ hζ0]⟩
  set B0mat : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![ζ⁻¹ * ev (matD 2 2), ζ⁻¹ * ev (matD 2 3);
       ζ⁻¹ * ev (matD 3 2), ζ⁻¹ * ev (matD 3 3)]
  have hB0det : B0mat.det = 1 := by
    rw [Matrix.det_fin_two]
    have hdP : ev (matD 2 2) * ev (matD 3 3) - ev (matD 2 3) * ev (matD 3 2) = ζ ^ 2 := by
      rw [← map_mul, ← map_mul, ← map_sub, matD_blockP_det, map_pow, Zeta5.evalHom_z]
    simp only [B0mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    calc ζ⁻¹ * ev (matD 2 2) * (ζ⁻¹ * ev (matD 3 3)) -
            ζ⁻¹ * ev (matD 2 3) * (ζ⁻¹ * ev (matD 3 2))
        = (ζ⁻¹) ^ 2 * (ev (matD 2 2) * ev (matD 3 3) - ev (matD 2 3) * ev (matD 3 2)) := by ring
      _ = (ζ⁻¹) ^ 2 * ζ ^ 2 := by rw [hdP]
      _ = 1 := by field_simp [hζ0]
  set B0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) := ⟨B0mat, hB0det⟩
  have hA0_5 : A0 ^ 5 = 1 := by
    apply Subtype.ext
    have hpow : ∀ n : ℕ, (A0 ^ n).1 = !![(ζ⁻¹) ^ n, 0; 0, ζ ^ n] := by
      intro n; induction n with
      | zero => rw [pow_zero]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
      | succ n ih =>
        apply Matrix.ext; intro i j
        change ((A0 ^ n).1 * A0.1) i j = _
        rw [ih]; fin_cases i <;> fin_cases j <;>
          simp [A0, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    rw [hpow 5, inv_pow, hζ5, inv_one]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
  have hB0_5 : B0 ^ 5 = 1 := by
    have hD5 : ((glGen .d) ^ 5).1 = 1 := by rw [glGen_d_pow_five]; rfl
    have hDblk : ∀ n : ℕ, (((glGen .d) ^ n).1.map ev) =
        blockDiagMat4 ((ζ ^ 2) ^ n) (ζ ^ n) (B0 ^ n).1 := by
      intro n; induction n with
      | zero =>
        simp only [pow_zero]
        change (1 : Matrix (Fin 4) (Fin 4) Zeta5).map ev = blockDiagMat4 1 1 1
        rw [blockDiagMat4_one]
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
      | succ n ih =>
        have hstep : (((glGen .d) ^ (n + 1)).1.map ev) =
            (((glGen .d) ^ n).1.map ev) * ((glGen .d).1.map ev) := by
          rw [pow_succ]; change (((glGen .d) ^ n).1 * (glGen .d).1).map ev = _
          exact Matrix.map_mul
        have hD1 : ((glGen .d).1.map ev) = blockDiagMat4 (ζ ^ 2) ζ B0.1 := by
          apply Matrix.ext; intro i j
          fin_cases i <;> fin_cases j <;>
            simp [glGen_d_val, matD, mat4, blockDiagMat4, B0, B0mat, ev, Zeta5.evalHom,
              mul_inv_cancel_left₀ hζ0]
        rw [hstep, ih, hD1, blockDiagMat4_mul, ← pow_succ, ← pow_succ]
        rfl
    have h5 := hDblk 5
    rw [hD5, hζ5] at h5
    apply Subtype.ext; apply Matrix.ext; intro i j
    have hi : (1 : Matrix (Fin 4) (Fin 4) Zeta5).map ev (i.addNat 2) (j.addNat 2) =
        blockDiagMat4 ((ζ ^ 2) ^ 5) 1 (B0 ^ 5).1 (i.addNat 2) (j.addNat 2) :=
      congrFun (congrFun h5 (i.addNat 2)) (j.addNat 2)
    fin_cases i <;> fin_cases j <;> simpa [blockDiagMat4] using hi.symm
  have hB0_01_ne : B0.1 0 1 ≠ 0 := by
    change ζ⁻¹ * ev (matD 2 3) ≠ 0
    rw [matD_offdiag_factored.1, map_mul, map_sub, map_one, map_pow, Zeta5.evalHom_z]
    exact mul_ne_zero (inv_ne_zero hζ0) (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hζ2_ne1)) hφInv0)
  have hB0_10_ne : B0.1 1 0 ≠ 0 := by
    change ζ⁻¹ * ev (matD 3 2) ≠ 0
    rw [matD_offdiag_factored.2, map_mul, map_sub, map_one, map_pow, Zeta5.evalHom_z]
    exact mul_ne_zero (inv_ne_zero hζ0) (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hζ2_ne1)) hφInv2_0)
  have hnoncomm : toPSL 2 (ZMod p) A0 * toPSL 2 (ZMod p) B0 ≠
      toPSL 2 (ZMod p) B0 * toPSL 2 (ZMod p) A0 := by
    intro h
    rw [← map_mul, ← map_mul] at h
    have hker : (A0 * B0)⁻¹ * (B0 * A0) ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :=
      (QuotientGroup.eq).mp h
    rw [Subgroup.mem_center_iff] at hker
    have hz : ∃ c : ZMod p, c ^ 2 = 1 ∧ (B0 * A0).1 = c • (A0 * B0).1 := by
      set Z := (A0 * B0)⁻¹ * (B0 * A0)
      have hZU : !![1, 1; 0, 1] * Z.1 = Z.1 * !![1, 1; 0, 1] :=
        congrArg Subtype.val (hker ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩)
      have hZL : !![1, 0; 1, 1] * Z.1 = Z.1 * !![1, 0; 1, 1] :=
        congrArg Subtype.val (hker ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩)
      have hZ10 : Z.1 1 0 = 0 := by
        have e := congrFun (congrFun hZU 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at e; exact e
      have hZ01 : Z.1 0 1 = 0 := by
        have e := congrFun (congrFun hZL 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at e; exact e
      have hZdiag : Z.1 0 0 = Z.1 1 1 := by
        have e := congrFun (congrFun hZU 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at e; linear_combination e.symm
      have hZdet : Z.1 0 0 ^ 2 = 1 := by
        have hd : Z.1 0 0 * Z.1 1 1 - Z.1 0 1 * Z.1 1 0 = 1 := by
          rw [← Matrix.det_fin_two]; exact Z.2
        rw [hZ01, hZ10, ← hZdiag] at hd; linear_combination hd
      refine ⟨Z.1 0 0, hZdet, ?_⟩
      have hBA : B0 * A0 = A0 * B0 * Z := by simp only [Z]; group
      rw [hBA]
      apply Matrix.ext; intro i j
      change ((A0 * B0).1 * Z.1) i j = Z.1 0 0 * (A0 * B0).1 i j
      fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two, hZ01, hZ10, ← hZdiag]; ring)
    rcases hz with ⟨c, hc2, hce⟩
    have e01 := congrFun (congrFun hce 0) 1
    have hLHS : (B0 * A0).1 0 1 = B0.1 0 1 * ζ := by
      change (B0.1 * A0.1) 0 1 = _; simp [A0, Matrix.mul_apply, Fin.sum_univ_two]
    have hRHS : (A0 * B0).1 0 1 = ζ⁻¹ * B0.1 0 1 := by
      change (A0.1 * B0.1) 0 1 = _; simp [A0, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hLHS, Matrix.smul_apply, smul_eq_mul, hRHS] at e01
    have hcz : ζ = c * ζ⁻¹ := mul_right_cancel₀ hB0_01_ne (by linear_combination e01)
    have hz2 : ζ ^ 2 = c := by field_simp [hζ0] at hcz; linear_combination hcz
    have hsq : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp hsq with h1 | hm1
    · exact hζ2_ne1 (hz2.trans (sub_eq_zero.mp h1))
    · exact hζ2_nem1 (hz2.trans (eq_neg_of_add_eq_zero_left hm1))
  have hirr : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
      ¬ ((∃ c : ZMod p, A0.1.mulVec v = c • v) ∧ (∃ c : ZMod p, B0.1.mulVec v = c • v)) := by
    intro v hv ⟨⟨cA, hcA⟩, ⟨cB, hcB⟩⟩
    have h0 : ζ⁻¹ * v 0 = cA * v 0 := by
      have e := congrFun hcA 0; simpa [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e
    have h1 : ζ * v 1 = cA * v 1 := by
      have e := congrFun hcA 1; simpa [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e
    have hcases : v 0 = 0 ∨ v 1 = 0 := by
      by_contra hboth; push Not at hboth
      have heq1 : ζ⁻¹ = cA := mul_right_cancel₀ hboth.1 h0
      have heq2 : ζ = cA := mul_right_cancel₀ hboth.2 h1
      have : ζ ^ 2 = 1 := by
        have h' : ζ = ζ⁻¹ := heq2.trans heq1.symm
        calc ζ ^ 2 = ζ * ζ := sq ζ
          _ = ζ * ζ⁻¹ := by rw [← h']
          _ = 1 := mul_inv_cancel₀ hζ0
      exact hζ2_ne1 this
    rcases hcases with hv0 | hv1
    · have hv1ne : v 1 ≠ 0 := fun h => hv (by ext k; fin_cases k <;> assumption)
      have e0 := congrFun hcB 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0] at e0
      exact e0.elim hB0_01_ne hv1ne
    · have hv0ne : v 0 ≠ 0 := fun h => hv (by ext k; fin_cases k <;> assumption)
      have e1 := congrFun hcB 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1] at e1
      exact e1.elim hB0_10_ne hv0ne
  have hev0 : ev ⟨0, 0, 0, 0⟩ = 0 := map_zero ev
  have hev1 : ev ⟨1, 0, 0, 0⟩ = 1 := map_one ev
  have hevz2 : ev ⟨0, 0, 1, 0⟩ = ζ ^ 2 := by simp [ev, Zeta5.evalHom]
  have htr : let t := (A0 * B0⁻¹).1 0 0 + (A0 * B0⁻¹).1 1 1
      t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧ t ^ 2 - t - 1 ≠ 0 ∧ t ^ 2 + t - 1 ≠ 0 := by
    have htr_val : (A0 * B0⁻¹).1 0 0 + (A0 * B0⁻¹).1 1 1 = 3 - 2 * φp := by
      have hB0inv_val : B0⁻¹.1 = !![ζ * ev ((matConj matD) 2 2), ζ * ev ((matConj matD) 2 3);
                                   ζ * ev ((matConj matD) 3 2), ζ * ev ((matConj matD) 3 3)] := by
        have h1 : ((glGen .d).1.map ev) * ((glGen .d)⁻¹.1.map ev) = 1 := by
          rw [← Matrix.map_mul]; change ((glGen .d * (glGen .d)⁻¹).1.map ev) = 1
          rw [mul_inv_cancel]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
        have hD1 : ((glGen .d).1.map ev) = blockDiagMat4 (ζ ^ 2) ζ B0.1 := by
          apply Matrix.ext; intro i j
          fin_cases i <;> fin_cases j <;>
            simp [glGen_d_val, matD, mat4, blockDiagMat4, B0, B0mat, ev, Zeta5.evalHom,
              mul_inv_cancel_left₀ hζ0]
        have hDinv_mat : ((glGen .d)⁻¹.1.map ev) =
            blockDiagMat4 (ζ⁻¹ ^ 2) ζ⁻¹
              !![ζ * ev ((matConj matD) 2 2), ζ * ev ((matConj matD) 2 3);
                 ζ * ev ((matConj matD) 3 2), ζ * ev ((matConj matD) 3 3)] := by
          apply Matrix.ext; intro i j
          rw [glGen_inv_val, glGen_d_val]
          fin_cases i <;> fin_cases j <;>
            simp [matConj, matD, mat4, Zeta5.conj, blockDiagMat4, ev, Zeta5.evalHom,
              inv_mul_cancel_left₀ hζ0]
          · field_simp [hζ0]; exact hζ5
          · field_simp [hζ0]; exact hζ5
        rw [hD1, hDinv_mat, blockDiagMat4_mul] at h1
        have hBprod : B0.1 * !![ζ * ev ((matConj matD) 2 2), ζ * ev ((matConj matD) 2 3);
            ζ * ev ((matConj matD) 3 2), ζ * ev ((matConj matD) 3 3)] = 1 := by
          apply Matrix.ext; intro i j
          have e := congrFun (congrFun h1 (i.addNat 2)) (j.addNat 2)
          have hzz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
          fin_cases i <;> fin_cases j <;> simpa [blockDiagMat4, hzz] using e
        calc B0⁻¹.1 = B0⁻¹.1 * (B0.1 * !![ζ * ev ((matConj matD) 2 2), ζ * ev ((matConj matD) 2 3);
              ζ * ev ((matConj matD) 3 2), ζ * ev ((matConj matD) 3 3)]) := by rw [hBprod, Matrix.mul_one]
          _ = (B0⁻¹.1 * B0.1) * _ := by rw [Matrix.mul_assoc]
          _ = _ := by
            have hbi : B0⁻¹.1 * B0.1 = 1 := congrArg Subtype.val (inv_mul_cancel B0)
            rw [hbi, Matrix.one_mul]
      have hAB_tr : (A0 * B0⁻¹).1 0 0 + (A0 * B0⁻¹).1 1 1 =
          ev ((matTb * matConj matD) 2 2 + (matTb * matConj matD) 3 3) := by
        change (A0.1 * B0⁻¹.1) 0 0 + (A0.1 * B0⁻¹.1) 1 1 = _
        rw [hB0inv_val, map_add]
        simp only [A0, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          matTb, mat4, map_add, map_mul, zero_mul, add_zero, zero_add]
        have hzz : ζ⁻¹ * (ζ * ev (matConj matD 2 2)) = ev (matConj matD 2 2) := by
          field_simp [hζ0]
        rw [hzz, hev0, hev1, hevz2]; ring
      rw [hAB_tr, matTb_mul_matDInv_blockP.1]
      simp only [map_sub, map_mul, map_ofNat]; rfl
    rw [htr_val]
    set t := (3 : ZMod p) - 2 * φp
    have ht1 : t * (1 + 2 * φp) = -1 := by
      simp only [t]; linear_combination -4 * hφ_sq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h, zero_mul] at ht1; exact zero_ne_one (neg_eq_zero.mp ht1.symm).symm
    · intro h
      have h4 : (t - 1) * (2 * φp) = -4 := by simp only [t]; linear_combination -4 * hφ_sq
      rw [h, sub_self, zero_mul] at h4
      have : (2 : ZMod p) * 2 = 0 := by linear_combination h4
      exact (mul_eq_zero.mp this).elim h2ne h2ne
    · intro h
      have h4 : (t + 1) * (2 + 2 * φp) = 4 := by simp only [t]; linear_combination -4 * hφ_sq
      rw [h, neg_add_cancel, zero_mul] at h4
      have : (2 : ZMod p) * 2 = 0 := by linear_combination h4.symm
      exact (mul_eq_zero.mp this).elim h2ne h2ne
    · intro h
      have h3 : (t ^ 2 - t - 1) * (1 + 2 * φp) = -3 := by
        simp only [t]; linear_combination (8 * φp - 8) * hφ_sq
      rw [h, zero_mul] at h3
      exact h3ne (by linear_combination -h3.symm)
    · intro h
      have h5 : (t ^ 2 + t - 1) * (1 + 2 * φp) = -5 := by
        simp only [t]; linear_combination (8 * φp - 16) * hφ_sq
      rw [h, zero_mul] at h5
      exact h5ne (by linear_combination -h5.symm)
  -- Invoke DicksonPSL2!
  obtain ⟨hSL2_top, hSL2_comm⟩ :=
    commutator_eq_top_of_order5_noncomm hp5 A0 B0 hA0_5 hB0_5 hnoncomm hirr htr
  exact ⟨A0, B0, rfl, rfl, hSL2_top, hSL2_comm⟩

/-- Step 1b: lift `⟨A0, B0⟩ = [SL_2, SL_2] = SL_2(ZMod p)` into `blockDiagSL4 (SL_2(ZMod p)) ⊆ ImComm`. -/
private lemma genus2_mod5_blockSL2 {p : ℕ} [Fact (Nat.Prime p)] (hp5 : p % 5 = 1)
    (ζ : ZMod p) (hζ5 : ζ ^ 5 = 1) (hζne : ζ ≠ 1) (hζ4 : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    let ev := Zeta5.evalHom ζ hζ4
    let φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p) :=
      (Matrix.GeneralLinearGroup.map ev).comp popescuToGL4Zeta5
    ¬ IsScalarMat (φ (popescuGen .a1)).1 ∧
    ∀ X : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
      ∃ g ∈ commutator PopescuG2, (φ g).1 = (blockDiagSL4 X).1 := by
  intro ev φ
  obtain ⟨hnonscalar, A0, B0, hA0_val, hB0_val, hSL2_top, hSL2_comm⟩ :=
    genus2_mod5_dickson_gen hp5 ζ hζ5 hζne hζ4
  refine ⟨hnonscalar, ?_⟩
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, zero_pow (by decide : 5 ≠ 0)] at hζ5; exact zero_ne_one hζ5
  have hev0 : ev ⟨0, 0, 0, 0⟩ = 0 := map_zero ev
  have hev1 : ev ⟨1, 0, 0, 0⟩ = 1 := map_one ev
  have hevz2 : ev ⟨0, 0, 1, 0⟩ = ζ ^ 2 := by simp [ev, Zeta5.evalHom]
  let ImComm : Subgroup (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) :=
    { carrier := { M | ∃ g ∈ commutator PopescuG2, (φ g).1 = M.1 }
      one_mem' := ⟨1, Subgroup.one_mem _, by rw [map_one]; rfl⟩
      mul_mem' := by
        rintro A B ⟨gA, hgA, hAe⟩ ⟨gB, hgB, hBe⟩
        exact ⟨gA * gB, Subgroup.mul_mem _ hgA hgB, by
          rw [map_mul]; change ((φ gA).1 * (φ gB).1) = A.1 * B.1; rw [hAe, hBe]⟩
      inv_mem' := by
        rintro A ⟨gA, hgA, hAe⟩
        refine ⟨gA⁻¹, Subgroup.inv_mem _ hgA, ?_⟩
        have h1 : (φ gA⁻¹).1 * A.1 = 1 := by
          rw [← hAe]; change (φ gA⁻¹ * φ gA).1 = 1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        calc (φ gA⁻¹).1 = (φ gA⁻¹).1 * (A.1 * A⁻¹.1) := by
              rw [show A.1 * A⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel A), Matrix.mul_one]
          _ = ((φ gA⁻¹).1 * A.1) * A⁻¹.1 := by rw [Matrix.mul_assoc]
          _ = A⁻¹.1 := by rw [h1, Matrix.one_mul] }
  have hblock_mem : ∀ X : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), blockDiagSL4 X ∈ ImComm := by
    let Good : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :=
      { carrier := { X | ∃ (g : PopescuG2) (lam mu : (ZMod p)ˣ),
          (φ g).1 = blockDiagMat4 lam.1 mu.1 X.1 }
        one_mem' := ⟨1, 1, 1, by rw [map_one]; exact blockDiagMat4_one.symm⟩
        mul_mem' := by
          rintro X Y ⟨gX, lX, mX, hXe⟩ ⟨gY, lY, mY, hYe⟩
          exact ⟨gX * gY, lX * lY, mX * mY, by
            rw [map_mul]; change (φ gX).1 * (φ gY).1 = _
            rw [hXe, hYe, blockDiagMat4_mul]; rfl⟩
        inv_mem' := by
          rintro X ⟨gX, lX, mX, hXe⟩
          refine ⟨gX⁻¹, lX⁻¹, mX⁻¹, ?_⟩
          have hprod : blockDiagMat4 lX.1 mX.1 X.1 * blockDiagMat4 lX⁻¹.1 mX⁻¹.1 X⁻¹.1 = 1 := by
            rw [blockDiagMat4_mul]
            have h1 : lX.1 * lX⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel lX)
            have h2 : mX.1 * mX⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel mX)
            have h3 : X.1 * X⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel X)
            rw [h1, h2, h3]; exact blockDiagMat4_one
          have hgi : (φ gX⁻¹).1 * (φ gX).1 = 1 := by
            change (φ gX⁻¹ * φ gX).1 = 1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
          calc (φ gX⁻¹).1 = (φ gX⁻¹).1 * ((φ gX).1 * blockDiagMat4 lX⁻¹.1 mX⁻¹.1 X⁻¹.1) := by
                rw [hXe, hprod, Matrix.mul_one]
            _ = ((φ gX⁻¹).1 * (φ gX).1) * blockDiagMat4 lX⁻¹.1 mX⁻¹.1 X⁻¹.1 := by rw [Matrix.mul_assoc]
            _ = blockDiagMat4 lX⁻¹.1 mX⁻¹.1 X⁻¹.1 := by rw [hgi, Matrix.one_mul] }
    have hA0_good : A0 ∈ Good := by
      refine ⟨popescuGen .o ^ 2, 1, Units.mk0 ζ hζ0, ?_⟩
      have hTb : (φ (popescuGen .o ^ 2)).1 = matTb.map ev := by
        change ((popescuToGL4Zeta5 (popescuGen .o ^ 2)).1).map ev = _
        rw [popescu_word_Tb]
      rw [hTb, hA0_val]
      have hzz : ζ * ζ = ζ ^ 2 := (sq ζ).symm
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [matTb, mat4, blockDiagMat4, hev0, hev1, hevz2, mul_inv_cancel₀ hζ0, hzz]
    have hB0_good : B0 ∈ Good := by
      refine ⟨popescuGen .d, Units.mk0 (ζ ^ 2) (pow_ne_zero 2 hζ0), Units.mk0 ζ hζ0, ?_⟩
      have hD : (φ (popescuGen .d)).1 = matD.map ev := by
        simp only [φ, MonoidHom.comp_apply, popescuToGL4Zeta5_gen]
        simp [Matrix.GeneralLinearGroup.map, RingHom.mapMatrix_apply]
      rw [hD, hB0_val]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [matD, mat4, blockDiagMat4, hev0, hevz2, mul_inv_cancel_left₀ hζ0] <;> rfl
    set Ksub := Subgroup.closure ({A0, B0} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)))
    have hcl_le : Ksub ≤ Good := by
      rw [Subgroup.closure_le]
      rintro X (rfl | rfl)
      · exact hA0_good
      · exact hB0_good
    let Pull : Subgroup Ksub := ImComm.comap (blockDiagSL4Hom.comp Ksub.subtype)
    have hcomm_le : commutator Ksub ≤ Pull := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      show blockDiagSL4 (⁅x, y⁆ : Ksub).1 ∈ ImComm
      obtain ⟨gx, lx, mx, hxe⟩ := hcl_le x.2
      obtain ⟨gy, ly, my, hye⟩ := hcl_le y.2
      have hinv_eq : ∀ (g : PopescuG2) (l m : (ZMod p)ˣ)
          (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)),
          (φ g).1 = blockDiagMat4 l.1 m.1 X.1 →
          (φ g⁻¹).1 = blockDiagMat4 l⁻¹.1 m⁻¹.1 X⁻¹.1 := by
        intro g l m X hge
        have hprod : blockDiagMat4 l.1 m.1 X.1 * blockDiagMat4 l⁻¹.1 m⁻¹.1 X⁻¹.1 = 1 := by
          rw [blockDiagMat4_mul, show l.1 * l⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel l),
            show m.1 * m⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel m),
            show X.1 * X⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel X)]
          exact blockDiagMat4_one
        have hgi : (φ g⁻¹).1 * (φ g).1 = 1 := by
          change (φ g⁻¹ * φ g).1 = 1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        calc (φ g⁻¹).1 = (φ g⁻¹).1 * ((φ g).1 * blockDiagMat4 l⁻¹.1 m⁻¹.1 X⁻¹.1) := by
              rw [hge, hprod, Matrix.mul_one]
          _ = ((φ g⁻¹).1 * (φ g).1) * blockDiagMat4 l⁻¹.1 m⁻¹.1 X⁻¹.1 := by rw [Matrix.mul_assoc]
          _ = blockDiagMat4 l⁻¹.1 m⁻¹.1 X⁻¹.1 := by rw [hgi, Matrix.one_mul]
      have hxinv := hinv_eq gx lx mx x.1 hxe
      have hyinv := hinv_eq gy ly my y.1 hye
      refine ⟨⁅gx, gy⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_⟩
      rw [commutatorElement_def, commutatorElement_def, map_mul, map_mul, map_mul]
      change (φ gx).1 * (φ gy).1 * (φ gx⁻¹).1 * (φ gy⁻¹).1 =
        (blockDiagSL4 (x.1 * y.1 * x.1⁻¹ * y.1⁻¹)).1
      rw [hxe, hye, hxinv, hyinv, blockDiagMat4_mul, blockDiagMat4_mul, blockDiagMat4_mul, blockDiagSL4_val]
      have hl : lx.1 * ly.1 * lx⁻¹.1 * ly⁻¹.1 = 1 := by
        have h1 : lx.1 * lx⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel lx)
        have h2 : ly.1 * ly⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel ly)
        linear_combination (ly.1 * ly⁻¹.1) * h1 + h2
      have hm : mx.1 * my.1 * mx⁻¹.1 * my⁻¹.1 = 1 := by
        have h1 : mx.1 * mx⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel mx)
        have h2 : my.1 * my⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel my)
        linear_combination (my.1 * my⁻¹.1) * h1 + h2
      rw [hl, hm]; rfl
    intro X
    have hXK : X ∈ Ksub := by rw [hSL2_top]; trivial
    have hXC : (⟨X, hXK⟩ : Ksub) ∈ commutator Ksub := by rw [hSL2_comm]; trivial
    exact Subgroup.mem_comap.mp (hcomm_le hXC)
  exact hblock_mem

/-- Helper: `C⁻¹ (M'.map ev) C = N'` and `(N')² = 1` over `ZMod p`. -/
private lemma matC_conj_matM' {p : ℕ} [Fact (Nat.Prime p)]
    (ζ : ZMod p) (hζ4 : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    let ev := Zeta5.evalHom ζ hζ4
    let φp : ZMod p := ev Zeta5.phi
    let φInv : ZMod p := ev Zeta5.phiInv
    let matC : Matrix (Fin 4) (Fin 4) (ZMod p) :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, -φInv, 1]
    let matCInv : Matrix (Fin 4) (Fin 4) (ZMod p) :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, φInv, -φInv; 0, 0, φInv ^ 2, φInv]
    let matN' : Matrix (Fin 4) (Fin 4) (ZMod p) :=
      !![0, 0, 0, φp; 0, 1, 0, 0; 0, 0, 1, 0; φInv, 0, 0, 0]
    matCInv * (matM'.map ev) * matC = matN' ∧ matN' * matN' = 1 := by
  intro ev φp φInv matC matCInv matN'
  set φInv2 : ZMod p := ev Zeta5.phiInv2
  have hφ_mul : φp * φInv = 1 := by rw [← map_mul, Zeta5.phi_mul_phiInv, map_one]
  have hφInv_add : φInv + φInv2 = 1 := by rw [← map_add, Zeta5.phiInv_add_phiInv2, map_one]
  have hφInv2_eq : φInv2 = φInv ^ 2 := by
    have : Zeta5.phiInv2 = Zeta5.phiInv ^ 2 := by
      change Zeta5.phiInv2 = Zeta5.mul Zeta5.phiInv (Zeta5.mul Zeta5.phiInv 1); rfl
    rw [show φInv2 = ev Zeta5.phiInv2 from rfl, this, map_pow]
  have hφInv_sq : φInv + φInv ^ 2 = 1 := by rw [← hφInv2_eq]; exact hφInv_add
  have hφ_eq : φInv + 1 = φp := by linear_combination φp * hφInv_sq - (1 + φInv) * hφ_mul
  have hev0 : ev ⟨0, 0, 0, 0⟩ = 0 := map_zero ev
  have hev1 : ev ⟨1, 0, 0, 0⟩ = 1 := map_one ev
  have hm_phiInv : ev Zeta5.phiInv = φInv := rfl
  have hm23 : ev ⟨1, 0, 1, 1⟩ = -φInv := by
    have : (⟨1, 0, 1, 1⟩ : Zeta5) = -Zeta5.phiInv := rfl
    rw [this, map_neg]
  have hm32 : ev ⟨-2, 0, -1, -1⟩ = -φInv ^ 2 := by
    have : (⟨-2, 0, -1, -1⟩ : Zeta5) = -Zeta5.phiInv2 := rfl
    rw [this, map_neg, ← hφInv2_eq]
  have hm33 : ev ⟨2, 0, 1, 1⟩ = φInv ^ 2 := by
    have : (⟨2, 0, 1, 1⟩ : Zeta5) = Zeta5.phiInv2 := rfl
    rw [this, ← hφInv2_eq]
  set M_ev : Matrix (Fin 4) (Fin 4) (ZMod p) :=
    !![0, 0, φInv, 1; 0, 1, 0, 0; φInv, 0, φInv, -φInv; φInv, 0, -φInv ^ 2, φInv ^ 2]
  set MC : Matrix (Fin 4) (Fin 4) (ZMod p) :=
    !![0, 0, 0, φp; 0, 1, 0, 0; φInv, 0, 1, 0; φInv, 0, -φInv, 0]
  have hM'_mat : matM'.map ev = M_ev := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [M_ev, matM', mat4, hev0, hev1, hm_phiInv, hm23, hm32, hm33]
  have hMC : M_ev * matC = MC := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [M_ev, matC, MC, Matrix.mul_apply, Fin.sum_univ_four]
    · exact hφ_eq
    · linear_combination hφInv_sq
    · linear_combination -φInv * hφInv_sq
  constructor
  · rw [hM'_mat, Matrix.mul_assoc, hMC]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [matCInv, MC, matN', Matrix.mul_apply, Fin.sum_univ_four]
    · linear_combination hφInv_sq
    · linear_combination φInv * hφInv_sq
    · ring
  · apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [matN', Matrix.mul_apply, Fin.sum_univ_four]
    · exact hφ_mul
    · rw [mul_comm]; exact hφ_mul

/-- Pure-matrix conjugation of `(2,3)` and `(3,2)` transvections by `matN'`. -/
private lemma matN'_conj_transvections {F : Type*} [Field F] (φp φInv : F)
    (hφ_mul : φp * φInv = 1) (t : F) :
    let matN' : Matrix (Fin 4) (Fin 4) F :=
      !![0, 0, 0, φp; 0, 1, 0, 0; 0, 0, 1, 0; φInv, 0, 0, 0]
    (trans4 (by decide : (2 : Fin 4) ≠ 0) t).1 =
      matN' * (trans4 (by decide : (2 : Fin 4) ≠ 3) (φp * t)).1 * matN' ∧
    (trans4 (by decide : (0 : Fin 4) ≠ 2) t).1 =
      matN' * (trans4 (by decide : (3 : Fin 4) ≠ 2) (φInv * t)).1 * matN' := by
  intro matN'
  have hN'_sq : matN' * matN' = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [matN', Matrix.mul_apply, Fin.sum_univ_four]
    · exact hφ_mul
    · rw [mul_comm]; exact hφ_mul
  constructor
  · simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hN'_sq]
    congr 1; apply Matrix.ext; intro r s
    rw [mul_single_mul_apply]
    fin_cases r <;> fin_cases s <;> simp [matN', Matrix.single]
    linear_combination -t * hφ_mul
  · simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hN'_sq]
    congr 1; apply Matrix.ext; intro r s
    rw [mul_single_mul_apply]
    fin_cases r <;> fin_cases s <;> simp [matN', Matrix.single]
    linear_combination -t * hφ_mul

/-- Pure-matrix `C`-conjugation identities for row-0 transvections `(0,2)` and `(0,3)`. -/
private lemma matC_conj_transvections_row0 {F : Type*} [Field F] (φInv : F)
    (hφInv_sq : φInv + φInv ^ 2 = 1) (t : F) :
    let matC : Matrix (Fin 4) (Fin 4) F :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, -φInv, 1]
    let matCInv : Matrix (Fin 4) (Fin 4) F :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, φInv, -φInv; 0, 0, φInv ^ 2, φInv]
    (trans4 (by decide : (0 : Fin 4) ≠ 2) t).1 =
      matC * (trans4 (by decide : (0 : Fin 4) ≠ 2) t *
        trans4 (by decide : (0 : Fin 4) ≠ 3) t).1 * matCInv ∧
    (trans4 (by decide : (0 : Fin 4) ≠ 3) t).1 =
      matC * (trans4 (by decide : (0 : Fin 4) ≠ 2) (-φInv * t) *
        trans4 (by decide : (0 : Fin 4) ≠ 3) t).1 * matCInv := by
  intro matC matCInv
  have hCCinv : matC * matCInv = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [matC, matCInv, Matrix.mul_apply, Fin.sum_univ_four]
    · linear_combination hφInv_sq
    · ring
    · linear_combination hφInv_sq
  constructor
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      single_mul_single_eq, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, add_zero, hCCinv]
    rw [add_assoc]; congr 1; apply Matrix.ext; intro r s
    rw [Matrix.add_apply, mul_single_mul_apply, mul_single_mul_apply]
    fin_cases r <;> fin_cases s <;> simp [matC, matCInv, Matrix.single]
    linear_combination -t * hφInv_sq
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      single_mul_single_eq, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, add_zero, hCCinv]
    rw [add_assoc]; congr 1; apply Matrix.ext; intro r s
    rw [Matrix.add_apply, mul_single_mul_apply, mul_single_mul_apply]
    fin_cases r <;> fin_cases s <;> simp [matC, matCInv, Matrix.single]
    · ring
    · linear_combination -t * hφInv_sq

/-- Pure-matrix `C`-conjugation identities for col-0 transvections `(2,0)` and `(3,0)`. -/
private lemma matC_conj_transvections_col0 {F : Type*} [Field F] (φInv : F)
    (hφInv_sq : φInv + φInv ^ 2 = 1) (t : F) :
    let matC : Matrix (Fin 4) (Fin 4) F :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, -φInv, 1]
    let matCInv : Matrix (Fin 4) (Fin 4) F :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, φInv, -φInv; 0, 0, φInv ^ 2, φInv]
    (trans4 (by decide : (2 : Fin 4) ≠ 0) t).1 =
      matC * (trans4 (by decide : (2 : Fin 4) ≠ 0) (φInv * t) *
        trans4 (by decide : (3 : Fin 4) ≠ 0) (φInv ^ 2 * t)).1 * matCInv ∧
    (trans4 (by decide : (3 : Fin 4) ≠ 0) t).1 =
      matC * (trans4 (by decide : (2 : Fin 4) ≠ 0) (-φInv * t) *
        trans4 (by decide : (3 : Fin 4) ≠ 0) (φInv * t)).1 * matCInv := by
  intro matC matCInv
  have hCCinv : matC * matCInv = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [matC, matCInv, Matrix.mul_apply, Fin.sum_univ_four]
    · linear_combination hφInv_sq
    · ring
    · linear_combination hφInv_sq
  constructor
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      single_mul_single_eq, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte, add_zero, hCCinv]
    rw [add_assoc]; congr 1; apply Matrix.ext; intro r s
    rw [Matrix.add_apply, mul_single_mul_apply, mul_single_mul_apply]
    fin_cases r <;> fin_cases s <;> simp [matC, matCInv, Matrix.single]
    · linear_combination -t * hφInv_sq
    · ring
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      single_mul_single_eq, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte, add_zero, hCCinv]
    rw [add_assoc]; congr 1; apply Matrix.ext; intro r s
    rw [Matrix.add_apply, mul_single_mul_apply, mul_single_mul_apply]
    fin_cases r <;> fin_cases s <;> simp [matC, matCInv, Matrix.single]
    linear_combination -t * hφInv_sq

/-- Step 2a-i of `genus2_mod5_core`: produce `(0,2), (0,3), (2,0), (3,0)` in the `C`-conjugate `K`. -/
private lemma genus2_mod5_K_transvections {p : ℕ} [Fact (Nat.Prime p)]
    (ζ : ZMod p) (hζ4 : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (hblock : let ev := Zeta5.evalHom ζ hζ4
      let φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p) :=
        (Matrix.GeneralLinearGroup.map ev).comp popescuToGL4Zeta5
      ∀ X : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
        ∃ g ∈ commutator PopescuG2, (φ g).1 = (blockDiagSL4 X).1) :
    let ev := Zeta5.evalHom ζ hζ4
    let φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p) :=
      (Matrix.GeneralLinearGroup.map ev).comp popescuToGL4Zeta5
    let φInv : ZMod p := ev Zeta5.phiInv
    let matC : Matrix (Fin 4) (Fin 4) (ZMod p) :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, -φInv, 1]
    let matCInv : Matrix (Fin 4) (Fin 4) (ZMod p) :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, φInv, -φInv; 0, 0, φInv ^ 2, φInv]
    (∀ t : ZMod p, ∃ g ∈ commutator PopescuG2,
      matCInv * (φ g).1 * matC = (trans4 (by decide : (0 : Fin 4) ≠ 2) t).1) ∧
    (∀ t : ZMod p, ∃ g ∈ commutator PopescuG2,
      matCInv * (φ g).1 * matC = (trans4 (by decide : (0 : Fin 4) ≠ 3) t).1) ∧
    (∀ t : ZMod p, ∃ g ∈ commutator PopescuG2,
      matCInv * (φ g).1 * matC = (trans4 (by decide : (2 : Fin 4) ≠ 0) t).1) ∧
    (∀ t : ZMod p, ∃ g ∈ commutator PopescuG2,
      matCInv * (φ g).1 * matC = (trans4 (by decide : (3 : Fin 4) ≠ 0) t).1) := by
  intro ev φ φInv matC matCInv
  set φp : ZMod p := ev Zeta5.phi
  set φInv2 : ZMod p := ev Zeta5.phiInv2
  have hφ_mul : φp * φInv = 1 := by rw [← map_mul, Zeta5.phi_mul_phiInv, map_one]
  have hφInv_add : φInv + φInv2 = 1 := by rw [← map_add, Zeta5.phiInv_add_phiInv2, map_one]
  have hφInv2_eq : φInv2 = φInv ^ 2 := by
    have : Zeta5.phiInv2 = Zeta5.phiInv ^ 2 := by
      change Zeta5.phiInv2 = Zeta5.mul Zeta5.phiInv (Zeta5.mul Zeta5.phiInv 1); rfl
    rw [show φInv2 = ev Zeta5.phiInv2 from rfl, this, map_pow]
  have hφInv_sq : φInv + φInv ^ 2 = 1 := by rw [← hφInv2_eq]; exact hφInv_add
  let ImComm : Subgroup (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) :=
    { carrier := { M | ∃ g ∈ commutator PopescuG2, (φ g).1 = M.1 }
      one_mem' := ⟨1, Subgroup.one_mem _, by rw [map_one]; rfl⟩
      mul_mem' := by
        rintro A B ⟨gA, hgA, hAe⟩ ⟨gB, hgB, hBe⟩
        exact ⟨gA * gB, Subgroup.mul_mem _ hgA hgB, by
          rw [map_mul]; change ((φ gA).1 * (φ gB).1) = A.1 * B.1; rw [hAe, hBe]⟩
      inv_mem' := by
        rintro A ⟨gA, hgA, hAe⟩
        refine ⟨gA⁻¹, Subgroup.inv_mem _ hgA, ?_⟩
        have h1 : (φ gA⁻¹).1 * A.1 = 1 := by
          rw [← hAe]; change (φ gA⁻¹ * φ gA).1 = 1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        calc (φ gA⁻¹).1 = (φ gA⁻¹).1 * (A.1 * A⁻¹.1) := by
              rw [show A.1 * A⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel A), Matrix.mul_one]
          _ = ((φ gA⁻¹).1 * A.1) * A⁻¹.1 := by rw [Matrix.mul_assoc]
          _ = A⁻¹.1 := by rw [h1, Matrix.one_mul] }
  have hImComm_conj : ∀ (h : PopescuG2) (M N : Matrix.SpecialLinearGroup (Fin 4) (ZMod p)),
      M ∈ ImComm → N.1 = (φ h).1 * M.1 * (φ h)⁻¹.1 → N ∈ ImComm := by
    rintro h M N ⟨g, hg, hge⟩ hNeq
    refine ⟨h * g * h⁻¹, Subgroup.Normal.conj_mem inferInstance g hg h, ?_⟩
    rw [map_mul, map_mul, map_inv]
    change (φ h).1 * (φ g).1 * (φ h)⁻¹.1 = N.1
    rw [hge, ← hNeq]
  have hblock_mem : ∀ X : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), blockDiagSL4 X ∈ ImComm := hblock
  set C2 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; -φInv, 1]
  set C2Inv : Matrix (Fin 2) (Fin 2) (ZMod p) := !![φInv, -φInv; φInv ^ 2, φInv]
  have hC2det : C2 * C2Inv = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [C2, C2Inv, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hφInv_sq
    · ring
    · linear_combination hφInv_sq
  have hC2invC2 : C2Inv * C2 = 1 := by
    apply Matrix.ext; intro r s
    fin_cases r <;> fin_cases s <;>
      simp [C2, C2Inv, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hφInv_sq
    · ring
    · linear_combination hφInv_sq
  have hmatC_blk : matC = blockDiagMat4 1 1 C2 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [matC, blockDiagMat4, C2]
  have hmatCInv_blk : matCInv = blockDiagMat4 1 1 C2Inv := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [matCInv, blockDiagMat4, C2Inv]
  have hCCinv : matC * matCInv = 1 := by
    rw [hmatC_blk, hmatCInv_blk, blockDiagMat4_mul, one_mul, hC2det, blockDiagMat4_one]
  have hCinvC : matCInv * matC = 1 := by
    rw [hmatCInv_blk, hmatC_blk, blockDiagMat4_mul, one_mul, hC2invC2, blockDiagMat4_one]
  let conjC : Matrix.SpecialLinearGroup (Fin 4) (ZMod p) →*
      Matrix.SpecialLinearGroup (Fin 4) (ZMod p) :=
    { toFun := fun X => ⟨matCInv * X.1 * matC, by
        rw [Matrix.det_mul, Matrix.det_mul, X.2, mul_one, ← Matrix.det_mul, hCinvC, Matrix.det_one]⟩
      map_one' := by
        apply Subtype.ext; change matCInv * 1 * matC = 1; rw [Matrix.mul_one, hCinvC]
      map_mul' := fun X Y => by
        apply Subtype.ext
        change matCInv * (X.1 * Y.1) * matC = (matCInv * X.1 * matC) * (matCInv * Y.1 * matC)
        exact Eq.symm (by
          calc (matCInv * X.1 * matC) * (matCInv * Y.1 * matC)
              = matCInv * X.1 * (matC * matCInv) * Y.1 * matC := by simp [Matrix.mul_assoc]
            _ = matCInv * (X.1 * Y.1) * matC := by rw [hCCinv, Matrix.mul_one]; simp [Matrix.mul_assoc]) }
  let K : Subgroup (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) := ImComm.map conjC
  have hK_block : ∀ X : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), blockDiagSL4 X ∈ K := by
    intro X
    set Y : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
      ⟨C2 * X.1 * C2Inv, by
        rw [Matrix.det_mul, Matrix.det_mul, X.2, mul_one, ← Matrix.det_mul, hC2det, Matrix.det_one]⟩
    refine ⟨blockDiagSL4 Y, hblock_mem Y, ?_⟩
    apply Subtype.ext
    change matCInv * (blockDiagSL4 Y).1 * matC = (blockDiagSL4 X).1
    have hY_conj : C2Inv * Y.1 * C2 = X.1 := by
      change C2Inv * (C2 * X.1 * C2Inv) * C2 = X.1
      calc C2Inv * (C2 * X.1 * C2Inv) * C2
          = (C2Inv * C2) * X.1 * (C2Inv * C2) := by simp [Matrix.mul_assoc]
        _ = X.1 := by rw [hC2invC2, Matrix.one_mul, Matrix.mul_one]
    rw [hmatCInv_blk, hmatC_blk, blockDiagSL4_val, blockDiagSL4_val,
      blockDiagMat4_mul, blockDiagMat4_mul, one_mul, one_mul, hY_conj]
  have hK_23 : ∀ t : ZMod p, trans4 (by decide : (2 : Fin 4) ≠ 3) t ∈ K := by
    intro t
    have h := hK_block ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩
    have heq : blockDiagSL4 ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩ =
        trans4 (by decide : (2 : Fin 4) ≠ 3) t := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [blockDiagSL4, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]
    rwa [heq] at h
  have hK_32 : ∀ t : ZMod p, trans4 (by decide : (3 : Fin 4) ≠ 2) t ∈ K := by
    intro t
    have h := hK_block ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩
    have heq : blockDiagSL4 ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩ =
        trans4 (by decide : (3 : Fin 4) ≠ 2) t := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [blockDiagSL4, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]
    rwa [heq] at h
  set wM' : PopescuG2 := popescuGen .a1 ^ 4 * popescuGen .a2 * popescuGen .d * popescuGen .r
  have hM'_val : (φ wM').1 = matM'.map ev := by
    change ((popescuToGL4Zeta5 wM').1).map ev = _; rw [popescu_word_M']
  set matN' : Matrix (Fin 4) (Fin 4) (ZMod p) :=
    !![0, 0, 0, φp; 0, 1, 0, 0; 0, 0, 1, 0; φInv, 0, 0, 0]
  have hN'_eq : matCInv * (φ wM').1 * matC = matN' := by
    rw [hM'_val]; exact (matC_conj_matM' ζ hζ4).1
  have hN'_sq : matN' * matN' = 1 := (matC_conj_matM' ζ hζ4).2
  have hM'_sq : (φ wM').1 * (φ wM').1 = 1 := by
    have hM'_rec : (φ wM').1 = matC * matN' * matCInv := by
      rw [← hN'_eq]
      calc (φ wM').1 = (matC * matCInv) * (φ wM').1 * (matC * matCInv) := by
            rw [hCCinv, Matrix.one_mul, Matrix.mul_one]
        _ = matC * (matCInv * (φ wM').1 * matC) * matCInv := by simp [Matrix.mul_assoc]
    rw [hM'_rec]
    calc (matC * matN' * matCInv) * (matC * matN' * matCInv)
        = matC * matN' * (matCInv * matC) * matN' * matCInv := by simp [Matrix.mul_assoc]
      _ = matC * (matN' * matN') * matCInv := by rw [hCinvC, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hN'_sq, Matrix.mul_one, hCCinv]
  have hM'_inv : (φ wM')⁻¹.1 = (φ wM').1 := by
    have h1 : (φ wM')⁻¹.1 * (φ wM').1 = 1 := by
      change ((φ wM')⁻¹ * φ wM').1 = 1; rw [inv_mul_cancel]; rfl
    calc (φ wM')⁻¹.1 = (φ wM')⁻¹.1 * ((φ wM').1 * (φ wM').1) := by rw [hM'_sq, Matrix.mul_one]
      _ = ((φ wM')⁻¹.1 * (φ wM').1) * (φ wM').1 := by rw [Matrix.mul_assoc]
      _ = (φ wM').1 := by rw [h1, Matrix.one_mul]
  have hK_conjN : ∀ M N : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
      M ∈ K → N.1 = matN' * M.1 * matN' → N ∈ K := by
    rintro M N ⟨A, hA, rfl⟩ hNeq
    have hAconj : ∃ B : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
        B ∈ ImComm ∧ B.1 = (φ wM').1 * A.1 * (φ wM')⁻¹.1 := by
      refine ⟨⟨(φ wM').1 * A.1 * (φ wM')⁻¹.1, by
        rw [Matrix.det_mul, Matrix.det_mul, A.2, mul_one, ← Matrix.det_mul]
        change (φ wM' * (φ wM')⁻¹).1.det = 1; rw [mul_inv_cancel]; exact Matrix.det_one⟩, ?_, rfl⟩
      exact hImComm_conj wM' A _ hA rfl
    rcases hAconj with ⟨B, hB, hBeq⟩
    refine ⟨B, hB, ?_⟩
    apply Subtype.ext
    change matCInv * B.1 * matC = N.1
    rw [hNeq, hBeq, hM'_inv, ← hN'_eq]
    change matCInv * ((φ wM').1 * A.1 * (φ wM').1) * matC =
      (matCInv * (φ wM').1 * matC) * (matCInv * A.1 * matC) * (matCInv * (φ wM').1 * matC)
    exact Eq.symm (by
      calc (matCInv * (φ wM').1 * matC) * (matCInv * A.1 * matC) * (matCInv * (φ wM').1 * matC)
          = matCInv * (φ wM').1 * (matC * matCInv) * A.1 * (matC * matCInv) * (φ wM').1 * matC := by
              simp [Matrix.mul_assoc]
        _ = matCInv * ((φ wM').1 * A.1 * (φ wM').1) * matC := by
              rw [hCCinv, Matrix.mul_one]; simp [Matrix.mul_assoc])
  have hK_20 : ∀ t : ZMod p, trans4 (by decide : (2 : Fin 4) ≠ 0) t ∈ K := fun t =>
    hK_conjN (trans4 (by decide : (2 : Fin 4) ≠ 3) (φp * t)) _ (hK_23 _)
      (matN'_conj_transvections φp φInv hφ_mul t).1
  have hK_02 : ∀ t : ZMod p, trans4 (by decide : (0 : Fin 4) ≠ 2) t ∈ K := fun t =>
    hK_conjN (trans4 (by decide : (3 : Fin 4) ≠ 2) (φInv * t)) _ (hK_32 _)
      (matN'_conj_transvections φp φInv hφ_mul t).2
  have hK_03 : ∀ t : ZMod p, trans4 (by decide : (0 : Fin 4) ≠ 3) t ∈ K := by
    intro t
    rw [← trans4_comm (by decide : (0 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 3)
      (by decide : (0 : Fin 4) ≠ 3) t]
    exact K.mul_mem (K.mul_mem (K.mul_mem (hK_02 t) (hK_23 1)) (K.inv_mem (hK_02 t)))
      (K.inv_mem (hK_23 1))
  have hK_30 : ∀ t : ZMod p, trans4 (by decide : (3 : Fin 4) ≠ 0) t ∈ K := by
    intro t
    rw [← trans4_comm (by decide : (3 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 0)
      (by decide : (3 : Fin 4) ≠ 0) t]
    exact K.mul_mem (K.mul_mem (K.mul_mem (hK_32 t) (hK_20 1)) (K.inv_mem (hK_32 t)))
      (K.inv_mem (hK_20 1))
  have hK_extract : ∀ M : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
      M ∈ K → ∃ g ∈ commutator PopescuG2, matCInv * (φ g).1 * matC = M.1 := by
    rintro M ⟨A, ⟨g, hg, hge⟩, hAM⟩
    refine ⟨g, hg, ?_⟩
    have h1 := congrArg Subtype.val hAM
    change matCInv * A.1 * matC = M.1 at h1
    rwa [← hge] at h1
  exact ⟨fun t => hK_extract _ (hK_02 t), fun t => hK_extract _ (hK_03 t),
    fun t => hK_extract _ (hK_20 t), fun t => hK_extract _ (hK_30 t)⟩

/-- Step 2a-ii of `genus2_mod5_core`: conjugate the `K`-transvections back by `C` to get
the six transvection families `(2,3), (3,2), (0,2), (0,3), (2,0), (3,0)` in `ImComm`. -/
private lemma genus2_mod5_Im_023 {p : ℕ} [Fact (Nat.Prime p)]
    (ζ : ZMod p) (hζ4 : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (hblock : let ev := Zeta5.evalHom ζ hζ4
      let φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p) :=
        (Matrix.GeneralLinearGroup.map ev).comp popescuToGL4Zeta5
      ∀ X : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
        ∃ g ∈ commutator PopescuG2, (φ g).1 = (blockDiagSL4 X).1) :
    let ev := Zeta5.evalHom ζ hζ4
    let φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p) :=
      (Matrix.GeneralLinearGroup.map ev).comp popescuToGL4Zeta5
    (∀ t : ZMod p, ∃ g ∈ commutator PopescuG2, (φ g).1 = (trans4 (by decide : (2 : Fin 4) ≠ 3) t).1) ∧
    (∀ t : ZMod p, ∃ g ∈ commutator PopescuG2, (φ g).1 = (trans4 (by decide : (3 : Fin 4) ≠ 2) t).1) ∧
    (∀ t : ZMod p, ∃ g ∈ commutator PopescuG2, (φ g).1 = (trans4 (by decide : (0 : Fin 4) ≠ 2) t).1) ∧
    (∀ t : ZMod p, ∃ g ∈ commutator PopescuG2, (φ g).1 = (trans4 (by decide : (0 : Fin 4) ≠ 3) t).1) ∧
    (∀ t : ZMod p, ∃ g ∈ commutator PopescuG2, (φ g).1 = (trans4 (by decide : (2 : Fin 4) ≠ 0) t).1) ∧
    (∀ t : ZMod p, ∃ g ∈ commutator PopescuG2, (φ g).1 = (trans4 (by decide : (3 : Fin 4) ≠ 0) t).1) := by
  intro ev φ
  obtain ⟨hK02, hK03, hK20, hK30⟩ := genus2_mod5_K_transvections ζ hζ4 hblock
  set φInv : ZMod p := ev Zeta5.phiInv
  set φInv2 : ZMod p := ev Zeta5.phiInv2
  have hφInv_add : φInv + φInv2 = 1 := by rw [← map_add, Zeta5.phiInv_add_phiInv2, map_one]
  have hφInv2_eq : φInv2 = φInv ^ 2 := by
    have : Zeta5.phiInv2 = Zeta5.phiInv ^ 2 := by
      change Zeta5.phiInv2 = Zeta5.mul Zeta5.phiInv (Zeta5.mul Zeta5.phiInv 1); rfl
    rw [show φInv2 = ev Zeta5.phiInv2 from rfl, this, map_pow]
  have hφInv_sq : φInv + φInv ^ 2 = 1 := by rw [← hφInv2_eq]; exact hφInv_add
  let ImComm : Subgroup (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) :=
    { carrier := { M | ∃ g ∈ commutator PopescuG2, (φ g).1 = M.1 }
      one_mem' := ⟨1, Subgroup.one_mem _, by rw [map_one]; rfl⟩
      mul_mem' := by
        rintro A B ⟨gA, hgA, hAe⟩ ⟨gB, hgB, hBe⟩
        exact ⟨gA * gB, Subgroup.mul_mem _ hgA hgB, by
          rw [map_mul]; change ((φ gA).1 * (φ gB).1) = A.1 * B.1; rw [hAe, hBe]⟩
      inv_mem' := by
        rintro A ⟨gA, hgA, hAe⟩
        refine ⟨gA⁻¹, Subgroup.inv_mem _ hgA, ?_⟩
        have h1 : (φ gA⁻¹).1 * A.1 = 1 := by
          rw [← hAe]; change (φ gA⁻¹ * φ gA).1 = 1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        calc (φ gA⁻¹).1 = (φ gA⁻¹).1 * (A.1 * A⁻¹.1) := by
              rw [show A.1 * A⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel A), Matrix.mul_one]
          _ = ((φ gA⁻¹).1 * A.1) * A⁻¹.1 := by rw [Matrix.mul_assoc]
          _ = A⁻¹.1 := by rw [h1, Matrix.one_mul] }
  have hblock_mem : ∀ X : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), blockDiagSL4 X ∈ ImComm := hblock
  set C2 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; -φInv, 1]
  set C2Inv : Matrix (Fin 2) (Fin 2) (ZMod p) := !![φInv, -φInv; φInv ^ 2, φInv]
  have hC2det : C2 * C2Inv = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [C2, C2Inv, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hφInv_sq
    · ring
    · linear_combination hφInv_sq
  have hC2invC2 : C2Inv * C2 = 1 := by
    apply Matrix.ext; intro r s
    fin_cases r <;> fin_cases s <;>
      simp [C2, C2Inv, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hφInv_sq
    · ring
    · linear_combination hφInv_sq
  set matC : Matrix (Fin 4) (Fin 4) (ZMod p) :=
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, -φInv, 1]
  set matCInv : Matrix (Fin 4) (Fin 4) (ZMod p) :=
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, φInv, -φInv; 0, 0, φInv ^ 2, φInv]
  have hmatC_blk : matC = blockDiagMat4 1 1 C2 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [matC, blockDiagMat4, C2]
  have hmatCInv_blk : matCInv = blockDiagMat4 1 1 C2Inv := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [matCInv, blockDiagMat4, C2Inv]
  have hCCinv : matC * matCInv = 1 := by
    rw [hmatC_blk, hmatCInv_blk, blockDiagMat4_mul, one_mul, hC2det, blockDiagMat4_one]
  have hCinvC : matCInv * matC = 1 := by
    rw [hmatCInv_blk, hmatC_blk, blockDiagMat4_mul, one_mul, hC2invC2, blockDiagMat4_one]
  have hIm_from_K_mul : ∀ (M₁ M₂ N : Matrix.SpecialLinearGroup (Fin 4) (ZMod p)),
      (∃ g ∈ commutator PopescuG2, matCInv * (φ g).1 * matC = M₁.1) →
      (∃ g ∈ commutator PopescuG2, matCInv * (φ g).1 * matC = M₂.1) →
      N.1 = matC * (M₁ * M₂).1 * matCInv → N ∈ ImComm := by
    rintro M₁ M₂ N ⟨g₁, hg₁, h1⟩ ⟨g₂, hg₂, h2⟩ hNeq
    refine ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, ?_⟩
    rw [hNeq, map_mul]
    change (φ g₁).1 * (φ g₂).1 = matC * (M₁.1 * M₂.1) * matCInv
    rw [← h1, ← h2]
    exact Eq.symm (by
      calc matC * ((matCInv * (φ g₁).1 * matC) * (matCInv * (φ g₂).1 * matC)) * matCInv
          = (matC * matCInv) * (φ g₁).1 * (matC * matCInv) * (φ g₂).1 * (matC * matCInv) := by
              simp [Matrix.mul_assoc]
        _ = (φ g₁).1 * (φ g₂).1 := by rw [hCCinv, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one])
  have hIm_23 : ∀ t : ZMod p, trans4 (by decide : (2 : Fin 4) ≠ 3) t ∈ ImComm := by
    intro t
    have h := hblock_mem ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩
    have heq : blockDiagSL4 ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩ =
        trans4 (by decide : (2 : Fin 4) ≠ 3) t := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [blockDiagSL4, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]
    rwa [heq] at h
  have hIm_32 : ∀ t : ZMod p, trans4 (by decide : (3 : Fin 4) ≠ 2) t ∈ ImComm := by
    intro t
    have h := hblock_mem ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩
    have heq : blockDiagSL4 ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩ =
        trans4 (by decide : (3 : Fin 4) ≠ 2) t := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [blockDiagSL4, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]
    rwa [heq] at h
  have hIm_02 : ∀ t : ZMod p, trans4 (by decide : (0 : Fin 4) ≠ 2) t ∈ ImComm := fun t =>
    hIm_from_K_mul (trans4 (by decide : (0 : Fin 4) ≠ 2) t)
      (trans4 (by decide : (0 : Fin 4) ≠ 3) t) _ (hK02 t) (hK03 t)
      (matC_conj_transvections_row0 φInv hφInv_sq t).1
  have hIm_03 : ∀ t : ZMod p, trans4 (by decide : (0 : Fin 4) ≠ 3) t ∈ ImComm := fun t =>
    hIm_from_K_mul (trans4 (by decide : (0 : Fin 4) ≠ 2) (-φInv * t))
      (trans4 (by decide : (0 : Fin 4) ≠ 3) t) _ (hK02 _) (hK03 t)
      (matC_conj_transvections_row0 φInv hφInv_sq t).2
  have hIm_20 : ∀ t : ZMod p, trans4 (by decide : (2 : Fin 4) ≠ 0) t ∈ ImComm := fun t =>
    hIm_from_K_mul (trans4 (by decide : (2 : Fin 4) ≠ 0) (φInv * t))
      (trans4 (by decide : (3 : Fin 4) ≠ 0) (φInv ^ 2 * t)) _ (hK20 _) (hK30 _)
      (matC_conj_transvections_col0 φInv hφInv_sq t).1
  have hIm_30 : ∀ t : ZMod p, trans4 (by decide : (3 : Fin 4) ≠ 0) t ∈ ImComm := fun t =>
    hIm_from_K_mul (trans4 (by decide : (2 : Fin 4) ≠ 0) (-φInv * t))
      (trans4 (by decide : (3 : Fin 4) ≠ 0) (φInv * t)) _ (hK20 _) (hK30 _)
      (matC_conj_transvections_col0 φInv hφInv_sq t).2
  exact ⟨hIm_23, hIm_32, hIm_02, hIm_03, hIm_20, hIm_30⟩

/-- Step 2b of `genus2_mod5_core`: conjugate the six transvection families by `σ_12` to obtain
all 12 elementary transvections and conclude `ImComm = SL_4(ZMod p)`. -/
private lemma genus2_mod5_conj_transvections {p : ℕ} [Fact (Nat.Prime p)]
    (ζ : ZMod p) (hζ4 : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (hblock : let ev := Zeta5.evalHom ζ hζ4
      let φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p) :=
        (Matrix.GeneralLinearGroup.map ev).comp popescuToGL4Zeta5
      ∀ X : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
        ∃ g ∈ commutator PopescuG2, (φ g).1 = (blockDiagSL4 X).1) :
    let ev := Zeta5.evalHom ζ hζ4
    let φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p) :=
      (Matrix.GeneralLinearGroup.map ev).comp popescuToGL4Zeta5
    ∀ M : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
      ∃ g ∈ commutator PopescuG2, (φ g).1 = M.1 := by
  intro ev φ
  obtain ⟨h23, h32, h02, h03, h20, h30⟩ := genus2_mod5_Im_023 ζ hζ4 hblock
  have hev0 : ev ⟨0, 0, 0, 0⟩ = 0 := map_zero ev
  have hev1 : ev ⟨1, 0, 0, 0⟩ = 1 := map_one ev
  let ImComm : Subgroup (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) :=
    { carrier := { M | ∃ g ∈ commutator PopescuG2, (φ g).1 = M.1 }
      one_mem' := ⟨1, Subgroup.one_mem _, by rw [map_one]; rfl⟩
      mul_mem' := by
        rintro A B ⟨gA, hgA, hAe⟩ ⟨gB, hgB, hBe⟩
        exact ⟨gA * gB, Subgroup.mul_mem _ hgA hgB, by
          rw [map_mul]; change ((φ gA).1 * (φ gB).1) = A.1 * B.1; rw [hAe, hBe]⟩
      inv_mem' := by
        rintro A ⟨gA, hgA, hAe⟩
        refine ⟨gA⁻¹, Subgroup.inv_mem _ hgA, ?_⟩
        have h1 : (φ gA⁻¹).1 * A.1 = 1 := by
          rw [← hAe]; change (φ gA⁻¹ * φ gA).1 = 1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        calc (φ gA⁻¹).1 = (φ gA⁻¹).1 * (A.1 * A⁻¹.1) := by
              rw [show A.1 * A⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel A), Matrix.mul_one]
          _ = ((φ gA⁻¹).1 * A.1) * A⁻¹.1 := by rw [Matrix.mul_assoc]
          _ = A⁻¹.1 := by rw [h1, Matrix.one_mul] }
  have hImComm_conj : ∀ (h : PopescuG2) (M N : Matrix.SpecialLinearGroup (Fin 4) (ZMod p)),
      M ∈ ImComm → N.1 = (φ h).1 * M.1 * (φ h)⁻¹.1 → N ∈ ImComm := by
    rintro h M N ⟨g, hg, hge⟩ hNeq
    refine ⟨h * g * h⁻¹, Subgroup.Normal.conj_mem inferInstance g hg h, ?_⟩
    rw [map_mul, map_mul, map_inv]
    change (φ h).1 * (φ g).1 * (φ h)⁻¹.1 = N.1
    rw [hge, ← hNeq]
  have hIm_23 : ∀ t : ZMod p, trans4 (by decide : (2 : Fin 4) ≠ 3) t ∈ ImComm := h23
  have hIm_32 : ∀ t : ZMod p, trans4 (by decide : (3 : Fin 4) ≠ 2) t ∈ ImComm := h32
  have hIm_02 : ∀ t : ZMod p, trans4 (by decide : (0 : Fin 4) ≠ 2) t ∈ ImComm := h02
  have hIm_03 : ∀ t : ZMod p, trans4 (by decide : (0 : Fin 4) ≠ 3) t ∈ ImComm := h03
  have hIm_20 : ∀ t : ZMod p, trans4 (by decide : (2 : Fin 4) ≠ 0) t ∈ ImComm := h20
  have hIm_30 : ∀ t : ZMod p, trans4 (by decide : (3 : Fin 4) ≠ 0) t ∈ ImComm := h30
  -- Conjugate by σ_12 = φ(wSig12) (swapping 0 ↔ 1, fixing 2, 3)!
  set wSig : PopescuG2 := popescuGen .a1 * popescuGen .a2 * popescuGen .d ^ 4 * popescuGen .t
  have hSig_val : (φ wSig).1 =
      !![(0 : ZMod p), 1, 0, 0;
         1, 0, 0, 0;
         0, 0, 1, 0;
         0, 0, 0, 1] := by
    have h1 : (φ wSig).1 = matSig12.map ev := by
      change ((popescuToGL4Zeta5 wSig).1).map ev = _; rw [popescu_word_sig12]
    rw [h1]; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [matSig12, mat4, hev0, hev1]
  have hSig_sq : (φ wSig).1 * (φ wSig).1 = 1 := by
    rw [hSig_val]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hSig_inv : (φ wSig)⁻¹.1 = (φ wSig).1 := by
    have h1 : (φ wSig)⁻¹.1 * (φ wSig).1 = 1 := by
      change ((φ wSig)⁻¹ * φ wSig).1 = 1; rw [inv_mul_cancel]; rfl
    calc (φ wSig)⁻¹.1 = (φ wSig)⁻¹.1 * ((φ wSig).1 * (φ wSig).1) := by rw [hSig_sq, Matrix.mul_one]
      _ = ((φ wSig)⁻¹.1 * (φ wSig).1) * (φ wSig).1 := by rw [Matrix.mul_assoc]
      _ = (φ wSig).1 := by rw [h1, Matrix.one_mul]
  have hIm_12 : ∀ t : ZMod p, trans4 (by decide : (1 : Fin 4) ≠ 2) t ∈ ImComm := by
    intro t
    refine hImComm_conj wSig (trans4 (by decide : (0 : Fin 4) ≠ 2) t) _ (hIm_02 t) ?_
    rw [hSig_inv]
    simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hSig_sq]
    congr 1; apply Matrix.ext; intro r s
    rw [mul_single_mul_apply, hSig_val]
    fin_cases r <;> fin_cases s <;> simp [Matrix.single]
  have hIm_13 : ∀ t : ZMod p, trans4 (by decide : (1 : Fin 4) ≠ 3) t ∈ ImComm := by
    intro t
    refine hImComm_conj wSig (trans4 (by decide : (0 : Fin 4) ≠ 3) t) _ (hIm_03 t) ?_
    rw [hSig_inv]
    simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hSig_sq]
    congr 1; apply Matrix.ext; intro r s
    rw [mul_single_mul_apply, hSig_val]
    fin_cases r <;> fin_cases s <;> simp [Matrix.single]
  have hIm_21 : ∀ t : ZMod p, trans4 (by decide : (2 : Fin 4) ≠ 1) t ∈ ImComm := by
    intro t
    refine hImComm_conj wSig (trans4 (by decide : (2 : Fin 4) ≠ 0) t) _ (hIm_20 t) ?_
    rw [hSig_inv]
    simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hSig_sq]
    congr 1; apply Matrix.ext; intro r s
    rw [mul_single_mul_apply, hSig_val]
    fin_cases r <;> fin_cases s <;> simp [Matrix.single]
  have hIm_31 : ∀ t : ZMod p, trans4 (by decide : (3 : Fin 4) ≠ 1) t ∈ ImComm := by
    intro t
    refine hImComm_conj wSig (trans4 (by decide : (3 : Fin 4) ≠ 0) t) _ (hIm_30 t) ?_
    rw [hSig_inv]
    simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hSig_sq]
    congr 1; apply Matrix.ext; intro r s
    rw [mul_single_mul_apply, hSig_val]
    fin_cases r <;> fin_cases s <;> simp [Matrix.single]
  have hIm_01 : ∀ t : ZMod p, trans4 (by decide : (0 : Fin 4) ≠ 1) t ∈ ImComm := by
    intro t
    rw [← trans4_comm (by decide : (0 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 1)
      (by decide : (0 : Fin 4) ≠ 1) t]
    exact ImComm.mul_mem (ImComm.mul_mem (ImComm.mul_mem (hIm_02 t) (hIm_21 1))
      (ImComm.inv_mem (hIm_02 t))) (ImComm.inv_mem (hIm_21 1))
  have hIm_10 : ∀ t : ZMod p, trans4 (by decide : (1 : Fin 4) ≠ 0) t ∈ ImComm := by
    intro t
    rw [← trans4_comm (by decide : (1 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 0)
      (by decide : (1 : Fin 4) ≠ 0) t]
    exact ImComm.mul_mem (ImComm.mul_mem (ImComm.mul_mem (hIm_12 t) (hIm_20 1))
      (ImComm.inv_mem (hIm_12 t))) (ImComm.inv_mem (hIm_20 1))
  have hIm_top : ImComm = ⊤ := by
    refine sl4_eq_top_of_transvections ImComm fun i j hij t => ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hIm_01 t
    · exact hIm_02 t
    · exact hIm_03 t
    · exact hIm_10 t
    · exact absurd rfl hij
    · exact hIm_12 t
    · exact hIm_13 t
    · exact hIm_20 t
    · exact hIm_21 t
    · exact absurd rfl hij
    · exact hIm_23 t
    · exact hIm_30 t
    · exact hIm_31 t
    · exact hIm_32 t
    · exact absurd rfl hij
  intro M
  have hM : M ∈ ImComm := by rw [hIm_top]; trivial
  exact hM

/-- Core Part 1 construction for prime `p ≡ 1 (mod 5)`: explicit `φ : PopescuG2 →* GL_4(ZMod p)`
sending `a_1` to a non-scalar matrix and `[PopescuG2, PopescuG2]` onto all of `SL_4(ZMod p)`. -/
private lemma genus2_mod5_core {p : ℕ} [Fact (Nat.Prime p)] (hp5 : p % 5 = 1)
    (ζ : ZMod p) (hζ5 : ζ ^ 5 = 1) (hζne : ζ ≠ 1) (hζ4 : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    let ev := Zeta5.evalHom ζ hζ4
    let φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p) :=
      (Matrix.GeneralLinearGroup.map ev).comp popescuToGL4Zeta5
    ¬ IsScalarMat (φ (popescuGen .a1)).1 ∧
    ∀ M : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
      ∃ g ∈ commutator PopescuG2, (φ g).1 = M.1 := by
  obtain ⟨hnonscalar, hblock⟩ := genus2_mod5_blockSL2 hp5 ζ hζ5 hζne hζ4
  exact ⟨hnonscalar, genus2_mod5_conj_transvections ζ hζ4 hblock⟩

/-- Helper: the transpose-inverse duality automorphism `τ(M) = H⁻¹ (M⁻¹)ᵀ H` on `PSL_4(ZMod p)`
is strictly outer whenever `ZMod p` has a primitive 5th root of unity `ζ`. -/
private lemma duality_isOuterAut {p : ℕ} [Fact (Nat.Prime p)]
    (ζ : ZMod p) (hζ5 : ζ ^ 5 = 1) (hζne : ζ ≠ 1)
    (H : Matrix.GeneralLinearGroup (Fin 4) (ZMod p))
    (τ : MulAut (PSL 4 (ZMod p)))
    (hτ_formula : ∀ M N : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
      N.1 = H⁻¹.1 * M⁻¹.1.transpose * H.1 →
      τ (toPSL 4 (ZMod p) M) = toPSL 4 (ZMod p) N) :
    IsOuterAut τ := by
  have hHHinv : H.1 * H⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel H)
  have hHinvH : H⁻¹.1 * H.1 = 1 := congrArg Units.val (inv_mul_cancel H)
  intro q hq
  refine QuotientGroup.induction_on q (fun U hU => ?_) hq
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, zero_pow (by decide : 5 ≠ 0)] at hζ5; exact zero_ne_one hζ5
  have hζ_pows : ζ ≠ 1 ∧ ζ ^ 2 ≠ 1 ∧ ζ ^ 3 ≠ 1 ∧ ζ ^ 4 ≠ 1 := by
    have h2 : ζ ^ 2 ≠ 1 := by
      intro h2; exact hζne (by calc ζ = ζ ^ 5 * (ζ ^ 2)⁻¹ * (ζ ^ 2)⁻¹ := by field_simp [hζ0]
        _ = 1 := by rw [hζ5, h2]; simp)
    have h3 : ζ ^ 3 ≠ 1 := by
      intro h3; exact h2 (by calc ζ ^ 2 = ζ ^ 5 * (ζ ^ 3)⁻¹ := by field_simp [hζ0]
        _ = 1 := by rw [hζ5, h3]; simp)
    have h4 : ζ ^ 4 ≠ 1 := by
      intro h4; exact hζne (by calc ζ = ζ ^ 5 * (ζ ^ 4)⁻¹ := by field_simp [hζ0]
        _ = 1 := by rw [hζ5, h4]; simp)
    exact ⟨hζne, h2, h3, h4⟩
  set M0 : Matrix.SpecialLinearGroup (Fin 4) (ZMod p) :=
    ⟨Matrix.diagonal ![ζ, ζ, 1, ζ ^ 3], by
      rw [Matrix.det_diagonal, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      calc ζ * ζ * 1 * ζ ^ 3 = ζ ^ 5 := by ring
        _ = 1 := hζ5⟩
  have hM0_inv : M0⁻¹.1 = Matrix.diagonal ![ζ ^ 4, ζ ^ 4, 1, ζ ^ 2] := by
    have h1 : Matrix.diagonal ![ζ ^ 4, ζ ^ 4, 1, ζ ^ 2] * M0.1 = 1 := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [M0, Matrix.mul_apply, Matrix.diagonal]
      · calc ζ ^ 4 * ζ = ζ ^ 5 := by ring
          _ = 1 := hζ5
      · calc ζ ^ 4 * ζ = ζ ^ 5 := by ring
          _ = 1 := hζ5
      · calc ζ ^ 2 * ζ ^ 3 = ζ ^ 5 := by ring
          _ = 1 := hζ5
    have hri : M0.1 * M0⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel M0)
    calc M0⁻¹.1 = (Matrix.diagonal ![ζ ^ 4, ζ ^ 4, 1, ζ ^ 2] * M0.1) * M0⁻¹.1 := by
          rw [h1, Matrix.one_mul]
      _ = Matrix.diagonal ![ζ ^ 4, ζ ^ 4, 1, ζ ^ 2] * (M0.1 * M0⁻¹.1) := by rw [Matrix.mul_assoc]
      _ = Matrix.diagonal ![ζ ^ 4, ζ ^ 4, 1, ζ ^ 2] := by rw [hri, Matrix.mul_one]
  let N0 : Matrix.SpecialLinearGroup (Fin 4) (ZMod p) :=
    ⟨H⁻¹.1 * M0⁻¹.1.transpose * H.1, by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, M0⁻¹.2, mul_one, ← Matrix.det_mul,
        hHinvH, Matrix.det_one]⟩
  have hτM0 : τ (toPSL 4 (ZMod p) M0) = toPSL 4 (ZMod p) N0 := hτ_formula M0 N0 rfl
  have heq := congrArg (fun f : MulAut (PSL 4 (ZMod p)) => f (toPSL 4 (ZMod p) M0)) hU
  simp only [MulAut.conj_apply] at heq
  have hUmk : (↑U : PSL 4 (ZMod p)) = toPSL 4 (ZMod p) U := rfl
  rw [hτM0, hUmk, ← map_mul, ← map_inv, ← map_mul] at heq
  have hcent : (U * M0 * U⁻¹)⁻¹ * N0 ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) :=
    (QuotientGroup.eq).mp heq.symm
  rcases (sl4_mem_center_iff _).mp hcent with ⟨lam, hlam⟩
  have hlam_eq : N0.1 = lam • (U.1 * M0.1 * U⁻¹.1) := by
    have h1 : N0 = (U * M0 * U⁻¹) * ((U * M0 * U⁻¹)⁻¹ * N0) := by group
    have h2 := congrArg Subtype.val h1
    change N0.1 = (U.1 * M0.1 * U⁻¹.1) * ((U * M0 * U⁻¹)⁻¹ * N0).1 at h2
    rw [hlam] at h2
    rw [h2]; apply Matrix.ext; intro i j
    simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
  set W : Matrix (Fin 4) (Fin 4) (ZMod p) := H.1 * U.1
  set Winv : Matrix (Fin 4) (Fin 4) (ZMod p) := U⁻¹.1 * H⁻¹.1
  have hWWinv : W * Winv = 1 := by
    calc (H.1 * U.1) * (U⁻¹.1 * H⁻¹.1) = H.1 * (U.1 * U⁻¹.1) * H⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [show U.1 * U⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel U),
          Matrix.mul_one, hHHinv]
  have hWinvW : Winv * W = 1 := by
    calc (U⁻¹.1 * H⁻¹.1) * (H.1 * U.1) = U⁻¹.1 * (H⁻¹.1 * H.1) * U.1 := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hHinvH, Matrix.mul_one]; exact congrArg Subtype.val (inv_mul_cancel U)
  have hM0_conj : M0⁻¹.1 = lam • (W * M0.1 * Winv) := by
    have hdiagT : M0⁻¹.1.transpose = M0⁻¹.1 := by rw [hM0_inv]; exact Matrix.diagonal_transpose _
    have h1 : H⁻¹.1 * M0⁻¹.1 * H.1 = lam • (U.1 * M0.1 * U⁻¹.1) := by
      have hN0 : N0.1 = H⁻¹.1 * M0⁻¹.1.transpose * H.1 := rfl
      rw [hN0, hdiagT] at hlam_eq; exact hlam_eq
    calc M0⁻¹.1 = H.1 * (H⁻¹.1 * M0⁻¹.1 * H.1) * H⁻¹.1 := by
          simp only [Matrix.mul_assoc, hHHinv, Matrix.mul_one]
          rw [← Matrix.mul_assoc H.1 H⁻¹.1, hHHinv, Matrix.one_mul]
      _ = H.1 * (lam • (U.1 * M0.1 * U⁻¹.1)) * H⁻¹.1 := by rw [h1]
      _ = lam • (W * M0.1 * Winv) := by
          simp only [W, Winv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hmul_diag : ∀ (v : Fin 4 → ZMod p) (i : Fin 4),
      (lam • M0.1).mulVec v i = lam * (![ζ, ζ, 1, ζ ^ 3] i * v i) := by
    intro v i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    change lam * ((Matrix.diagonal ![ζ, ζ, 1, ζ ^ 3]).mulVec v i) = _
    rw [Matrix.mulVec_diagonal]
  have heig : ∀ (c : ZMod p) (v : Fin 4 → ZMod p),
      M0⁻¹.1.mulVec v = c • v → (lam • M0.1).mulVec (Winv.mulVec v) = c • (Winv.mulVec v) := by
    intro c v hv
    have h1 : Winv * M0⁻¹.1 = (lam • M0.1) * Winv := by
      rw [hM0_conj, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc Winv * (W * M0.1 * Winv) = (Winv * W) * M0.1 * Winv := by simp [Matrix.mul_assoc]
        _ = M0.1 * Winv := by rw [hWinvW, Matrix.one_mul]
    calc (lam • M0.1).mulVec (Winv.mulVec v)
        = ((lam • M0.1) * Winv).mulVec v := Matrix.mulVec_mulVec _ _ _
      _ = (Winv * M0⁻¹.1).mulVec v := by rw [h1]
      _ = Winv.mulVec (M0⁻¹.1.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Winv.mulVec (c • v) := by rw [hv]
      _ = c • (Winv.mulVec v) := Matrix.mulVec_smul _ _ _
  set v0 := Winv.mulVec ![1, 0, 0, 0]
  set v1 := Winv.mulVec ![0, 1, 0, 0]
  have hv0_eig : (lam • M0.1).mulVec v0 = (ζ ^ 4) • v0 :=
    heig (ζ ^ 4) ![1, 0, 0, 0] (by
      ext i; rw [hM0_inv, Matrix.mulVec_diagonal]; fin_cases i <;> simp)
  have hv1_eig : (lam • M0.1).mulVec v1 = (ζ ^ 4) • v1 :=
    heig (ζ ^ 4) ![0, 1, 0, 0] (by
      ext i; rw [hM0_inv, Matrix.mulVec_diagonal]; fin_cases i <;> simp)
  have hlam_eq_z3 : lam = ζ ^ 3 := by
    by_contra hne
    have hne0 : lam * ζ ≠ ζ ^ 4 := by
      intro h; apply hne
      calc lam = (lam * ζ) * ζ⁻¹ := by field_simp [hζ0]
        _ = ζ ^ 4 * ζ⁻¹ := by rw [h]
        _ = ζ ^ 3 := by field_simp [hζ0]
    have hv_coord : ∀ (v : Fin 4 → ZMod p), (lam • M0.1).mulVec v = (ζ ^ 4) • v →
        v 0 = 0 ∧ v 1 = 0 ∧ (lam ≠ ζ ^ 4 → v 2 = 0) ∧ (lam * ζ ^ 3 ≠ ζ ^ 4 → v 3 = 0) := by
      intro v hv
      have hcoord : ∀ i : Fin 4, (lam * ![ζ, ζ, 1, ζ ^ 3] i - ζ ^ 4) * v i = 0 := by
        intro i
        have e := congrFun hv i
        rw [hmul_diag, Pi.smul_apply, smul_eq_mul] at e
        linear_combination e
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (mul_eq_zero.mp (hcoord 0)).resolve_left (sub_ne_zero.mpr hne0)
      · exact (mul_eq_zero.mp (hcoord 1)).resolve_left (sub_ne_zero.mpr hne0)
      · intro h2
        have hc2 := hcoord 2; simp at hc2
        exact hc2.resolve_left (sub_ne_zero.mpr h2)
      · intro h3
        exact (mul_eq_zero.mp (hcoord 3)).resolve_left (sub_ne_zero.mpr h3)
    obtain ⟨h00, h01, h02, h03⟩ := hv_coord v0 hv0_eig
    obtain ⟨h10, h11, h12, h13⟩ := hv_coord v1 hv1_eig
    have hnotboth : ¬ (lam = ζ ^ 4 ∧ lam * ζ ^ 3 = ζ ^ 4) := by
      rintro ⟨ha, hb⟩; rw [ha] at hb
      have : ζ ^ 4 ≠ 0 := pow_ne_zero 4 hζ0
      exact hζ_pows.2.2.1 (mul_left_cancel₀ this (by linear_combination hb))
    have hdep : ∃ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) ∧ a • v0 + b • v1 = 0 := by
      by_cases h2 : lam = ζ ^ 4
      · have h3 : lam * ζ ^ 3 ≠ ζ ^ 4 := fun h => hnotboth ⟨h2, h⟩
        have h03' := h03 h3; have h13' := h13 h3
        by_cases hv02 : v0 2 = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by ext k; fin_cases k <;> simp [h00, h01, hv02, h03']⟩
        · exact ⟨v1 2, -v0 2, Or.inr (neg_ne_zero.mpr hv02), by
            ext k; fin_cases k <;> simp [h00, h01, h03', h10, h11, h13']; ring⟩
      · have h02' := h02 h2; have h12' := h12 h2
        by_cases hv03 : v0 3 = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by ext k; fin_cases k <;> simp [h00, h01, h02', hv03]⟩
        · exact ⟨v1 3, -v0 3, Or.inr (neg_ne_zero.mpr hv03), by
            ext k; fin_cases k <;> simp [h00, h01, h02', h10, h11, h12']; ring⟩
    rcases hdep with ⟨a, b, hab, hzero⟩
    have hWzero : W.mulVec (a • v0 + b • v1) = 0 := by rw [hzero, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hWzero
    have hWv0 : W.mulVec v0 = ![1, 0, 0, 0] := by
      simp only [v0, Matrix.mulVec_mulVec, hWWinv, Matrix.one_mulVec]
    have hWv1 : W.mulVec v1 = ![0, 1, 0, 0] := by
      simp only [v1, Matrix.mulVec_mulVec, hWWinv, Matrix.one_mulVec]
    rw [hWv0, hWv1] at hWzero
    have ha0 : a = 0 := by have e := congrFun hWzero 0; simpa using e
    have hb0 : b = 0 := by have e := congrFun hWzero 1; simpa using e
    exact hab.elim (fun h => h ha0) (fun h => h hb0)
  set v2 := Winv.mulVec ![0, 0, 1, 0]
  have hv2_eig : (lam • M0.1).mulVec v2 = (1 : ZMod p) • v2 :=
    heig 1 ![0, 0, 1, 0] (by
      ext i; rw [hM0_inv, Matrix.mulVec_diagonal]; fin_cases i <;> simp)
  have hv2_zero : v2 = 0 := by
    ext i
    have e := congrFun hv2_eig i
    rw [hmul_diag, hlam_eq_z3, one_smul] at e
    fin_cases i
    · have h4 : ζ ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr hζ_pows.2.2.2
      have h0 : (ζ ^ 4 - 1) * v2 0 = 0 := by simp at e; linear_combination e
      exact (mul_eq_zero.mp h0).resolve_left h4
    · have h4 : ζ ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr hζ_pows.2.2.2
      have h0 : (ζ ^ 4 - 1) * v2 1 = 0 := by simp at e; linear_combination e
      exact (mul_eq_zero.mp h0).resolve_left h4
    · have h3 : ζ ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hζ_pows.2.2.1
      have h0 : (ζ ^ 3 - 1) * v2 2 = 0 := by simp at e; linear_combination e
      exact (mul_eq_zero.mp h0).resolve_left h3
    · have h1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_pows.1
      have h6 : ζ ^ 3 * ζ ^ 3 = ζ := by
        calc ζ ^ 3 * ζ ^ 3 = ζ ^ 5 * ζ := by ring
          _ = ζ := by rw [hζ5, one_mul]
      have h0 : (ζ - 1) * v2 3 = 0 := by simp at e; linear_combination e - v2 3 * h6
      exact (mul_eq_zero.mp h0).resolve_left h1
  have hWv2 : W.mulVec v2 = ![0, 0, 1, 0] := by
    simp only [v2, Matrix.mulVec_mulVec, hWWinv, Matrix.one_mulVec]
  rw [hv2_zero, Matrix.mulVec_zero] at hWv2
  have e2 := congrFun hWv2 2
  simp at e2

/-- **Proposition 6.3 (`g = 2` unconditional half)** & **`RegistryChallenge` Flagship 1 (`p % 40 = 1`)**:
for every prime `p ≡ 1 (mod 40)`, constructs the twist-nontrivial surjection
`ψ : PopescuG2 ↠ PSL_4(𝔽_p)` and the strictly outer order-2 algebraic duality automorphism `τ`. -/
theorem proof_prop_6_3_g2 :
    ∀ p : ℕ, Nat.Prime p → p % 40 = 1 →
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
          τ (toPSL 4 (ZMod p) M) = toPSL 4 (ZMod p) N) := by
  intro p hp hp40
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp5 : p % 5 = 1 := by omega
  obtain ⟨ζ, hζ5, hζne, hζ4⟩ := exists_zeta5_zmod (p := p) hp5
  set ev := Zeta5.evalHom ζ hζ4
  set φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p) :=
    (Matrix.GeneralLinearGroup.map ev).comp popescuToGL4Zeta5
  obtain ⟨hnonscalar, hsurjSL⟩ := genus2_mod5_core hp5 ζ hζ5 hζne hζ4
  -- For each generator g, extract a 4th root c_g of det(φ(g)) so c_g⁻¹ • φ(g) ∈ SL_4(ZMod p).
  have hgen_lift : ∀ g : PopescuGen, ∃ (c : (ZMod p)ˣ) (M : Matrix.SpecialLinearGroup (Fin 4) (ZMod p)),
      M.1 = c⁻¹.1 • (φ (popescuGen g)).1 := by
    intro g
    have hdet10 : ((φ (popescuGen g)).1.det) ^ 10 = 1 := by
      have hφg : (φ (popescuGen g)).1 = (glGen g).1.map ev := by
        simp only [φ, MonoidHom.comp_apply, popescuToGL4Zeta5_gen]; rfl
      rw [hφg, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_pow, glGen_det_pow_ten g, map_one]
    have hdet_ne : (φ (popescuGen g)).1.det ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide : 10 ≠ 0)] at hdet10; exact zero_ne_one hdet10
    let u : (ZMod p)ˣ := Units.mk0 _ hdet_ne
    have hu10 : u ^ 10 = 1 := Units.ext (by simpa [u] using hdet10)
    obtain ⟨c, hc4⟩ := exists_fourth_root_of_pow_ten hp40 u hu10
    have hc4v : c.1 ^ 4 = (φ (popescuGen g)).1.det := congrArg Units.val hc4
    have hc0 : c.1 ≠ 0 := c.ne_zero
    refine ⟨c, ⟨c⁻¹.1 • (φ (popescuGen g)).1, ?_⟩, rfl⟩
    rw [Matrix.det_smul, Fintype.card_fin, ← hc4v]
    have hci : (c⁻¹ : (ZMod p)ˣ).1 = c.1⁻¹ := Units.val_inv_eq_inv_val c
    rw [hci, inv_pow, inv_mul_cancel₀ (pow_ne_zero 4 hc0)]
  choose cGen slGen hslGen using hgen_lift
  let toPGL := QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 4) (ZMod p)))
  have hpsl_eq_pgl : ∀ g : PopescuGen,
      pslToPGL (toPSL 4 (ZMod p) (slGen g)) = toPGL (φ (popescuGen g)) := by
    intro g
    change QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL (slGen g)) =
      QuotientGroup.mk (φ (popescuGen g))
    rw [QuotientGroup.eq]
    refine gl4_mem_center_of_scalar _ ⟨cGen g, ?_⟩
    have h1 : (Matrix.SpecialLinearGroup.toGL (slGen g))⁻¹.1 * (φ (popescuGen g)).1 =
        Matrix.scalar (Fin 4) (cGen g).1 := by
      have hsl : (Matrix.SpecialLinearGroup.toGL (slGen g)).1 = (cGen g)⁻¹.1 • (φ (popescuGen g)).1 :=
        hslGen g
      have hinv : (Matrix.SpecialLinearGroup.toGL (slGen g))⁻¹.1 *
          (Matrix.SpecialLinearGroup.toGL (slGen g)).1 = 1 := by
        change ((Matrix.SpecialLinearGroup.toGL (slGen g))⁻¹ *
          Matrix.SpecialLinearGroup.toGL (slGen g)).1 = 1
        rw [inv_mul_cancel]; rfl
      rw [hsl, Matrix.mul_smul] at hinv
      have hsc := congrArg (fun X => (cGen g).1 • X) hinv
      simp only [smul_smul, show (cGen g).1 * (cGen g)⁻¹.1 = 1 from
        congrArg Units.val (mul_inv_cancel (cGen g)), one_smul] at hsc
      rw [hsc]; apply Matrix.ext; intro i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    exact h1
  -- Build ψ : PopescuG2 →* PSL_4(ZMod p) via PresentedGroup.toGroup!
  have hrel_psl : ∀ r ∈ popescuRels,
      FreeGroup.lift (fun g => toPSL 4 (ZMod p) (slGen g)) r = 1 := by
    intro r hr
    apply pslToPGL_injective
    rw [map_one]
    have hcomp : pslToPGL.comp (FreeGroup.lift (fun g => toPSL 4 (ZMod p) (slGen g))) =
        FreeGroup.lift (fun g => toPGL (φ (popescuGen g))) := by
      apply FreeGroup.ext_hom
      intro g
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact hpsl_eq_pgl g
    have h1 : pslToPGL (FreeGroup.lift (fun g => toPSL 4 (ZMod p) (slGen g)) r) =
        FreeGroup.lift (fun g => toPGL (φ (popescuGen g))) r :=
      congrFun (congrArg DFunLike.coe hcomp) r
    rw [h1]
    have hcomp2 : (toPGL.comp φ).comp (PresentedGroup.mk (rels := popescuRels)) =
        FreeGroup.lift (fun g => toPGL (φ (popescuGen g))) := by
      apply FreeGroup.ext_hom
      intro g
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      rfl
    have h2 : FreeGroup.lift (fun g => toPGL (φ (popescuGen g))) r =
        toPGL (φ (PresentedGroup.mk (rels := popescuRels) r)) :=
      (congrFun (congrArg DFunLike.coe hcomp2) r).symm
    rw [h2]
    have hr1 : PresentedGroup.mk (rels := popescuRels) r = 1 :=
      (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)
    rw [hr1, map_one, map_one]
  let ψ : PopescuG2 →* PSL 4 (ZMod p) := PresentedGroup.toGroup hrel_psl
  have hψ_gen : ∀ g : PopescuGen, ψ (popescuGen g) = toPSL 4 (ZMod p) (slGen g) :=
    fun g => PresentedGroup.toGroup.of hrel_psl (x := g)
  have hpsl_ψ : ∀ x : PopescuG2, pslToPGL (ψ x) = toPGL (φ x) := by
    have hhom : pslToPGL.comp ψ = toPGL.comp φ := by
      have h1 : (pslToPGL.comp ψ).comp (PresentedGroup.mk (rels := popescuRels)) =
          (toPGL.comp φ).comp (PresentedGroup.mk (rels := popescuRels)) := by
        apply FreeGroup.ext_hom
        intro g
        simp only [MonoidHom.comp_apply]
        change pslToPGL (ψ (popescuGen g)) = toPGL (φ (popescuGen g))
        rw [hψ_gen g, hpsl_eq_pgl g]
      apply MonoidHom.ext; intro x
      refine QuotientGroup.induction_on x (fun w => ?_)
      exact congrFun (congrArg DFunLike.coe h1) w
    intro x
    exact congrFun (congrArg DFunLike.coe hhom) x
  -- Surjectivity of ψ
  have hψ_surj : Function.Surjective ψ := by
    intro y
    refine QuotientGroup.induction_on y (fun M => ?_)
    obtain ⟨g, _, hge⟩ := hsurjSL M
    refine ⟨g, pslToPGL_injective ?_⟩
    rw [hpsl_ψ g]
    change QuotientGroup.mk (φ g) = QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL M)
    congr 1; exact Units.ext hge
  -- Twist-nontriviality ψ(a_1) ≠ 1
  have hψ_a1_ne : ψ (popescuGen .a1) ≠ 1 := by
    intro h1
    rw [hψ_gen .a1] at h1
    have hcent : slGen .a1 ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) :=
      (QuotientGroup.eq_one_iff _).mp h1
    rcases (sl4_mem_center_iff (slGen .a1)).mp hcent with ⟨c, hc⟩
    apply hnonscalar
    refine ⟨(cGen .a1).1 * c, ?_⟩
    have hsl := hslGen .a1
    rw [hc] at hsl
    have hsc := congrArg (fun X => (cGen .a1).1 • X) hsl
    simp only [smul_smul, show (cGen .a1).1 * (cGen .a1)⁻¹.1 = 1 from
      congrArg Units.val (mul_inv_cancel (cGen .a1)), one_smul] at hsc
    rw [← hsc]; apply Matrix.ext; intro i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  -- Build H ∈ GL_4(ZMod p) and duality automorphism τ : MulAut (PSL_4(ZMod p))!
  let H : Matrix.GeneralLinearGroup (Fin 4) (ZMod p) := Matrix.GeneralLinearGroup.map ev glH
  have hH_val : H.1 = matH.map ev := by
    simp [H, Matrix.GeneralLinearGroup.map, RingHom.mapMatrix_apply]
  have hHinv_val : H⁻¹.1 = matHInv.map ev := by
    have h1 : (glH⁻¹).1 = matHInv := glH_inv_val
    change ((Matrix.GeneralLinearGroup.map ev glH)⁻¹).1 = _
    rw [← map_inv]
    change (glH⁻¹).1.map ev = _
    rw [h1]
  have hH_symm : H.1.transpose = H.1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hH_val, matH, mat4]
  have hHinv_symm : H⁻¹.1.transpose = H⁻¹.1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hHinv_val, matHInv, mat4]
  have hHHinv : H.1 * H⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel H)
  have hHinvH : H⁻¹.1 * H.1 = 1 := congrArg Units.val (inv_mul_cancel H)
  let τSL_fun : Matrix.SpecialLinearGroup (Fin 4) (ZMod p) →
      Matrix.SpecialLinearGroup (Fin 4) (ZMod p) := fun M =>
    ⟨H⁻¹.1 * M⁻¹.1.transpose * H.1, by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, M⁻¹.2, mul_one, ← Matrix.det_mul,
        hHinvH, Matrix.det_one]⟩
  have hτSL_inv : ∀ M, τSL_fun (τSL_fun M) = M := by
    intro M
    have hinv_t : (τSL_fun M)⁻¹.1 = H⁻¹.1 * M.1.transpose * H.1 := by
      have hprod : (H⁻¹.1 * M.1.transpose * H.1) * (τSL_fun M).1 = 1 := by
        change (H⁻¹.1 * M.1.transpose * H.1) * (H⁻¹.1 * M⁻¹.1.transpose * H.1) = 1
        calc (H⁻¹.1 * M.1.transpose * H.1) * (H⁻¹.1 * M⁻¹.1.transpose * H.1)
            = H⁻¹.1 * M.1.transpose * (H.1 * H⁻¹.1) * M⁻¹.1.transpose * H.1 := by simp [Matrix.mul_assoc]
          _ = H⁻¹.1 * (M⁻¹.1 * M.1).transpose * H.1 := by
              rw [hHHinv, Matrix.mul_one, Matrix.transpose_mul]; simp [Matrix.mul_assoc]
          _ = 1 := by
              rw [show M⁻¹.1 * M.1 = 1 from congrArg Subtype.val (inv_mul_cancel M),
                Matrix.transpose_one, Matrix.mul_one, hHinvH]
      have hri : (τSL_fun M).1 * (τSL_fun M)⁻¹.1 = 1 :=
        congrArg Subtype.val (mul_inv_cancel (τSL_fun M))
      calc (τSL_fun M)⁻¹.1 = ((H⁻¹.1 * M.1.transpose * H.1) * (τSL_fun M).1) * (τSL_fun M)⁻¹.1 := by
            rw [hprod, Matrix.one_mul]
        _ = (H⁻¹.1 * M.1.transpose * H.1) * ((τSL_fun M).1 * (τSL_fun M)⁻¹.1) := by rw [Matrix.mul_assoc]
        _ = H⁻¹.1 * M.1.transpose * H.1 := by rw [hri, Matrix.mul_one]
    apply Subtype.ext
    change H⁻¹.1 * (τSL_fun M)⁻¹.1.transpose * H.1 = M.1
    rw [hinv_t, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH_symm, hHinv_symm]
    calc H⁻¹.1 * (H.1 * (M.1 * H⁻¹.1)) * H.1
        = (H⁻¹.1 * H.1) * M.1 * (H⁻¹.1 * H.1) := by simp [Matrix.mul_assoc]
      _ = M.1 := by rw [hHinvH, Matrix.one_mul, Matrix.mul_one]
  let τSL : MulAut (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) :=
    { toFun := τSL_fun
      invFun := τSL_fun
      left_inv := hτSL_inv
      right_inv := hτSL_inv
      map_mul' := fun M N => by
        apply Subtype.ext
        change H⁻¹.1 * (M * N)⁻¹.1.transpose * H.1 =
          (H⁻¹.1 * M⁻¹.1.transpose * H.1) * (H⁻¹.1 * N⁻¹.1.transpose * H.1)
        rw [mul_inv_rev]
        change H⁻¹.1 * (N⁻¹.1 * M⁻¹.1).transpose * H.1 = _
        rw [Matrix.transpose_mul]
        exact Eq.symm (by
          calc (H⁻¹.1 * M⁻¹.1.transpose * H.1) * (H⁻¹.1 * N⁻¹.1.transpose * H.1)
              = H⁻¹.1 * M⁻¹.1.transpose * (H.1 * H⁻¹.1) * N⁻¹.1.transpose * H.1 := by
                  simp [Matrix.mul_assoc]
            _ = H⁻¹.1 * (M⁻¹.1.transpose * N⁻¹.1.transpose) * H.1 := by
                  rw [hHHinv, Matrix.mul_one]; simp [Matrix.mul_assoc]) }
  have hτSL_scalar : ∀ (Z : Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) (c : ZMod p),
      Z.1 = Matrix.scalar (Fin 4) c → (τSL Z).1 = Matrix.scalar (Fin 4) c⁻¹ := by
    intro Z c hc
    have hc0 : c ≠ 0 := by
      intro h0; have hd := Z.2; rw [hc, h0] at hd
      simp [Matrix.scalar_apply] at hd
    have hZ_smul : Z.1 = c • (1 : Matrix (Fin 4) (Fin 4) (ZMod p)) := by
      rw [hc]; apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
    have hZinv_smul : Z⁻¹.1 = c⁻¹ • (1 : Matrix (Fin 4) (Fin 4) (ZMod p)) := by
      have h1 : (c⁻¹ • (1 : Matrix (Fin 4) (Fin 4) (ZMod p))) * Z.1 = 1 := by
        rw [hZ_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul,
          Matrix.one_mul]
      have hri : Z.1 * Z⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel Z)
      calc Z⁻¹.1 = ((c⁻¹ • (1 : Matrix (Fin 4) (Fin 4) (ZMod p))) * Z.1) * Z⁻¹.1 := by
            rw [h1, Matrix.one_mul]
        _ = (c⁻¹ • (1 : Matrix (Fin 4) (Fin 4) (ZMod p))) * (Z.1 * Z⁻¹.1) := by rw [Matrix.mul_assoc]
        _ = c⁻¹ • (1 : Matrix (Fin 4) (Fin 4) (ZMod p)) := by rw [hri, Matrix.mul_one]
    change H⁻¹.1 * Z⁻¹.1.transpose * H.1 = Matrix.scalar (Fin 4) c⁻¹
    rw [hZinv_smul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hHinvH]
    apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  have hτSL_center : (Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) (ZMod p))).map τSL.toMonoidHom =
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)) := by
    ext M
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      rw [sl4_mem_center_iff] at hZ ⊢
      rcases hZ with ⟨c, hc⟩
      exact ⟨c⁻¹, hτSL_scalar Z c hc⟩
    · intro hM
      refine ⟨τSL M, ?_, hτSL_inv M⟩
      rw [sl4_mem_center_iff] at hM ⊢
      rcases hM with ⟨c, hc⟩
      exact ⟨c⁻¹, hτSL_scalar M c hc⟩
  let τ : MulAut (PSL 4 (ZMod p)) :=
    QuotientGroup.congr
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)))
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 4) (ZMod p)))
      τSL hτSL_center
  have hτ_mk : ∀ M : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
      τ (toPSL 4 (ZMod p) M) = toPSL 4 (ZMod p) (τSL M) := fun _ => rfl
  have hτ2 : τ * τ = 1 := by
    ext x
    refine QuotientGroup.induction_on x (fun M => ?_)
    change τ (τ (toPSL 4 (ZMod p) M)) = toPSL 4 (ZMod p) M
    rw [hτ_mk, hτ_mk]
    exact congrArg (toPSL 4 (ZMod p)) (hτSL_inv M)
  have hτ_formula : ∀ M N : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
      N.1 = H.1⁻¹ * M.1⁻¹.transpose * H.1 →
      τ (toPSL 4 (ZMod p) M) = toPSL 4 (ZMod p) N := by
    intro M N hN
    rw [hτ_mk]; congr 1; apply Subtype.ext
    have hHinv_eq : H.1⁻¹ = H⁻¹.1 := Matrix.inv_eq_left_inv hHinvH
    have hMinv_eq : M.1⁻¹ = M⁻¹.1 := Matrix.inv_eq_left_inv (congrArg Subtype.val (inv_mul_cancel M))
    change H⁻¹.1 * M⁻¹.1.transpose * H.1 = N.1
    rw [hN, hHinv_eq, hMinv_eq]
  -- Verify τ(ψ(g)) = (ψ(g))⁻¹ on all 6 generators via glGen_duality!
  have hτ_gens : ∀ g : PopescuGen, τ (ψ (popescuGen g)) = (ψ (popescuGen g))⁻¹ := by
    intro g
    rw [hψ_gen g, hτ_mk, ← map_inv]
    congr 1; apply Subtype.ext
    have hdual : H⁻¹.1 * (φ (popescuGen g))⁻¹.1.transpose * H.1 = (φ (popescuGen g))⁻¹.1 := by
      have hd := congrArg (fun M => M.map ev) (glGen_duality g)
      simpa [hH_val, hHinv_val, φ, Matrix.GeneralLinearGroup.map, Matrix.map_mul,
        Matrix.transpose_map] using hd
    have hsl_inv : (slGen g)⁻¹.1 = (cGen g).1 • (φ (popescuGen g))⁻¹.1 := by
      have h1 : ((cGen g).1 • (φ (popescuGen g))⁻¹.1) * (slGen g).1 = 1 := by
        rw [hslGen g, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          show (cGen g).1 * (cGen g)⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel (cGen g)),
          one_smul]
        exact congrArg Units.val (inv_mul_cancel (φ (popescuGen g)))
      have hri : (slGen g).1 * (slGen g)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (slGen g))
      calc (slGen g)⁻¹.1 = (((cGen g).1 • (φ (popescuGen g))⁻¹.1) * (slGen g).1) * (slGen g)⁻¹.1 := by
            rw [h1, Matrix.one_mul]
        _ = ((cGen g).1 • (φ (popescuGen g))⁻¹.1) * ((slGen g).1 * (slGen g)⁻¹.1) := by
            rw [Matrix.mul_assoc]
        _ = (cGen g).1 • (φ (popescuGen g))⁻¹.1 := by rw [hri, Matrix.mul_one]
    change H⁻¹.1 * (slGen g)⁻¹.1.transpose * H.1 = (slGen g)⁻¹.1
    rw [hsl_inv, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, hdual]
  -- Prove IsOuterAut τ using M0 = diag(ζ, ζ, 1, ζ^3) ∈ SL_4(ZMod p)!
  have hτ_outer : IsOuterAut τ :=
    duality_isOuterAut ζ hζ5 hζne H τ (fun M N hN => by
      rw [hτ_mk]; congr 1; exact Subtype.ext hN.symm)
  exact ⟨ψ, τ, H, hψ_surj, hψ_a1_ne, hτ2, hτ_outer, hτ_gens, hτ_formula⟩

/-- **Theorem 6.2** (Elementary genus-2 Fibonacci theorem — 100% unconditional on `PopescuG2`). -/
theorem proof_thm_6_2_tqft_g2 :
    (∀ p : ℕ, Nat.Prime p → p % 5 = 1 →
      ∃ φ : PopescuG2 →* Matrix.GeneralLinearGroup (Fin 4) (ZMod p),
        ¬ IsScalarMat (φ (popescuGen .a1)).1 ∧
        ∀ M : Matrix.SpecialLinearGroup (Fin 4) (ZMod p),
          ∃ g ∈ commutator PopescuG2, (φ g).1 = M.1) ∧
    (∀ p : ℕ, Nat.Prime p → p % 40 = 1 →
      ∃ ψ : PopescuG2 →* PSL 4 (ZMod p),
        Function.Surjective ψ ∧ ψ (popescuGen .a1) ≠ 1) := by
  constructor
  · intro p hp hp5
    have : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨ζ, hζ5, hζne, hζ4⟩ := exists_zeta5_zmod (p := p) hp5
    exact ⟨_, genus2_mod5_core hp5 ζ hζ5 hζne hζ4⟩
  · intro p hp hp40
    obtain ⟨ψ, _, _, hsurj, hne, _, _, _, _⟩ := proof_prop_6_3_g2 p hp hp40
    exact ⟨ψ, hsurj, hne⟩

end Genus2Proof

end Handlebody081.TQFT

end
