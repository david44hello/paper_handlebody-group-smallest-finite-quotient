/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Handlebody081.Defs.ExternalHypotheses
public import Handlebody081.Algebra.SAutPerfection
public import Handlebody081.Algebra.LowGenus
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing

/-!
# Centralizer Engine, Minimal Permutation Degree, and Orthogonal Reflections

Proves:
- Lemma 3.3 (`lem_3_3_codim1_kill_proved`): 7-conjugate lantern codimension-1 odd orthogonal
  reflection obstruction (`N ≥ 8`, `(2 : F) ≠ 0`);
- Unconditional `PSL_2(𝔽_q)` abelian/dihedral element centralizer theorem (`q ≥ 4`);
- Lemma 3.1 (`lem_3_1_centralizer_engine_proved`): lantern distinctness, `3g - 3` commuting
  conjugates, non-abelian/non-dihedral centralizer, and self-closed inductive centralizer (`g ≥ 4`);
- Theorem 1.3 (`thm_1_3_perm_deg_proved`): exact `M_b(3) = 7`, `M_b(4) = 8` (via `A_8 ≃* SL_4(2)`),
  twist-nontrivial doubling `|Ω| ≥ 2 M_1(g - 1)`, and lower bounds `b(g)` and `2^⌊(g - 1)/2⌋`.
-/

@[expose] public section

namespace Handlebody081.Algebra

open Handlebody081

/-- Standard formula `2 * |A_n| = n!` for `n ≥ 2`. -/
lemma two_mul_card_alternatingGroup_fin (n : ℕ) (hn : 2 ≤ n) :
    2 * Fintype.card (alternatingGroup (Fin n)) = n.factorial := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩,
        Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩
  have eQ : (Equiv.Perm (Fin n) ⧸ Equiv.Perm.sign.ker) ≃* ℤˣ :=
    QuotientGroup.quotientKerEquivOfSurjective Equiv.Perm.sign hsurj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Equiv.Perm.sign (α := Fin n)).ker
  have hcardU : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hcardQ : Nat.card (Equiv.Perm (Fin n) ⧸ Equiv.Perm.sign.ker) = 2 := by
    rw [Nat.card_congr eQ.toEquiv, hcardU]
  have hker_eq : (Equiv.Perm.sign (α := Fin n)).ker = alternatingGroup (Fin n) := rfl
  rw [hcardQ, hker_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hlag
  exact hlag.symm

/-! ## Section 1: Lemma 3.3 — Lantern Codimension-1 Obstruction -/

section Codim1Kill

private lemma finrank_range_neg_eq {F : Type} [Field F] {N : ℕ} (M : Matrix (Fin N) (Fin N) F) :
    Module.finrank F (LinearMap.range (Matrix.toLin' (-M))) =
      Module.finrank F (LinearMap.range (Matrix.toLin' M)) := by
  have h : LinearMap.range (Matrix.toLin' (-M)) = LinearMap.range (Matrix.toLin' M) := by
    ext v
    simp only [LinearMap.mem_range, Matrix.toLin'_apply, Matrix.neg_mulVec]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨-w, by rw [Matrix.mulVec_neg, hw]⟩
    · rintro ⟨w, hw⟩
      exact ⟨-w, by rw [Matrix.mulVec_neg, neg_neg, hw]⟩
  rw [h]

private lemma finrank_range_mul_sub_one_le {F : Type} [Field F] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) F) :
    Module.finrank F (LinearMap.range (Matrix.toLin' (A * B - 1))) ≤
      Module.finrank F (LinearMap.range (Matrix.toLin' (A - 1))) +
        Module.finrank F (LinearMap.range (Matrix.toLin' (B - 1))) := by
  set S : Submodule F (Fin N → F) := LinearMap.range (Matrix.toLin' (A - 1))
  set T : Submodule F (Fin N → F) := (LinearMap.range (Matrix.toLin' (B - 1))).map (Matrix.toLin' A)
  have hsub : LinearMap.range (Matrix.toLin' (A * B - 1)) ≤ S ⊔ T := by
    rintro v ⟨w, rfl⟩
    have hsplit : Matrix.toLin' (A * B - 1) w =
        Matrix.toLin' (A - 1) w + Matrix.toLin' A (Matrix.toLin' (B - 1) w) := by
      simp only [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec]
      abel
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨Matrix.toLin' (B - 1) w, ⟨w, rfl⟩, rfl⟩
  calc Module.finrank F (LinearMap.range (Matrix.toLin' (A * B - 1)))
      ≤ Module.finrank F (S ⊔ T : Submodule F (Fin N → F)) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank F S + Module.finrank F T := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq S T
        omega
    _ ≤ Module.finrank F (LinearMap.range (Matrix.toLin' (A - 1))) +
          Module.finrank F (LinearMap.range (Matrix.toLin' (B - 1))) :=
        Nat.add_le_add_left (Submodule.finrank_map_le _ _) _

private lemma finrank_range_add_one_le_one_of_isConj {F : Type} [Field F] {N : ℕ}
    {x1 y : Matrix.GeneralLinearGroup (Fin N) F}
    (hinv : x1 * x1 = 1)
    (hdim : Module.finrank F (LinearMap.ker (Matrix.toLin' (x1.1 - 1))) = 1)
    (hconj : IsConj x1 y) :
    Module.finrank F (LinearMap.range (Matrix.toLin' ((-y.1) - 1))) ≤ 1 := by
  have hrange1 : LinearMap.range (Matrix.toLin' (x1.1 + 1)) ≤
      LinearMap.ker (Matrix.toLin' (x1.1 - 1)) := by
    rintro v ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    have hsq : x1.1 * x1.1 = 1 := congrArg Units.val hinv
    have hprod : (x1.1 - 1) * (x1.1 + 1) = 0 := by
      calc (x1.1 - 1) * (x1.1 + 1) = x1.1 * x1.1 - 1 := by noncomm_ring
        _ = 0 := by rw [hsq, sub_self]
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hprod, Matrix.zero_mulVec]
  have hle1 : Module.finrank F (LinearMap.range (Matrix.toLin' (x1.1 + 1))) ≤ 1 := by
    calc Module.finrank F (LinearMap.range (Matrix.toLin' (x1.1 + 1)))
        ≤ Module.finrank F (LinearMap.ker (Matrix.toLin' (x1.1 - 1))) :=
          Submodule.finrank_mono hrange1
      _ = 1 := hdim
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have hmat : (-y.1) - 1 = -(g.1 * (x1.1 + 1) * g⁻¹.1) := by
    have hgg : g.1 * g⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel g)
    have hyval : y.1 = g.1 * x1.1 * g⁻¹.1 := by
      have := congrArg Units.val hg.symm
      simpa using this
    rw [hyval]
    calc -(g.1 * x1.1 * g⁻¹.1) - 1
        = -(g.1 * x1.1 * g⁻¹.1) - (g.1 * 1 * g⁻¹.1) := by rw [mul_one, hgg]
      _ = -(g.1 * (x1.1 + 1) * g⁻¹.1) := by noncomm_ring
  rw [hmat, finrank_range_neg_eq]
  have hsub : LinearMap.range (Matrix.toLin' (g.1 * (x1.1 + 1) * g⁻¹.1)) ≤
      (LinearMap.range (Matrix.toLin' (x1.1 + 1))).map (Matrix.toLin' g.1) := by
    rintro v ⟨w, rfl⟩
    refine ⟨Matrix.toLin' (x1.1 + 1) (Matrix.toLin' g⁻¹.1 w), ⟨Matrix.toLin' g⁻¹.1 w, rfl⟩, ?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  calc Module.finrank F (LinearMap.range (Matrix.toLin' (g.1 * (x1.1 + 1) * g⁻¹.1)))
      ≤ Module.finrank F ((LinearMap.range (Matrix.toLin' (x1.1 + 1))).map (Matrix.toLin' g.1)) :=
        Submodule.finrank_mono hsub
    _ ≤ Module.finrank F (LinearMap.range (Matrix.toLin' (x1.1 + 1))) :=
        Submodule.finrank_map_le _ _
    _ ≤ 1 := hle1

/-- **Lemma 3.3 proved**: 7-conjugate lantern codimension-1 odd orthogonal reflection obstruction. -/
theorem lem_3_3_codim1_kill_proved (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (N : ℕ) (hN : 8 ≤ N)
    (x1 xa xb xc xd xx xy xz : Matrix.GeneralLinearGroup (Fin N) F)
    (hinv : x1 * x1 = 1)
    (hdim : Module.finrank F (LinearMap.ker (Matrix.toLin' (x1.1 - 1))) = 1)
    (ha : IsConj x1 xa) (hb : IsConj x1 xb) (hc : IsConj x1 xc) (hd : IsConj x1 xd)
    (hx : IsConj x1 xx) (hy : IsConj x1 xy) (hz : IsConj x1 xz) :
    xa * xb * xc * xd ≠ xx * xy * xz := by
  intro heq
  set ra : Matrix (Fin N) (Fin N) F := -xa.1
  set rb : Matrix (Fin N) (Fin N) F := -xb.1
  set rc : Matrix (Fin N) (Fin N) F := -xc.1
  set rd : Matrix (Fin N) (Fin N) F := -xd.1
  set rx : Matrix (Fin N) (Fin N) F := -xx.1
  set ry : Matrix (Fin N) (Fin N) F := -xy.1
  set rz : Matrix (Fin N) (Fin N) F := -xz.1
  have hra : Module.finrank F (LinearMap.range (Matrix.toLin' (ra - 1))) ≤ 1 :=
    finrank_range_add_one_le_one_of_isConj hinv hdim ha
  have hrb : Module.finrank F (LinearMap.range (Matrix.toLin' (rb - 1))) ≤ 1 :=
    finrank_range_add_one_le_one_of_isConj hinv hdim hb
  have hrc : Module.finrank F (LinearMap.range (Matrix.toLin' (rc - 1))) ≤ 1 :=
    finrank_range_add_one_le_one_of_isConj hinv hdim hc
  have hrd : Module.finrank F (LinearMap.range (Matrix.toLin' (rd - 1))) ≤ 1 :=
    finrank_range_add_one_le_one_of_isConj hinv hdim hd
  have hrx : Module.finrank F (LinearMap.range (Matrix.toLin' (rx - 1))) ≤ 1 :=
    finrank_range_add_one_le_one_of_isConj hinv hdim hx
  have hry : Module.finrank F (LinearMap.range (Matrix.toLin' (ry - 1))) ≤ 1 :=
    finrank_range_add_one_le_one_of_isConj hinv hdim hy
  have hrz : Module.finrank F (LinearMap.range (Matrix.toLin' (rz - 1))) ≤ 1 :=
    finrank_range_add_one_le_one_of_isConj hinv hdim hz
  set M : Matrix (Fin N) (Fin N) F := ra * rb * rc * rd
  have hM_left : Module.finrank F (LinearMap.range (Matrix.toLin' (M - 1))) ≤ 4 := by
    have h1 := finrank_range_mul_sub_one_le (ra * rb * rc) rd
    have h2' := finrank_range_mul_sub_one_le (ra * rb) rc
    have h3 := finrank_range_mul_sub_one_le ra rb
    change Module.finrank F (LinearMap.range (Matrix.toLin' (ra * rb * rc * rd - 1))) ≤ 4
    omega
  have hM_eq_neg : M = -(rx * ry * rz) := by
    have hval : (xa * xb * xc * xd).1 = (xx * xy * xz).1 := congrArg Units.val heq
    simp only [Units.val_mul] at hval
    have hL : M = xa.1 * xb.1 * xc.1 * xd.1 := by simp only [M, ra, rb, rc, rd]; noncomm_ring
    have hR : -(rx * ry * rz) = xx.1 * xy.1 * xz.1 := by simp only [rx, ry, rz]; noncomm_ring
    rw [hL, hR, hval]
  have hM_right : Module.finrank F (LinearMap.range (Matrix.toLin' (M + 1))) ≤ 3 := by
    have hrew : M + 1 = -(rx * ry * rz - 1) := by
      rw [hM_eq_neg]; abel
    rw [hrew, finrank_range_neg_eq]
    have h1 := finrank_range_mul_sub_one_le (rx * ry) rz
    have h2' := finrank_range_mul_sub_one_le rx ry
    omega
  have hN_dim : Module.finrank F (Fin N → F) = N := by simp
  have hrk1 : Module.finrank F (LinearMap.range (Matrix.toLin' (M - 1))) +
      Module.finrank F (LinearMap.ker (Matrix.toLin' (M - 1))) = N := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (M - 1))
    rwa [hN_dim] at h
  have hrk2 : Module.finrank F (LinearMap.range (Matrix.toLin' (M + 1))) +
      Module.finrank F (LinearMap.ker (Matrix.toLin' (M + 1))) = N := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (M + 1))
    rwa [hN_dim] at h
  have hinf : LinearMap.ker (Matrix.toLin' (M - 1)) ⊓ LinearMap.ker (Matrix.toLin' (M + 1)) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at hv1
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec] at hv2
    rw [hv1] at hv2
    have hv_two : (2 : F) • v = 0 := by
      rw [two_smul]; exact hv2
    rw [Submodule.mem_bot]
    exact (smul_eq_zero.mp hv_two).resolve_left h2
  have hsum : Module.finrank F (LinearMap.ker (Matrix.toLin' (M - 1))) +
      Module.finrank F (LinearMap.ker (Matrix.toLin' (M + 1))) ≤ N := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (Matrix.toLin' (M - 1))) (LinearMap.ker (Matrix.toLin' (M + 1)))
    rw [hinf, finrank_bot, add_zero] at h
    rw [← h]
    calc Module.finrank F (LinearMap.ker (Matrix.toLin' (M - 1)) ⊔
            LinearMap.ker (Matrix.toLin' (M + 1)) : Submodule F (Fin N → F))
        ≤ Module.finrank F (Fin N → F) := Submodule.finrank_le _
      _ = N := hN_dim
  generalize Module.finrank F (LinearMap.range (Matrix.toLin' (M - 1))) = r1 at hM_left hrk1
  generalize Module.finrank F (LinearMap.range (Matrix.toLin' (M + 1))) = r2 at hM_right hrk2
  generalize Module.finrank F (LinearMap.ker (Matrix.toLin' (M - 1))) = k1 at hrk1 hsum
  generalize Module.finrank F (LinearMap.ker (Matrix.toLin' (M + 1))) = k2 at hrk2 hsum
  omega

end Codim1Kill

/-! ## Section 2: Unconditional `PSL_2(𝔽_q)` Centralizer Theorem -/

section PSL2Centralizers

private lemma sl_mul_inv_val {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin n) R) : M.1 * M⁻¹.1 = 1 := by
  change M.1 * M.1.adjugate = 1
  rw [Matrix.mul_adjugate, M.2, one_smul]

private lemma sl_inv_mul_val {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin n) R) : M⁻¹.1 * M.1 = 1 := by
  change M.1.adjugate * M.1 = 1
  rw [Matrix.adjugate_mul, M.2, one_smul]

/-- The center of `SL_2(K)` over a field `K` consists precisely of scalar matrices `±I`. -/
lemma mem_center_sl2_iff {K : Type*} [Field K] (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) ↔
      ∃ c : K, c * c = 1 ∧ A.1 = Matrix.scalar (Fin 2) c := by
  constructor
  · intro hA
    rw [Subgroup.mem_center_iff] at hA
    let E01 : Matrix.SpecialLinearGroup (Fin 2) K :=
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    let E10 : Matrix.SpecialLinearGroup (Fin 2) K :=
      ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
    have h1 : E01.1 * A.1 = A.1 * E01.1 := congrArg Subtype.val (hA E01)
    have h2 : E10.1 * A.1 = A.1 * E10.1 := congrArg Subtype.val (hA E10)
    have h1_00 := congrFun (congrFun h1 0) 0
    have h1_01 := congrFun (congrFun h1 0) 1
    have h2_00 := congrFun (congrFun h2 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E01, E10, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1_00 h1_01 h2_00
    have h10 : A.1 1 0 = 0 := by linear_combination h1_00
    have h01 : A.1 0 1 = 0 := by linear_combination -h2_00
    have hdiag : A.1 0 0 = A.1 1 1 := by linear_combination -h1_01
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
      have hd : A.1.det = 1 := A.2
      rwa [Matrix.det_fin_two] at hd
    refine ⟨A.1 0 0, ?_, ?_⟩
    · rw [← hdiag, h01, h10] at hdet; linear_combination hdet
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01, h10, hdiag]
  · rintro ⟨c, -, hsc⟩
    rw [Subgroup.mem_center_iff]
    intro B
    apply Subtype.ext
    change B.1 * A.1 = A.1 * B.1
    rw [hsc]
    exact (Matrix.scalar_commute c (fun _ => mul_comm c _) B.1).symm

/-- Any `2 × 2` matrix commuting with a non-scalar matrix `A` lies in `K[A] = {αI + βA}`. -/
private lemma mat2_comm_mem_span {K : Type*} [Field K]
    (A B : Matrix (Fin 2) (Fin 2) K)
    (hns : ¬ IsScalarMat A) (hcomm : B * A = A * B) :
    ∃ α β : K, B = α • (1 : Matrix (Fin 2) (Fin 2) K) + β • A := by
  have h00 := congrFun (congrFun hcomm 0) 0
  have h01 := congrFun (congrFun hcomm 0) 1
  have h10 := congrFun (congrFun hcomm 1) 0
  have h11 := congrFun (congrFun hcomm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  by_cases hb : A 0 1 ≠ 0
  · refine ⟨B 0 0 - A 0 0 * (B 0 1 / A 0 1), B 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp [hb]; ring
    · field_simp [hb]
    · field_simp [hb]; linear_combination -h00
    · field_simp [hb]; linear_combination -h01
  · push Not at hb
    by_cases hc : A 1 0 ≠ 0
    · refine ⟨B 0 0 - A 0 0 * (B 1 0 / A 1 0), B 1 0 / A 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · field_simp [hc]; ring
      · field_simp [hc]; linear_combination h00
      · field_simp [hc]
      · field_simp [hc]; linear_combination h10
    · push Not at hc
      have hne : A 0 0 ≠ A 1 1 := by
        intro heq
        apply hns
        refine ⟨A 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, hb, hc, heq]
      have hB01 : B 0 1 = 0 := by
        have : B 0 1 * (A 1 1 - A 0 0) = 0 := by
          rw [hb] at h01; linear_combination h01
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne.symm)
      have hB10 : B 1 0 = 0 := by
        have : B 1 0 * (A 0 0 - A 1 1) = 0 := by
          rw [hc] at h10; linear_combination h10
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
      have hd : A 1 1 - A 0 0 ≠ 0 := sub_ne_zero.mpr hne.symm
      refine ⟨B 0 0 - A 0 0 * ((B 1 1 - B 0 0) / (A 1 1 - A 0 0)),
        (B 1 1 - B 0 0) / (A 1 1 - A 0 0), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, hB01, hB10]
      · field_simp [hd]; ring
      · field_simp [hd]; ring

/-- Quadratic field extension `K[i]` with `i² = -1` when `-1` is not a square in `K`. -/
private structure GaussExt (K : Type*) where
  re : K
  im : K
  deriving DecidableEq

private def gaussExtEquiv (K : Type*) : GaussExt K ≃ K × K where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance gaussExtFintype (K : Type*) [Fintype K] : Fintype (GaussExt K) :=
  Fintype.ofEquiv (K × K) (gaussExtEquiv K).symm

private instance gaussExtZero {K : Type*} [Zero K] : Zero (GaussExt K) := ⟨⟨0, 0⟩⟩
private instance gaussExtOne {K : Type*} [Zero K] [One K] : One (GaussExt K) := ⟨⟨1, 0⟩⟩
private instance gaussExtAdd {K : Type*} [Add K] : Add (GaussExt K) :=
  ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
private instance gaussExtNeg {K : Type*} [Neg K] : Neg (GaussExt K) :=
  ⟨fun a => ⟨-a.re, -a.im⟩⟩
private instance gaussExtSub {K : Type*} [Sub K] : Sub (GaussExt K) :=
  ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
private instance gaussExtMul {K : Type*} [Add K] [Sub K] [Mul K] : Mul (GaussExt K) :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

private instance gaussExtCommRing {K : Type*} [Field K] : CommRing (GaussExt K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    cases a; cases b; cases c
    change GaussExt.mk ((_ + _) + _) ((_ + _) + _) = GaussExt.mk (_ + (_ + _)) (_ + (_ + _))
    congr 1 <;> ring
  zero_add a := by
    cases a; change GaussExt.mk (0 + _) (0 + _) = GaussExt.mk _ _; congr 1 <;> ring
  add_zero a := by
    cases a; change GaussExt.mk (_ + 0) (_ + 0) = GaussExt.mk _ _; congr 1 <;> ring
  add_comm a b := by
    cases a; cases b; change GaussExt.mk (_ + _) (_ + _) = GaussExt.mk (_ + _) (_ + _); congr 1 <;> ring
  neg_add_cancel a := by
    cases a; change GaussExt.mk (-_ + _) (-_ + _) = GaussExt.mk 0 0; congr 1 <;> ring
  sub_eq_add_neg a b := by
    cases a; cases b; change GaussExt.mk (_ - _) (_ - _) = GaussExt.mk (_ + -_) (_ + -_); congr 1 <;> ring
  mul_assoc a b c := by
    cases a; cases b; cases c
    change GaussExt.mk ((_ * _ - _ * _) * _ - (_ * _ + _ * _) * _) ((_ * _ - _ * _) * _ + (_ * _ + _ * _) * _) =
      GaussExt.mk (_ * (_ * _ - _ * _) - _ * (_ * _ + _ * _)) (_ * (_ * _ + _ * _) + _ * (_ * _ - _ * _))
    congr 1 <;> ring
  one_mul a := by
    cases a; change GaussExt.mk (1 * _ - 0 * _) (1 * _ + 0 * _) = GaussExt.mk _ _; congr 1 <;> ring
  mul_one a := by
    cases a; change GaussExt.mk (_ * 1 - _ * 0) (_ * 0 + _ * 1) = GaussExt.mk _ _; congr 1 <;> ring
  left_distrib a b c := by
    cases a; cases b; cases c
    change GaussExt.mk (_ * (_ + _) - _ * (_ + _)) (_ * (_ + _) + _ * (_ + _)) =
      GaussExt.mk ((_ * _ - _ * _) + (_ * _ - _ * _)) ((_ * _ + _ * _) + (_ * _ + _ * _))
    congr 1 <;> ring
  right_distrib a b c := by
    cases a; cases b; cases c
    change GaussExt.mk ((_ + _) * _ - (_ + _) * _) ((_ + _) * _ + (_ + _) * _) =
      GaussExt.mk ((_ * _ - _ * _) + (_ * _ - _ * _)) ((_ * _ + _ * _) + (_ * _ + _ * _))
    congr 1 <;> ring
  zero_mul a := by
    cases a; change GaussExt.mk (0 * _ - 0 * _) (0 * _ + 0 * _) = GaussExt.mk 0 0; congr 1 <;> ring
  mul_zero a := by
    cases a; change GaussExt.mk (_ * 0 - _ * 0) (_ * 0 + _ * 0) = GaussExt.mk 0 0; congr 1 <;> ring
  mul_comm a b := by
    cases a; cases b; change GaussExt.mk (_ * _ - _ * _) (_ * _ + _ * _) = GaussExt.mk (_ * _ - _ * _) (_ * _ + _ * _)
    congr 1 <;> ring

private lemma gaussExtIsDomain {K : Type*} [Field K]
    (hnsq : ∀ x : K, x * x ≠ -1) : IsDomain (GaussExt K) := by
  have : Nontrivial (GaussExt K) :=
    ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg GaussExt.re h)⟩⟩
  have hmul : ∀ a b : GaussExt K, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    have hre : a.re * b.re - a.im * b.im = 0 := congrArg GaussExt.re hab
    have him : a.re * b.im + a.im * b.re = 0 := congrArg GaussExt.im hab
    have hnorm : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) = 0 := by
      have : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) =
          (a.re * b.re - a.im * b.im) ^ 2 + (a.re * b.im + a.im * b.re) ^ 2 := by ring
      rw [this, hre, him]; ring
    have hzero : ∀ z : GaussExt K, z.re * z.re + z.im * z.im = 0 → z = 0 := by
      intro z hz
      by_cases hi : z.im = 0
      · have hr : z.re = 0 := by
          rw [hi, mul_zero, add_zero] at hz
          exact mul_self_eq_zero.mp hz
        cases z; dsimp at hr hi; subst hr; subst hi; rfl
      · exfalso
        have hsq : (z.re / z.im) * (z.re / z.im) = -1 := by
          field_simp [hi]; linear_combination hz
        exact hnsq (z.re / z.im) hsq
    rcases mul_eq_zero.mp hnorm with ha | hb
    · exact Or.inl (hzero a ha)
    · exact Or.inr (hzero b hb)
  have : NoZeroDivisors (GaussExt K) := ⟨fun h => hmul _ _ h⟩
  exact NoZeroDivisors.to_isDomain (GaussExt K)

/-- Any finite group having a cyclic index-2 subgroup inverted by an outer involution is dihedral. -/
lemma isDihedralGroup_of_cyclic_index2 {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [IsCyclic H] (s : G)
    (hs_not : s ∉ H) (hs2 : s * s = 1)
    (hcov : ∀ x : G, x ∈ H ∨ s * x ∈ H)
    (hinv : ∀ h ∈ H, s * h * s⁻¹ = h⁻¹) :
    IsDihedralGroup G := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  set m : ℕ := Fintype.card H
  have hm_pos : 0 < m := Fintype.card_pos
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hord : orderOf g.1 = m := by
    rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hgm : g.1 ^ m = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one g.1
  have hmem_pow : ∀ h : H, ∃ k : ZMod m, g.1 ^ k.val = h.1 := by
    intro h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg h)
    have hgn : g.1 ^ n = h.1 := by
      have := congrArg Subtype.val hn
      simpa using this
    refine ⟨(n : ZMod m), ?_⟩
    rw [← hgn]
    have hmod : (n : ℤ) % (m : ℤ) = ((n : ZMod m).val : ℤ) := by
      rw [ZMod.val_intCast]
    have hpow : g.1 ^ (n : ℤ) = g.1 ^ ((n : ℤ) % (m : ℤ)) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n m]
      rw [zpow_add, zpow_mul, zpow_natCast, hgm, one_zpow, mul_one]
    rw [hpow, hmod, zpow_natCast]
  have hpow_zmod_add : ∀ a b : ZMod m, g.1 ^ (a + b).val = g.1 ^ a.val * g.1 ^ b.val := by
    intro a b
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) m
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hgm, one_pow, one_mul]
  have hpow_zmod_neg : ∀ a : ZMod m, g.1 ^ (-a).val = (g.1 ^ a.val)⁻¹ := by
    intro a
    apply eq_inv_of_mul_eq_one_left
    rw [← hpow_zmod_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  have hpow_zmod_sub : ∀ a b : ZMod m, g.1 ^ (a - b).val = g.1 ^ a.val * (g.1 ^ b.val)⁻¹ := by
    intro a b
    rw [sub_eq_add_neg, hpow_zmod_add, hpow_zmod_neg]
  have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
  have hsg : ∀ k : ZMod m, s * g.1 ^ k.val = g.1 ^ (-k).val * s := by
    intro k
    have hpow_mem : g.1 ^ k.val ∈ H := Subgroup.pow_mem H g.2 _
    have hc := hinv (g.1 ^ k.val) hpow_mem
    rw [hs_inv] at hc
    rw [hpow_zmod_neg, ← hc, mul_assoc, hs2, mul_one]
  let f : DihedralGroup m →* G :=
    { toFun := fun x => match x with
        | DihedralGroup.r k => g.1 ^ k.val
        | DihedralGroup.sr k => s * g.1 ^ k.val
      map_one' := by
        change g.1 ^ (0 : ZMod m).val = 1
        simp
      map_mul' := fun x y => by
        cases x with
        | r a =>
          cases y with
          | r b =>
            change g.1 ^ (a + b).val = g.1 ^ a.val * g.1 ^ b.val
            exact hpow_zmod_add a b
          | sr b =>
            change s * g.1 ^ (b - a).val = g.1 ^ a.val * (s * g.1 ^ b.val)
            have h1 := hsg (-a)
            rw [neg_neg] at h1
            calc s * g.1 ^ (b - a).val
                = s * (g.1 ^ (-a).val * g.1 ^ b.val) := by
                  rw [sub_eq_add_neg, add_comm, hpow_zmod_add]
              _ = (s * g.1 ^ (-a).val) * g.1 ^ b.val := (mul_assoc _ _ _).symm
              _ = (g.1 ^ a.val * s) * g.1 ^ b.val := by rw [h1]
              _ = g.1 ^ a.val * (s * g.1 ^ b.val) := mul_assoc _ _ _
        | sr a =>
          cases y with
          | r b =>
            change s * g.1 ^ (a + b).val = (s * g.1 ^ a.val) * g.1 ^ b.val
            rw [hpow_zmod_add, mul_assoc]
          | sr b =>
            change g.1 ^ (b - a).val = (s * g.1 ^ a.val) * (s * g.1 ^ b.val)
            rw [hsg a, mul_assoc, ← mul_assoc s s, hs2, one_mul, sub_eq_add_neg, add_comm,
              hpow_zmod_add] }
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      cases x with
      | r a =>
        cases y with
        | r b =>
          change g.1 ^ a.val = g.1 ^ b.val at hxy
          have hsub : g.1 ^ (a - b).val = 1 := by
            rw [hpow_zmod_sub, hxy, mul_inv_cancel]
          have hdvd : m ∣ (a - b).val := by
            have h1 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord] at h1
          have hlt : (a - b).val < m := ZMod.val_lt _
          have h0 : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          have hab : a - b = 0 := (ZMod.val_eq_zero (a - b)).mp h0
          rw [sub_eq_zero.mp hab]
        | sr b =>
          change g.1 ^ a.val = s * g.1 ^ b.val at hxy
          have hs_in : s ∈ H := by
            have : s = g.1 ^ a.val * (g.1 ^ b.val)⁻¹ := by rw [hxy]; group
            rw [this]
            exact H.mul_mem (H.pow_mem g.2 _) (H.inv_mem (H.pow_mem g.2 _))
          exact (hs_not hs_in).elim
      | sr a =>
        cases y with
        | r b =>
          change s * g.1 ^ a.val = g.1 ^ b.val at hxy
          have hs_in : s ∈ H := by
            have : s = g.1 ^ b.val * (g.1 ^ a.val)⁻¹ := by rw [← hxy]; group
            rw [this]
            exact H.mul_mem (H.pow_mem g.2 _) (H.inv_mem (H.pow_mem g.2 _))
          exact (hs_not hs_in).elim
        | sr b =>
          change s * g.1 ^ a.val = s * g.1 ^ b.val at hxy
          have hxy' : g.1 ^ a.val = g.1 ^ b.val := mul_left_cancel hxy
          have hsub : g.1 ^ (a - b).val = 1 := by
            rw [hpow_zmod_sub, hxy', mul_inv_cancel]
          have hdvd : m ∣ (a - b).val := by
            have h1 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord] at h1
          have hlt : (a - b).val < m := ZMod.val_lt _
          have h0 : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          have hab : a - b = 0 := (ZMod.val_eq_zero (a - b)).mp h0
          rw [sub_eq_zero.mp hab]
    · intro x
      rcases hcov x with hx | hsx
      · obtain ⟨k, hk⟩ := hmem_pow ⟨x, hx⟩
        exact ⟨DihedralGroup.r k, hk⟩
      · obtain ⟨k, hk⟩ := hmem_pow ⟨s * x, hsx⟩
        refine ⟨DihedralGroup.sr k, ?_⟩
        change s * g.1 ^ k.val = x
        rw [hk, ← mul_assoc, hs2, one_mul]
  exact ⟨m, ⟨(MulEquiv.ofBijective f hbij).symm⟩⟩

/-- **Unconditional `PSL_2(𝔽_q)` centralizer theorem**: every non-identity element centralizer in
`PSL_2(K)` over a finite field `K` is either abelian or dihedral. -/
theorem psl2_centralizer_abelian_or_dihedral (K : Type) [Field K] [Fintype K]
    (x : PSL 2 K) (hx : x ≠ 1) :
    IsAbelianOrDihedral (Subgroup.centralizer ({x} : Set (PSL 2 K))) := by
  classical
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ x
  have hA_not_center : A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) := by
    intro hmem
    apply hx
    exact (QuotientGroup.eq_one_iff A).mpr hmem
  have hA_ns : ¬ IsScalarMat A.1 := by
    rintro ⟨c, hc⟩
    apply hA_not_center
    rw [mem_center_sl2_iff]
    refine ⟨c, ?_, hc⟩
    have hdet := A.2
    rw [hc, Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
    exact hdet
  -- Lift criterion for `toPSL 2 K B ∈ C_{PSL_2(K)}(toPSL 2 K A)`.
  have hcent_lift : ∀ B : Matrix.SpecialLinearGroup (Fin 2) K,
      toPSL 2 K B ∈ Subgroup.centralizer ({toPSL 2 K A} : Set (PSL 2 K)) →
      B.1 * A.1 = A.1 * B.1 ∨ B.1 * A.1 = -(A.1 * B.1) := by
    intro B hB
    rw [Subgroup.mem_centralizer_iff] at hB
    have hcomm_q : toPSL 2 K (B * A * B⁻¹ * A⁻¹) = 1 := by
      simp only [map_mul, map_inv]
      have hBA : toPSL 2 K B * toPSL 2 K A = toPSL 2 K A * toPSL 2 K B := (hB _ rfl).symm
      rw [hBA]; group
    have hmem_z : B * A * B⁻¹ * A⁻¹ ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) :=
      (QuotientGroup.eq_one_iff _).mp hcomm_q
    obtain ⟨c, hc2, hsc⟩ := (mem_center_sl2_iff _).mp hmem_z
    have hBA : B.1 * A.1 = c • (A.1 * B.1) := by
      have hmul : (B * A * B⁻¹ * A⁻¹).1 * (A.1 * B.1) = Matrix.scalar (Fin 2) c * (A.1 * B.1) :=
        congrArg (· * (A.1 * B.1)) hsc
      have hsimp : (B * A * B⁻¹ * A⁻¹).1 * (A.1 * B.1) = B.1 * A.1 := by
        have h1 : (B * A * B⁻¹ * A⁻¹) * (A * B) = B * A := by group
        exact congrArg Subtype.val h1
      rw [hsimp, Matrix.scalar_apply] at hmul
      rw [hmul]
      ext i j; simp [Matrix.diagonal_mul]
    have hc1 : c = 1 ∨ c = -1 := sq_eq_one_iff.mp (by simpa [sq] using hc2)
    rcases hc1 with rfl | rfl
    · left; simpa using hBA
    · right; simpa using hBA
  -- Helper: if `tr(A) ≠ 0 ∨ (2 : K) = 0`, any `B` with `B * A = ± A * B` commutes with `A`.
  have hcomm_of_case : (Matrix.trace A.1 ≠ 0 ∨ (2 : K) = 0) →
      ∀ B : Matrix.SpecialLinearGroup (Fin 2) K,
        toPSL 2 K B ∈ Subgroup.centralizer ({toPSL 2 K A} : Set (PSL 2 K)) →
        B.1 * A.1 = A.1 * B.1 := by
    intro hcase B hB
    rcases hcent_lift B hB with h | h
    · exact h
    · by_cases h2z : (2 : K) = 0
      · have hneg1 : (-1 : K) = 1 := by linear_combination -h2z
        rw [h]
        ext i j; simp only [Matrix.neg_apply]
        calc -(A.1 * B.1) i j = (-1 : K) * (A.1 * B.1) i j := by ring
          _ = 1 * (A.1 * B.1) i j := by rw [hneg1]
          _ = (A.1 * B.1) i j := one_mul _
      · exfalso
        have htr : Matrix.trace A.1 ≠ 0 := hcase.resolve_right h2z
        have hBinv := sl_mul_inv_val B
        have hBinv2 := sl_inv_mul_val B
        have hconj : B.1 * A.1 * B⁻¹.1 = -A.1 := by
          rw [h, Matrix.neg_mul, Matrix.mul_assoc, hBinv, Matrix.mul_one]
        have htr_eq : Matrix.trace (B.1 * A.1 * B⁻¹.1) = Matrix.trace A.1 := by
          rw [Matrix.trace_mul_cycle, hBinv2, Matrix.one_mul]
        rw [hconj, Matrix.trace_neg] at htr_eq
        have h2tr : (2 : K) * Matrix.trace A.1 = 0 := by linear_combination -htr_eq
        exact htr ((mul_eq_zero.mp h2tr).resolve_left h2z)
  by_cases hcase : Matrix.trace A.1 ≠ 0 ∨ (2 : K) = 0
  · left
    intro u v
    apply Subtype.ext
    obtain ⟨B, hB⟩ := QuotientGroup.mk'_surjective _ u.1
    obtain ⟨C, hC⟩ := QuotientGroup.mk'_surjective _ v.1
    have hB_comm := hcomm_of_case hcase B (hB ▸ u.2)
    have hC_comm := hcomm_of_case hcase C (hC ▸ v.2)
    obtain ⟨α₁, β₁, hBsp⟩ := mat2_comm_mem_span A.1 B.1 hA_ns hB_comm
    obtain ⟨α₂, β₂, hCsp⟩ := mat2_comm_mem_span A.1 C.1 hA_ns hC_comm
    have hBC : B * C = C * B := by
      apply Subtype.ext
      change B.1 * C.1 = C.1 * B.1
      rw [hBsp, hCsp]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp; ring
    change u.1 * v.1 = v.1 * u.1
    rw [← hB, ← hC, ← map_mul, ← map_mul, hBC]
  · -- Case 2: `tr(A) = 0` and `(2 : K) ≠ 0`, so `A^2 = -1`.
    push Not at hcase
    rcases hcase with ⟨htrA, h2K⟩
    have hA_tr0 : A.1 0 0 + A.1 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htrA
    have hA_det1 : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
      have hd : A.1.det = 1 := A.2
      rwa [Matrix.det_fin_two] at hd
    have hA_sq : A.1 * A.1 = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (A.1 0 0) * hA_tr0 - hA_det1
      · linear_combination (A.1 0 1) * hA_tr0
      · linear_combination (A.1 1 0) * hA_tr0
      · linear_combination (A.1 1 1) * hA_tr0 - hA_det1
    let S0 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K) :=
      Subgroup.centralizer ({A} : Set (Matrix.SpecialLinearGroup (Fin 2) K))
    have hS0_span : ∀ B : S0, ∃ α β : K,
        B.1.1 = α • (1 : Matrix (Fin 2) (Fin 2) K) + β • A.1 := by
      intro B
      have hBA : B.1.1 * A.1 = A.1 * B.1.1 :=
        congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp B.2) A rfl).symm
      exact mat2_comm_mem_span A.1 B.1.1 hA_ns hBA
    have hlin_indep : ∀ α₁ β₁ α₂ β₂ : K,
        α₁ • (1 : Matrix (Fin 2) (Fin 2) K) + β₁ • A.1 =
        α₂ • (1 : Matrix (Fin 2) (Fin 2) K) + β₂ • A.1 → α₁ = α₂ ∧ β₁ = β₂ := by
      intro α₁ β₁ α₂ β₂ heq
      have hsub : (β₁ - β₂) • A.1 = (α₂ - α₁) • (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [sub_smul, sub_smul]
        ext i j
        have hij := congrFun (congrFun heq i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
        linear_combination hij
      by_cases hβ : β₁ - β₂ = 0
      · have hβeq : β₁ = β₂ := sub_eq_zero.mp hβ
        rw [hβ, zero_smul] at hsub
        have h00 := congrFun (congrFun hsub 0) 0
        simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
          smul_eq_mul, mul_one] at h00
        exact ⟨(sub_eq_zero.mp h00.symm).symm, hβeq⟩
      · exfalso
        apply hA_ns
        refine ⟨(β₁ - β₂)⁻¹ * (α₂ - α₁), ?_⟩
        ext i j
        have hij := congrFun (congrFun hsub i) j
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.scalar_apply,
          Matrix.diagonal_apply] at hij ⊢
        split_ifs with h
        · subst h; simp at hij; field_simp [hβ]; linear_combination hij
        · simp [h] at hij
          exact hij.resolve_left hβ
    have hdet_span : ∀ (B : S0) (α β : K),
        B.1.1 = α • (1 : Matrix (Fin 2) (Fin 2) K) + β • A.1 → α * α + β * β = 1 := by
      intro B α β hB
      have hd : B.1.1.det = 1 := B.1.2
      rw [hB, Matrix.det_fin_two] at hd
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero,
        zero_add] at hd
      linear_combination hd - α * β * hA_tr0 - β * β * hA_det1
    let cα : S0 → K := fun B => Classical.choose (hS0_span B)
    let cβ : S0 → K := fun B => Classical.choose (Classical.choose_spec (hS0_span B))
    have hc_spec : ∀ B : S0, B.1.1 = cα B • (1 : Matrix (Fin 2) (Fin 2) K) + cβ B • A.1 :=
      fun B => Classical.choose_spec (Classical.choose_spec (hS0_span B))
    have hc_one : cα 1 = 1 ∧ cβ 1 = 0 := by
      have h1 : (1 : Matrix (Fin 2) (Fin 2) K) =
          (1 : K) • (1 : Matrix (Fin 2) (Fin 2) K) + (0 : K) • A.1 := by simp
      exact hlin_indep (cα 1) (cβ 1) 1 0 ((hc_spec 1).symm.trans h1)
    have hc_mul : ∀ B C : S0,
        cα (B * C) = cα B * cα C - cβ B * cβ C ∧ cβ (B * C) = cα B * cβ C + cβ B * cα C := by
      intro B C
      have hmul : (B * C).1.1 = (cα B * cα C - cβ B * cβ C) • (1 : Matrix (Fin 2) (Fin 2) K) +
          (cα B * cβ C + cβ B * cα C) • A.1 := by
        change B.1.1 * C.1.1 = _
        rw [hc_spec B, hc_spec C]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hA_sq, smul_neg]
        ext r c; simp; ring
      exact hlin_indep _ _ _ _ ((hc_spec (B * C)).symm.trans hmul)
    have hS0_cyclic : IsCyclic S0 := by
      by_cases hsq : ∃ i : K, i * i = -1
      · rcases hsq with ⟨i, hi⟩
        let ψ : S0 →* K :=
          { toFun := fun B => cα B + cβ B * i
            map_one' := by rw [hc_one.1, hc_one.2]; ring
            map_mul' := fun B C => by
              rw [(hc_mul B C).1, (hc_mul B C).2]
              linear_combination -(cβ B * cβ C) * hi }
        have hψ_inj : Function.Injective ψ := by
          intro B C hBC
          have hval : cα B + cβ B * i = cα C + cβ C * i := hBC
          have hdB := hdet_span B (cα B) (cβ B) (hc_spec B)
          have hdC := hdet_span C (cα C) (cβ C) (hc_spec C)
          have hprod1 : (cα B + cβ B * i) * (cα B - cβ B * i) = 1 := by
            linear_combination hdB - cβ B * cβ B * hi
          have hprod2 : (cα C + cβ C * i) * (cα C - cβ C * i) = 1 := by
            linear_combination hdC - cβ C * cβ C * hi
          have hne0 : cα B + cβ B * i ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hprod1; exact zero_ne_one hprod1
          have hconj : cα B - cβ B * i = cα C - cβ C * i :=
            mul_left_cancel₀ hne0 (by rw [hprod1, hval, hprod2])
          have hαeq : cα B = cα C := by
            have h2α : (2 : K) * (cα B - cα C) = 0 := by linear_combination hval + hconj
            exact sub_eq_zero.mp ((mul_eq_zero.mp h2α).resolve_left h2K)
          have hβeq : cβ B = cβ C := by
            have hi0 : i ≠ 0 := by
              intro h0; rw [h0, zero_mul] at hi; exact zero_ne_one (by linear_combination -hi)
            have hβi : (cβ B - cβ C) * i = 0 := by linear_combination hval - hαeq
            exact sub_eq_zero.mp ((mul_eq_zero.mp hβi).resolve_right hi0)
          apply Subtype.ext; apply Subtype.ext
          rw [hc_spec B, hc_spec C, hαeq, hβeq]
        exact isCyclic_of_injective_ringHom ψ hψ_inj
      · push Not at hsq
        have : IsDomain (GaussExt K) := gaussExtIsDomain hsq
        let ψ : S0 →* GaussExt K :=
          { toFun := fun B => ⟨cα B, cβ B⟩
            map_one' := by
              show (⟨cα 1, cβ 1⟩ : GaussExt K) = ⟨1, 0⟩
              rw [hc_one.1, hc_one.2]
            map_mul' := fun B C => by
              show (⟨cα (B * C), cβ (B * C)⟩ : GaussExt K) =
                ⟨cα B * cα C - cβ B * cβ C, cα B * cβ C + cβ B * cα C⟩
              rw [(hc_mul B C).1, (hc_mul B C).2] }
        have hψ_inj : Function.Injective ψ := by
          intro B C hBC
          have hα : cα B = cα C := congrArg GaussExt.re hBC
          have hβ : cβ B = cβ C := congrArg GaussExt.im hBC
          apply Subtype.ext; apply Subtype.ext
          rw [hc_spec B, hc_spec C, hα, hβ]
        exact isCyclic_of_injective_ringHom ψ hψ_inj
    set C := Subgroup.centralizer ({toPSL 2 K A} : Set (PSL 2 K))
    let qS0 : S0 →* C :=
      { toFun := fun B => ⟨toPSL 2 K B.1, by
          rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
          rw [← map_mul, ← map_mul]; congr 1
          exact (Subgroup.mem_centralizer_iff.mp B.2) A rfl⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun _ _ => by apply Subtype.ext; simp }
    let C0 : Subgroup C := qS0.range
    have : IsCyclic C0 := isCyclic_of_surjective qS0.rangeRestrict qS0.rangeRestrict_surjective
    by_cases hC0 : ∀ u : C, u ∈ C0
    · left
      intro u v
      obtain ⟨b, hb⟩ := hC0 u
      obtain ⟨c, hc⟩ := hC0 v
      have hcomm : b * c = c * b := by
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S0)
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg c)
        rw [← zpow_add, add_comm, zpow_add]
      rw [← hb, ← hc, ← map_mul, ← map_mul, hcomm]
    · right
      push Not at hC0
      obtain ⟨s, hs_not⟩ := hC0
      obtain ⟨S, hS_eq⟩ := QuotientGroup.mk'_surjective _ s.1
      have hS_anti : S.1 * A.1 = -(A.1 * S.1) := by
        rcases hcent_lift S (hS_eq ▸ s.2) with h | h
        · exfalso
          apply hs_not
          refine ⟨⟨S, ?_⟩, Subtype.ext hS_eq⟩
          rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; exact Subtype.ext h.symm
        · exact h
      have htrS : Matrix.trace S.1 = 0 := by
        have hAinv := sl_mul_inv_val A
        have hAinv2 := sl_inv_mul_val A
        have hconj : A.1 * S.1 * A⁻¹.1 = -S.1 := by
          calc A.1 * S.1 * A⁻¹.1 = -(S.1 * A.1) * A⁻¹.1 := by rw [hS_anti, neg_neg]
            _ = -(S.1 * (A.1 * A⁻¹.1)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
            _ = -S.1 := by rw [hAinv, Matrix.mul_one]
        have htr_eq : Matrix.trace (A.1 * S.1 * A⁻¹.1) = Matrix.trace S.1 := by
          rw [Matrix.trace_mul_cycle, hAinv2, Matrix.one_mul]
        rw [hconj, Matrix.trace_neg] at htr_eq
        have h2tr : (2 : K) * Matrix.trace S.1 = 0 := by linear_combination -htr_eq
        exact (mul_eq_zero.mp h2tr).resolve_left h2K
      have hS_tr0 : S.1 0 0 + S.1 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htrS
      have hS_det1 : S.1 0 0 * S.1 1 1 - S.1 0 1 * S.1 1 0 = 1 := by
        have hd : S.1.det = 1 := S.2
        rwa [Matrix.det_fin_two] at hd
      have hS_sq : S.1 * S.1 = -1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination (S.1 0 0) * hS_tr0 - hS_det1
        · linear_combination (S.1 0 1) * hS_tr0
        · linear_combination (S.1 1 0) * hS_tr0
        · linear_combination (S.1 1 1) * hS_tr0 - hS_det1
      have hs2 : s * s = 1 := by
        apply Subtype.ext
        change s.1 * s.1 = 1
        rw [← hS_eq, ← map_mul]
        change (QuotientGroup.mk (S * S) : PSL 2 K) = 1
        rw [QuotientGroup.eq_one_iff, mem_center_sl2_iff]
        refine ⟨-1, by ring, ?_⟩
        change S.1 * S.1 = Matrix.scalar (Fin 2) (-1)
        rw [hS_sq]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
      have hcov : ∀ u : C, u ∈ C0 ∨ s * u ∈ C0 := by
        intro u
        obtain ⟨U, hU_eq⟩ := QuotientGroup.mk'_surjective _ u.1
        rcases hcent_lift U (hU_eq ▸ u.2) with h | h
        · left
          refine ⟨⟨U, ?_⟩, Subtype.ext hU_eq⟩
          rw [Subgroup.mem_centralizer_iff]; intro g hg; rw [Set.mem_singleton_iff.mp hg]; exact Subtype.ext h.symm
        · right
          refine ⟨⟨S * U, ?_⟩, Subtype.ext (by
            change toPSL 2 K (S * U) = s.1 * u.1
            rw [map_mul, hS_eq, hU_eq])⟩
          rw [Subgroup.mem_centralizer_iff]; intro g hg; rw [Set.mem_singleton_iff.mp hg]
          apply Subtype.ext
          change A.1 * (S.1 * U.1) = (S.1 * U.1) * A.1
          calc A.1 * (S.1 * U.1) = (A.1 * S.1) * U.1 := (Matrix.mul_assoc _ _ _).symm
            _ = (-(S.1 * A.1)) * U.1 := by rw [hS_anti, neg_neg]
            _ = -(S.1 * (A.1 * U.1)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
            _ = -(S.1 * (-(U.1 * A.1))) := by rw [h, neg_neg]
            _ = (S.1 * U.1) * A.1 := by rw [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      have hinv : ∀ h ∈ C0, s * h * s⁻¹ = h⁻¹ := by
        rintro h ⟨B, rfl⟩
        apply Subtype.ext
        have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
        rw [hs_inv]
        change s.1 * (qS0 B).1 * s.1 = ((qS0 B).1)⁻¹
        rw [← hS_eq]
        change toPSL 2 K S * toPSL 2 K B.1 * toPSL 2 K S = (toPSL 2 K B.1)⁻¹
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul, ← map_mul, ← map_mul]
        change (QuotientGroup.mk (S * B.1 * S * B.1) : PSL 2 K) = 1
        rw [QuotientGroup.eq_one_iff, mem_center_sl2_iff]
        have hBsp := hc_spec B
        have hdetB := hdet_span B (cα B) (cβ B) hBsp
        refine ⟨-1, by ring, ?_⟩
        have hSB : S.1 * B.1.1 = (cα B • (1 : Matrix (Fin 2) (Fin 2) K) - cβ B • A.1) * S.1 := by
          rw [hBsp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
            hS_anti, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
            smul_neg, sub_eq_add_neg]
        have hBcomm : (cα B • (1 : Matrix (Fin 2) (Fin 2) K) - cβ B • A.1) * B.1.1 = 1 := by
          rw [hBsp]
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, hA_sq, smul_neg, sub_neg_eq_add]
          ext i j
          fin_cases i <;> fin_cases j <;> simp
          · linear_combination hdetB
          · ring
          · ring
          · linear_combination hdetB
        have hgoal : (S * B.1 * S * B.1).1 = -1 := by
          change S.1 * B.1.1 * S.1 * B.1.1 = -1
          calc S.1 * B.1.1 * S.1 * B.1.1
              = (cα B • (1 : Matrix (Fin 2) (Fin 2) K) - cβ B • A.1) * (S.1 * S.1) * B.1.1 := by
                rw [hSB]; simp only [Matrix.mul_assoc]
            _ = -(cα B • (1 : Matrix (Fin 2) (Fin 2) K) - cβ B • A.1) * B.1.1 := by
                rw [hS_sq, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
            _ = -((cα B • (1 : Matrix (Fin 2) (Fin 2) K) - cβ B • A.1) * B.1.1) := Matrix.neg_mul _ _
            _ = -1 := by rw [hBcomm]
        rw [hgoal]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
      exact isDihedralGroup_of_cyclic_index2 C0 s hs_not hs2 hcov hinv

end PSL2Centralizers

/-! ## Section 3: Lemma 3.1 — Centralizer Engine -/

section CentralizerEngine

private lemma closure_comm_isAbelian {G : Type*} [Group G] {S : Set G}
    (hcomm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    IsAbelianGroup (Subgroup.closure S) := by
  intro x y
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  have hmem : ∀ u ∈ Subgroup.closure S, ∀ v ∈ Subgroup.closure S, u * v = v * u := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem a ha =>
      intro v hv
      induction hv using Subgroup.closure_induction with
      | mem b hb => exact hcomm a ha b hb
      | one => simp
      | mul b c _ _ ihb ihc =>
        rw [← mul_assoc, ihb, mul_assoc, ihc, ← mul_assoc]
      | inv b _ ihb =>
        have : b * a = a * b := ihb.symm
        calc a * b⁻¹ = b⁻¹ * (b * a) * b⁻¹ := by group
          _ = b⁻¹ * (a * b) * b⁻¹ := by rw [this]
          _ = b⁻¹ * a := by group
    | one => intro v _; simp
    | mul a b _ _ iha ihb =>
      intro v hv
      rw [mul_assoc, ihb v hv, ← mul_assoc, iha v hv, mul_assoc]
    | inv a _ iha =>
      intro v hv
      have : v * a = a * v := (iha v hv).symm
      calc a⁻¹ * v = a⁻¹ * (v * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * v) * a⁻¹ := by rw [this]
        _ = v * a⁻¹ := by group
  exact hmem x.1 x.2 y.1 y.2

/-- **Lemma 3.1(1)–(3)** for a single `HandlebodyDatum g b` (`g ≥ 3`): lantern distinctness,
`3g - 3` commuting conjugates, and non-abelian/non-dihedral centralizer. -/
theorem lem_3_1_parts123 {g : ℕ} (hg : 3 ≤ g) {b : Bool} (H : HandlebodyDatum g b)
    (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q] (_hQ : ¬ IsAbelianGroup Q)
    (φ : H.K →* Q) (_hsurj : Function.Surjective φ)
    (hx1 : φ (H.twist (H.cutDisk ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩)) ≠ 1) :
    let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
    (∀ D D' : H.Disk, H.ConnPair D D' → φ (H.twist D) ≠ φ (H.twist D')) ∧
    (∃ A : Subgroup (Subgroup.centralizer ({φ (H.twist (H.cutDisk i0))} : Set Q)),
      IsAbelianGroup A ∧
      3 * g - 3 ≤ Nat.card { a : A // IsConj (φ (H.twist (H.cutDisk i0))) a.1.1 }) ∧
    ¬ IsAbelianOrDihedral (Subgroup.centralizer ({φ (H.twist (H.cutDisk i0))} : Set Q)) := by
  dsimp only
  set i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
  set x1 : Q := φ (H.twist (H.cutDisk i0))
  have hconj_disk : ∀ D : H.Disk, IsConj x1 (φ (H.twist D)) := by
    intro D
    obtain ⟨k, hk⟩ := H.trans_disk (H.cutDisk i0) D
    rw [isConj_iff]
    refine ⟨φ k, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hk]
  -- Part (1): Lantern distinctness
  have hdist : ∀ D D' : H.Disk, H.ConnPair D D' → φ (H.twist D) ≠ φ (H.twist D') := by
    intro D D' hconn heq
    obtain ⟨a, b', c, d, x, y, z, hlan, hab, hac, had, hax, hay, haz, -, -, -⟩ := H.lantern
    have heq_of_conn : ∀ u : H.Disk, H.ConnPair a u → φ (H.twist u) = φ (H.twist a) := by
      intro u hau
      obtain ⟨k, hk1, hk2⟩ := H.trans_pair D D' a u hconn hau
      have h1 : φ k * φ (H.twist D) * (φ k)⁻¹ = φ (H.twist a) := by
        rw [← map_inv, ← map_mul, ← map_mul, hk1]
      have h2 : φ k * φ (H.twist D') * (φ k)⁻¹ = φ (H.twist u) := by
        rw [← map_inv, ← map_mul, ← map_mul, hk2]
      rw [← h2, ← heq, h1]
    have hphi_lan := congrArg φ hlan
    simp only [map_mul, heq_of_conn b' hab, heq_of_conn c hac, heq_of_conn d had,
      heq_of_conn x hax, heq_of_conn y hay, heq_of_conn z haz] at hphi_lan
    have hta1 : φ (H.twist a) = 1 := by
      have : φ (H.twist a) * (φ (H.twist a) * φ (H.twist a) * φ (H.twist a)) =
          1 * (φ (H.twist a) * φ (H.twist a) * φ (H.twist a)) := by
        rw [one_mul]; simpa [mul_assoc] using hphi_lan
      exact mul_right_cancel this
    obtain ⟨k, hk⟩ := H.trans_disk a (H.cutDisk i0)
    apply hx1
    calc x1 = φ (k * H.twist a * k⁻¹) := by rw [hk]
      _ = φ k * φ (H.twist a) * (φ k)⁻¹ := by simp
      _ = 1 := by rw [hta1]; simp
  -- Part (2): `3g - 3` commuting conjugates in `C_Q(x_1)`
  have h3g3 : ∃ A : Subgroup (Subgroup.centralizer ({x1} : Set Q)),
      IsAbelianGroup A ∧ 3 * g - 3 ≤ Nat.card { a : A // IsConj x1 a.1.1 } := by
    have hpos : 0 < 3 * g - 3 := by omega
    let j0 : Fin (3 * g - 3) := ⟨0, hpos⟩
    obtain ⟨k, hk⟩ := H.trans_disk (H.pants j0) (H.cutDisk i0)
    let f : Fin (3 * g - 3) → Q := fun j => φ (k * H.twist (H.pants j) * k⁻¹)
    have hf0 : f j0 = x1 := by show φ (k * H.twist (H.pants j0) * k⁻¹) = x1; rw [hk]
    have hf_comm : ∀ j₁ j₂ : Fin (3 * g - 3), f j₁ * f j₂ = f j₂ * f j₁ := by
      intro j₁ j₂
      by_cases h : j₁ = j₂
      · subst h; rfl
      · have hc := H.connPair_comm _ _ (H.pants_conn j₁ j₂ h)
        have hkc : (k * H.twist (H.pants j₁) * k⁻¹) * (k * H.twist (H.pants j₂) * k⁻¹) =
            (k * H.twist (H.pants j₂) * k⁻¹) * (k * H.twist (H.pants j₁) * k⁻¹) := by
          calc k * H.twist (H.pants j₁) * k⁻¹ * (k * H.twist (H.pants j₂) * k⁻¹)
              = k * (H.twist (H.pants j₁) * H.twist (H.pants j₂)) * k⁻¹ := by group
            _ = k * (H.twist (H.pants j₂) * H.twist (H.pants j₁)) * k⁻¹ := by rw [hc]
            _ = k * H.twist (H.pants j₂) * k⁻¹ * (k * H.twist (H.pants j₁) * k⁻¹) := by group
        simpa [f, map_mul] using congrArg φ hkc
    have hf_mem_C : ∀ j, f j ∈ Subgroup.centralizer ({x1} : Set Q) := by
      intro j
      rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
      rw [← hf0]; exact hf_comm j0 j
    let fC : Fin (3 * g - 3) → Subgroup.centralizer ({x1} : Set Q) := fun j => ⟨f j, hf_mem_C j⟩
    let A : Subgroup (Subgroup.centralizer ({x1} : Set Q)) := Subgroup.closure (Set.range fC)
    have hA_ab : IsAbelianGroup A := by
      apply closure_comm_isAbelian
      rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
      exact Subtype.ext (hf_comm j₁ j₂)
    have hf_conj : ∀ j, IsConj x1 (f j) := by
      intro j
      obtain ⟨c, hc⟩ := isConj_iff.mp (hconj_disk (H.pants j))
      rw [isConj_iff]
      refine ⟨φ k * c, ?_⟩
      calc φ k * c * x1 * (φ k * c)⁻¹
          = φ k * (c * x1 * c⁻¹) * (φ k)⁻¹ := by group
        _ = φ k * φ (H.twist (H.pants j)) * (φ k)⁻¹ := by rw [hc]
        _ = f j := by simp [f]
    let emb : Fin (3 * g - 3) → { a : A // IsConj x1 a.1.1 } :=
      fun j => ⟨⟨fC j, Subgroup.subset_closure ⟨j, rfl⟩⟩, hf_conj j⟩
    have hemb_inj : Function.Injective emb := by
      intro j₁ j₂ heq
      by_contra hne
      have hfeq : f j₁ = f j₂ := congrArg (fun z => z.1.1.1) heq
      simp only [f, map_mul, map_inv] at hfeq
      have htw : φ (H.twist (H.pants j₁)) = φ (H.twist (H.pants j₂)) :=
        mul_left_cancel (mul_right_cancel hfeq)
      exact hdist _ _ (H.pants_conn j₁ j₂ hne) htw
    refine ⟨A, hA_ab, ?_⟩
    have hle := Nat.card_le_card_of_injective emb hemb_inj
    simpa [Nat.card_eq_fintype_card] using hle
  -- Part (3): `C_Q(x_1)` is neither abelian nor dihedral
  have hnot_ab_dih : ¬ IsAbelianOrDihedral (Subgroup.centralizer ({x1} : Set Q)) := by
    obtain ⟨D₁, D₂, D₃, D₄, h, h12, h13, h14, h23, h24, h34, hh1, hh2⟩ := H.swap_witness hg
    obtain ⟨k, hk⟩ := H.trans_disk D₁ (H.cutDisk i0)
    let c : H.K → Q := fun z => φ (k * z * k⁻¹)
    have hc_mul : ∀ a b, c (a * b) = c a * c b := by
      intro a b
      show φ (k * (a * b) * k⁻¹) = φ (k * a * k⁻¹) * φ (k * b * k⁻¹)
      rw [← map_mul]; congr 1; group
    set y1 := c (H.twist D₁)
    set y2 := c (H.twist D₂)
    set y3 := c (H.twist D₃)
    set y4 := c (H.twist D₄)
    set u := c h
    have hy1_eq : y1 = x1 := by show φ (k * H.twist D₁ * k⁻¹) = x1; rw [hk]
    have hcdist : ∀ A B, H.ConnPair A B → c (H.twist A) ≠ c (H.twist B) := by
      intro A B hAB heq
      simp only [c, map_mul, map_inv] at heq
      exact hdist A B hAB (mul_left_cancel (mul_right_cancel heq))
    have hccomm : ∀ A B, H.ConnPair A B → c (H.twist A) * c (H.twist B) =
        c (H.twist B) * c (H.twist A) := by
      intro A B hAB
      rw [← hc_mul, ← hc_mul, H.connPair_comm A B hAB]
    have hy1_mem : y1 ∈ Subgroup.centralizer ({x1} : Set Q) := by
      rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; rw [hy1_eq]
    have hy2_mem : y2 ∈ Subgroup.centralizer ({x1} : Set Q) := by
      rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; rw [← hy1_eq]; exact hccomm D₁ D₂ h12
    have hy3_mem : y3 ∈ Subgroup.centralizer ({x1} : Set Q) := by
      rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; rw [← hy1_eq]; exact hccomm D₁ D₃ h13
    have hy4_mem : y4 ∈ Subgroup.centralizer ({x1} : Set Q) := by
      rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; rw [← hy1_eq]; exact hccomm D₁ D₄ h14
    have hu_mem : u ∈ Subgroup.centralizer ({x1} : Set Q) := by
      rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
      rw [← hy1_eq]
      have hcomm_h : h * H.twist D₁ = H.twist D₁ * h := eq_mul_of_mul_inv_eq hh1
      have := congrArg c hcomm_h
      rw [hc_mul, hc_mul] at this
      exact this.symm
    have hnot_ab : ¬ IsAbelianGroup (Subgroup.centralizer ({x1} : Set Q)) := by
      intro hab
      have hcomm_uy2 : u * y2 = y2 * u :=
        congrArg Subtype.val (hab ⟨u, hu_mem⟩ ⟨y2, hy2_mem⟩)
      have hconj_y2 : u * y2 = y3 * u := by
        have h' : h * H.twist D₂ = H.twist D₃ * h := eq_mul_of_mul_inv_eq hh2
        simpa [u, y2, y3, hc_mul] using congrArg c h'
      have hy23 : y2 = y3 := mul_right_cancel (hcomm_uy2.symm.trans hconj_y2)
      exact hcdist D₂ D₃ h23 hy23
    rintro (hab | ⟨m, ⟨e⟩⟩)
    · exact hnot_ab hab
    · set z1 : Subgroup.centralizer ({x1} : Set Q) := ⟨y1, hy1_mem⟩
      set z2 : Subgroup.centralizer ({x1} : Set Q) := ⟨y2, hy2_mem⟩
      set z3 : Subgroup.centralizer ({x1} : Set Q) := ⟨y3, hy3_mem⟩
      set z4 : Subgroup.centralizer ({x1} : Set Q) := ⟨y4, hy4_mem⟩
      have hz1_cent : ∀ w : DihedralGroup m, e z1 * w = w * e z1 := by
        intro w
        obtain ⟨v, rfl⟩ := e.surjective w
        rw [← map_mul, ← map_mul]; congr 1
        apply Subtype.ext
        change y1 * v.1 = v.1 * y1
        rw [hy1_eq]
        exact (Subgroup.mem_centralizer_iff.mp v.2) x1 rfl
      have hz1_ne1 : e z1 ≠ 1 := by
        intro h1
        have : z1 = 1 := e.injective (by simpa using h1)
        exact hx1 (by rw [← hy1_eq]; exact congrArg Subtype.val this)
      cases he1 : e z1 with
      | sr i =>
        have hcomm_r1 := hz1_cent (DihedralGroup.r 1)
        rw [he1] at hcomm_r1
        change DihedralGroup.sr (i + 1) = DihedralGroup.sr (i - 1) at hcomm_r1
        have hi : i + 1 = i - 1 := DihedralGroup.sr.inj hcomm_r1
        have h2z : (2 : ZMod m) = 0 := by linear_combination hi
        apply hnot_ab
        intro a b
        apply e.injective
        rw [map_mul, map_mul]
        have hneg_eq : ∀ t : ZMod m, -t = t := by
          intro t
          have : t + t = 0 := by
            calc t + t = (2 : ZMod m) * t := by ring
              _ = 0 := by rw [h2z, zero_mul]
          linear_combination -this
        cases e a with
        | r ka =>
          cases e b with
          | r kb => show DihedralGroup.r (ka + kb) = DihedralGroup.r (kb + ka); rw [add_comm]
          | sr kb =>
            show DihedralGroup.sr (kb - ka) = DihedralGroup.sr (kb + ka)
            rw [sub_eq_add_neg, hneg_eq]
        | sr ka =>
          cases e b with
          | r kb =>
            show DihedralGroup.sr (ka + kb) = DihedralGroup.sr (ka - kb)
            rw [sub_eq_add_neg, hneg_eq]
          | sr kb =>
            show DihedralGroup.r (kb - ka) = DihedralGroup.r (ka - kb)
            rw [sub_eq_add_neg, sub_eq_add_neg, hneg_eq, hneg_eq, add_comm]
      | r i =>
        have hi_ne0 : i ≠ 0 := by
          intro h0; subst h0; exact hz1_ne1 (by simpa using he1)
        have hcomm_sr0 := hz1_cent (DihedralGroup.sr 0)
        rw [he1] at hcomm_sr0
        change DihedralGroup.sr (0 - i) = DihedralGroup.sr (0 + i) at hcomm_sr0
        have hi2 : i + i = 0 := by
          have := DihedralGroup.sr.inj hcomm_sr0
          linear_combination -this
        have hm_ne0 : m ≠ 0 := by
          intro hm0; subst hm0
          dsimp [ZMod] at i hi2 hi_ne0
          omega
        have : NeZero m := ⟨hm_ne0⟩
        have huniq_half : ∀ t : ZMod m, t + t = 0 → t = 0 ∨ t = i := by
          intro t ht
          by_cases ht0 : t = 0
          · exact Or.inl ht0
          · right
            have hdvd_i : m ∣ 2 * i.val := by
              rw [← ZMod.natCast_eq_zero_iff]; push_cast
              simpa [two_mul] using hi2
            have hdvd_t : m ∣ 2 * t.val := by
              rw [← ZMod.natCast_eq_zero_iff]; push_cast
              simpa [two_mul] using ht
            have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi_ne0 ((ZMod.val_eq_zero i).mp h))
            have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht0 ((ZMod.val_eq_zero t).mp h))
            have hi_lt : i.val < m := ZMod.val_lt i
            have ht_lt : t.val < m := ZMod.val_lt t
            rcases hdvd_i with ⟨ki, hki⟩
            rcases hdvd_t with ⟨kt, hkt⟩
            have hki1 : ki = 1 := by nlinarith
            have hkt1 : kt = 1 := by nlinarith
            have hval_eq : t.val = i.val := by nlinarith
            exact ZMod.val_injective m hval_eq
        have hx1_sq : x1 * x1 = 1 := by
          have hz1_sq : z1 * z1 = 1 := by
            apply e.injective
            rw [map_mul, map_one, he1]
            change DihedralGroup.r (i + i) = DihedralGroup.r 0
            rw [hi2]
          rw [← hy1_eq]
          exact congrArg Subtype.val hz1_sq
        have hsq_of_conj : ∀ D : H.Disk, c (H.twist D) * c (H.twist D) = 1 := by
          intro D
          obtain ⟨g0, hg0⟩ := isConj_iff.mp (hconj_disk D)
          have hsqD : φ (H.twist D) * φ (H.twist D) = 1 := by
            rw [← hg0]
            calc g0 * x1 * g0⁻¹ * (g0 * x1 * g0⁻¹)
                = g0 * (x1 * x1) * g0⁻¹ := by group
              _ = 1 := by rw [hx1_sq]; group
          simp only [c, map_mul, map_inv]
          calc φ k * φ (H.twist D) * (φ k)⁻¹ * (φ k * φ (H.twist D) * (φ k)⁻¹)
              = φ k * (φ (H.twist D) * φ (H.twist D)) * (φ k)⁻¹ := by group
            _ = 1 := by rw [hsqD]; group
        have hne1_of_conj : ∀ D : H.Disk, c (H.twist D) ≠ 1 := by
          intro D h1
          obtain ⟨g0, hg0⟩ := isConj_iff.mp (hconj_disk D)
          simp only [c, map_mul, map_inv] at h1
          have htw1 : φ (H.twist D) = 1 := by
            have : φ k * φ (H.twist D) * (φ k)⁻¹ = φ k * 1 * (φ k)⁻¹ := by rw [h1]; simp
            exact mul_left_cancel (mul_right_cancel this)
          rw [htw1] at hg0
          apply hx1
          have : g0 * x1 * g0⁻¹ = g0 * 1 * g0⁻¹ := by rw [hg0]; simp
          exact mul_left_cancel (mul_right_cancel this)
        have hmust_sr : ∀ (z : Subgroup.centralizer ({x1} : Set Q)),
            z * z = 1 → z ≠ 1 → z ≠ z1 → ∃ a : ZMod m, e z = DihedralGroup.sr a := by
          intro z hz2 hz1 hzz1
          cases hez : e z with
          | sr a => exact ⟨a, rfl⟩
          | r t =>
            exfalso
            have ht2 : t + t = 0 := by
              have hsq : e z * e z = 1 := by rw [← map_mul, hz2, map_one]
              rw [hez] at hsq
              exact DihedralGroup.r.inj hsq
            rcases huniq_half t ht2 with rfl | rfl
            · exact hz1 (e.injective (by simpa using hez))
            · exact hzz1 (e.injective (by rw [hez, he1]))
        obtain ⟨a2, ha2⟩ := hmust_sr z2 (Subtype.ext (hsq_of_conj D₂))
          (fun h => hne1_of_conj D₂ (congrArg Subtype.val h))
          (fun h => hcdist D₁ D₂ h12 (congrArg Subtype.val h).symm)
        obtain ⟨a3, ha3⟩ := hmust_sr z3 (Subtype.ext (hsq_of_conj D₃))
          (fun h => hne1_of_conj D₃ (congrArg Subtype.val h))
          (fun h => hcdist D₁ D₃ h13 (congrArg Subtype.val h).symm)
        obtain ⟨a4, ha4⟩ := hmust_sr z4 (Subtype.ext (hsq_of_conj D₄))
          (fun h => hne1_of_conj D₄ (congrArg Subtype.val h))
          (fun h => hcdist D₁ D₄ h14 (congrArg Subtype.val h).symm)
        have hdiff_i : ∀ (z z' : Subgroup.centralizer ({x1} : Set Q)) (a b : ZMod m),
            e z = DihedralGroup.sr a → e z' = DihedralGroup.sr b →
            z * z' = z' * z → z ≠ z' → b - a = i := by
          intro z z' a b ha hb hcomm hne
          have h1 : e z * e z' = e z' * e z := by rw [← map_mul, ← map_mul, hcomm]
          rw [ha, hb] at h1
          have h2 : b - a = a - b := DihedralGroup.r.inj h1
          have hsum : (b - a) + (b - a) = 0 := by linear_combination h2
          rcases huniq_half (b - a) hsum with h0 | hi'
          · exfalso
            have hab : a = b := (sub_eq_zero.mp h0).symm
            exact hne (e.injective (by rw [ha, hb, hab]))
          · exact hi'
        have h32 : a3 - a2 = i := hdiff_i z2 z3 a2 a3 ha2 ha3
          (Subtype.ext (hccomm D₂ D₃ h23))
          (fun h => hcdist D₂ D₃ h23 (congrArg Subtype.val h))
        have h42 : a4 - a2 = i := hdiff_i z2 z4 a2 a4 ha2 ha4
          (Subtype.ext (hccomm D₂ D₄ h24))
          (fun h => hcdist D₂ D₄ h24 (congrArg Subtype.val h))
        have ha34 : a3 = a4 := by linear_combination h32 - h42
        exact hcdist D₃ D₄ h34
          (congrArg Subtype.val (e.injective (ha3.trans (by rw [ha34, ha4]))))
  exact ⟨hdist, h3g3, hnot_ab_dih⟩

/-- **Lemma 3.1 proved**: full centralizer engine (Parts 1, 2, 3a, 3b, 4). -/
theorem lem_3_1_centralizer_engine_proved (T : HandlebodyTower) :
    (∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
      ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.K →* Q, Function.Surjective φ → φ (H.twist (H.cutDisk i0)) ≠ 1 →
        (∀ D D' : H.Disk, H.ConnPair D D' → φ (H.twist D) ≠ φ (H.twist D')) ∧
        (∃ A : Subgroup (Subgroup.centralizer ({φ (H.twist (H.cutDisk i0))} : Set Q)),
          IsAbelianGroup A ∧
          3 * g - 3 ≤ Nat.card { a : A // IsConj (φ (H.twist (H.cutDisk i0))) a.1.1 }) ∧
        ¬ IsAbelianOrDihedral (Subgroup.centralizer ({φ (H.twist (H.cutDisk i0))} : Set Q))) ∧
    (∀ (K : Type) [Field K] [Fintype K], 4 ≤ Fintype.card K →
      ∀ x : PSL 2 K, x ≠ 1 →
        IsAbelianOrDihedral (Subgroup.centralizer ({x} : Set (PSL 2 K)))) ∧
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
  refine ⟨?_, ?_, ?_⟩
  · intro g hg b
    dsimp only
    intro Q _ _ _ hQ φ hsurj hx1
    exact lem_3_1_parts123 hg (T.datum g hg b) Q hQ φ hsurj hx1
  · intro K _ _ _ x hx
    exact psl2_centralizer_abelian_or_dihedral K x hx
  · classical
    intro g hg b
    dsimp only
    intro Q _ _ _ _hQ φ _hsurj hx1 y hy_zpow hy_ne1
    let H := T.datum g (Nat.le_of_succ_le hg) b
    let Hprev := T.datum (g - 1) (Nat.le_sub_one_of_lt hg) true
    let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_of_succ_le hg)⟩
    let i1 : Fin g := ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
      (Nat.le_of_succ_le hg)⟩
    let j0 : Fin (g - 1) := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_sub_one_of_lt hg)⟩
    let x1 : Q := φ (H.twist (H.cutDisk i0))
    let Cx1 := Subgroup.centralizer ({x1} : Set Q)
    let Cy := Subgroup.centralizer ({y} : Set Q)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hy_zpow
    have hCx1_le_Cy : Cx1 ≤ Cy := by
      intro z hz
      rw [Subgroup.mem_centralizer_iff] at hz ⊢
      rintro _ rfl
      rw [← hn]
      exact (Commute.zpow_left (hz x1 rfl) n).eq
    have hy_mem_Cx1 : y ∈ Cx1 := by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      rw [← hn]
      exact (Commute.zpow_right (Commute.refl x1) n).eq
    let yC : Cx1 := ⟨y, hy_mem_Cx1⟩
    let Z : Subgroup Cx1 := Subgroup.zpowers yC
    have hZ_normal : Z.Normal := by
      constructor
      intro z hz w
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      have hwy : w * yC = yC * w := by
        apply Subtype.ext
        change w.1 * y = y * w.1
        exact ((Subgroup.mem_centralizer_iff.mp (hCx1_le_Cy w.2)) y rfl).symm
      have hwm : w * yC ^ m * w⁻¹ = yC ^ m := by
        have := Commute.zpow_right hwy m
        calc w * yC ^ m * w⁻¹ = yC ^ m * w * w⁻¹ := by rw [this]
          _ = yC ^ m := by group
      rw [hwm]
      exact Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩
    have : Z.Normal := hZ_normal
    have hZ_card : 2 ≤ Nat.card Z := by
      have hne : yC ≠ 1 := fun h => hy_ne1 (congrArg Subtype.val h)
      have h1_mem : (1 : Cx1) ∈ Z := Z.one_mem
      have hy_mem : yC ∈ Z := Subgroup.mem_zpowers yC
      have h2 : Fintype.card Z ≠ 0 := Fintype.card_ne_zero
      have hne1 : Fintype.card Z ≠ 1 := by
        intro hc1
        have : Subsingleton Z := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc1)
        exact hne (congrArg Subtype.val (Subsingleton.elim ⟨yC, hy_mem⟩ ⟨1, h1_mem⟩))
      rw [Nat.card_eq_fintype_card]; omega
    obtain ⟨ι, hι_comm, hι_twist⟩ := T.embed g hg b
    let f1 : Hprev.K →* Cx1 :=
      { toFun := fun z => ⟨φ (ι z), by
          rw [Subgroup.mem_centralizer_iff]
          rintro _ rfl
          rw [← map_mul, ← map_mul, hι_comm z]⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun _ _ => by apply Subtype.ext; simp }
    let qZ : Cx1 →* Cx1 ⧸ Z := QuotientGroup.mk' Z
    let fQ : Hprev.K →* Cx1 ⧸ Z := qZ.comp f1
    have hKprev_perf : commutator Hprev.K = ⊤ :=
      (lem_2_1_perfection_proved (g - 1) (Nat.le_sub_one_of_lt hg) true Hprev).2.2.1
    have hf1_nontriv : ∃ z : Hprev.K, f1 z ≠ 1 := by
      refine ⟨Hprev.twist (Hprev.cutDisk j0), ?_⟩
      intro h1
      have hphi_i1 : φ (H.twist (H.cutDisk i1)) = 1 := by
        have h1' : φ (ι (Hprev.twist (Hprev.cutDisk j0))) = 1 := congrArg Subtype.val h1
        rwa [hι_twist] at h1'
      obtain ⟨k, hk⟩ := H.trans_disk (H.cutDisk i1) (H.cutDisk i0)
      apply hx1
      change x1 = 1
      calc x1 = φ (k * H.twist (H.cutDisk i1) * k⁻¹) := by rw [hk]
        _ = φ k * φ (H.twist (H.cutDisk i1)) * (φ k)⁻¹ := by simp
        _ = 1 := by rw [hphi_i1]; simp
    have hfQ_nontriv : ∃ z : Hprev.K, fQ z ≠ 1 := by
      by_contra hall
      push Not at hall
      have hcomm_f1 : ∀ a b : Hprev.K, f1 a * f1 b = f1 b * f1 a := by
        intro a b
        have ha : f1 a ∈ Z := (QuotientGroup.eq_one_iff (f1 a)).mp (hall a)
        have hb : f1 b ∈ Z := (QuotientGroup.eq_one_iff (f1 b)).mp (hall b)
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ha
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hb
        rw [← hm, ← hk, ← zpow_add, add_comm, zpow_add]
      have htriv : ∀ z : Hprev.K, f1 z = 1 := by
        have hker : commutator Hprev.K ≤ f1.ker := by
          rw [commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨a, b, rfl⟩
          rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
            map_inv, map_inv]
          rw [hcomm_f1 a b]; group
        intro z
        exact MonoidHom.mem_ker.mp (hker (hKprev_perf ▸ Subgroup.mem_top z))
      obtain ⟨z, hz⟩ := hf1_nontriv
      exact hz (htriv z)
    have hP_perf : commutator fQ.range = ⊤ :=
      perfect_of_surj fQ.rangeRestrict fQ.rangeRestrict_surjective hKprev_perf
    have hP_nontriv : ∃ p : fQ.range, p ≠ 1 := by
      obtain ⟨z, hz⟩ := hfQ_nontriv
      exact ⟨⟨fQ z, z, rfl⟩, fun h => hz (congrArg Subtype.val h)⟩
    obtain ⟨M, hM_norm, hM_ne, hM_max⟩ := exists_maximal_proper_normal hP_nontriv
    have : M.Normal := hM_norm
    let S' := fQ.range ⧸ M
    have hS'_nt : Nontrivial S' := by
      have hex : ∃ p : fQ.range, p ∉ M := by
        by_contra hall; push Not at hall
        exact hM_ne (eq_top_iff.mpr (fun p _ => hall p))
      obtain ⟨p, hp⟩ := hex
      exact ⟨QuotientGroup.mk' M p, 1, fun h => hp ((QuotientGroup.eq_one_iff p).mp h)⟩
    have hS'_simp : IsSimpleGroup S' := by
      refine ⟨?_⟩
      intro N hN
      let N' : Subgroup fQ.range := N.comap (QuotientGroup.mk' M)
      have hN'_norm : N'.Normal := inferInstance
      have hM_le : M ≤ N' := by
        intro x hx
        change (QuotientGroup.mk x : S') ∈ N
        rw [(QuotientGroup.eq_one_iff x).mpr hx]
        exact N.one_mem
      rcases hM_max N' hN'_norm hM_le with hMN | hNtop
      · left
        rw [eq_bot_iff]
        intro q hq
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
        exact (QuotientGroup.eq_one_iff x).mpr (hMN ▸ hq)
      · right
        rw [eq_top_iff]
        intro q _
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
        have hx : x ∈ N' := hNtop ▸ Subgroup.mem_top x
        exact hx
    have hS'_nab : ¬ IsAbelianGroup S' := by
      intro hab
      have hperfS' : commutator S' = ⊤ :=
        perfect_of_surj (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M) hP_perf
      have htrivS' : ∀ x : S', x = 1 := by
        have hle : commutator S' ≤ ⊥ := by
          rw [commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨a, b, rfl⟩
          rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_def, hab a b]; group
        intro x
        exact Subgroup.mem_bot.mp (hle (hperfS' ▸ Subgroup.mem_top x))
      have hMtop : M = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact (QuotientGroup.eq_one_iff x).mp (htrivS' (QuotientGroup.mk' M x))
      exact hM_ne hMtop
    let ψ' : Hprev.K →* S' := (QuotientGroup.mk' M).comp fQ.rangeRestrict
    have hψ'_surj : Function.Surjective ψ' :=
      (QuotientGroup.mk'_surjective M).comp fQ.rangeRestrict_surjective
    let Hsub : Subgroup Cx1 := fQ.range.comap qZ
    let secCx1 : Hsub →* S' :=
      { toFun := fun u => QuotientGroup.mk' M ⟨qZ u.1, u.2⟩
        map_one' := by
          change QuotientGroup.mk' M ⟨qZ 1, Hsub.one_mem⟩ = 1
          rw [show (⟨qZ 1, Hsub.one_mem⟩ : fQ.range) = 1 from Subtype.ext (map_one qZ), map_one]
        map_mul' := fun a b => by
          change QuotientGroup.mk' M ⟨qZ (a.1 * b.1), _⟩ =
            QuotientGroup.mk' M ⟨qZ a.1, a.2⟩ * QuotientGroup.mk' M ⟨qZ b.1, b.2⟩
          rw [← map_mul]
          exact congrArg (QuotientGroup.mk' M) (Subtype.ext (map_mul qZ a.1 b.1)) }
    have hsecCx1_surj : Function.Surjective secCx1 := by
      intro s
      obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective M s
      obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective Z p.1
      refine ⟨⟨w, by change qZ w ∈ fQ.range; rw [hw]; exact p.2⟩, ?_⟩
      change QuotientGroup.mk' M ⟨qZ w, _⟩ = QuotientGroup.mk' M p
      congr 1; exact Subtype.ext hw
    have hIsSec_Cx1 : IsSection S' Cx1 := ⟨Hsub, secCx1, hsecCx1_surj⟩
    have hIsSec_Cy : IsSection S' Cy := by
      let HsubY : Subgroup Cy := Hsub.map (Subgroup.inclusion hCx1_le_Cy)
      let eH : Hsub ≃* HsubY :=
        Subgroup.equivMapOfInjective Hsub (Subgroup.inclusion hCx1_le_Cy)
          (Subgroup.inclusion_injective hCx1_le_Cy)
      exact ⟨HsubY, secCx1.comp eH.symm.toMonoidHom,
        hsecCx1_surj.comp eH.symm.surjective⟩
    have hIsSec_self : IsSection S' S' :=
      ⟨⊤, (Subgroup.topEquiv (G := S')).toMonoidHom, (Subgroup.topEquiv (G := S')).surjective⟩
    have hcard_S' : 2 * Fintype.card S' ≤ Nat.card Cx1 := by
      have h1 : Fintype.card S' ≤ Nat.card fQ.range := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
      have h2 : Nat.card fQ.range ≤ Nat.card (Cx1 ⧸ Z) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hlag : Nat.card Cx1 = Nat.card (Cx1 ⧸ Z) * Nat.card Z := by
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Z]
      nlinarith
    have hcard_Cy : 2 * Fintype.card S' ≤ Nat.card Cy := by
      have hle : Nat.card Cx1 ≤ Nat.card Cy :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hCx1_le_Cy)
          (Subgroup.inclusion_injective hCx1_le_Cy)
      exact le_trans hcard_S' hle
    exact ⟨S', inferInstance, inferInstance, hS'_simp, ψ', hS'_nab, hψ'_surj,
      ⟨S', inferInstance, inferInstance, hS'_simp, hS'_nab, hIsSec_Cx1, hIsSec_self⟩,
      ⟨S', inferInstance, inferInstance, hS'_simp, hS'_nab, hIsSec_Cy, hIsSec_self⟩,
      hcard_S', hcard_Cy⟩

end CentralizerEngine

/-! ## Section 4: Concrete Actions for `g = 3, 4` (`A_5`/`A_6` centralizers, `PSL_3(2) ↪ S_7`, `A_8 ≃* SL_4(2)`) -/

section ConcretePermActions

/-- Helper: conjugating by `σ ∈ S_n` gives a `MulEquiv` on `A_n`-centralizers. -/
private lemma alternating_conj_centralizer_equiv {n : ℕ}
    {x r : alternatingGroup (Fin n)} (hconj : IsConj x.1 r.1) :
    Nonempty (Subgroup.centralizer ({x} : Set (alternatingGroup (Fin n))) ≃*
      Subgroup.centralizer ({r} : Set (alternatingGroup (Fin n)))) := by
  obtain ⟨σ, hσ⟩ := isConj_iff.mp hconj
  let conjAn : MulAut (alternatingGroup (Fin n)) :=
    { toFun := fun g => ⟨σ * g.1 * σ⁻¹, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
          Equiv.Perm.mem_alternatingGroup.mp g.2]; simp⟩
      invFun := fun g => ⟨σ⁻¹ * g.1 * σ, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
          Equiv.Perm.mem_alternatingGroup.mp g.2]; simp⟩
      left_inv := fun g => by apply Subtype.ext; simp [mul_assoc]
      right_inv := fun g => by apply Subtype.ext; simp [mul_assoc]
      map_mul' := fun a b => by
        apply Subtype.ext
        show σ * (a.1 * b.1) * σ⁻¹ = (σ * a.1 * σ⁻¹) * (σ * b.1 * σ⁻¹)
        group }
  have hcx : conjAn x = r := Subtype.ext hσ
  have hcr : conjAn.symm r = x := conjAn.injective (by simp [hcx])
  refine ⟨{
    toFun := fun g => ⟨conjAn g.1, by
      rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
      have hg := (Subgroup.mem_centralizer_iff.mp g.2) x rfl
      rw [← hcx, ← map_mul, ← map_mul, hg]⟩
    invFun := fun g => ⟨conjAn.symm g.1, by
      rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
      have hg := (Subgroup.mem_centralizer_iff.mp g.2) r rfl
      rw [← hcr, ← map_mul, ← map_mul, hg]⟩
    left_inv := fun g => Subtype.ext (conjAn.left_inv g.1)
    right_inv := fun g => Subtype.ext (conjAn.right_inv g.1)
    map_mul' := fun a b => Subtype.ext (map_mul conjAn a.1 b.1) }⟩

/-- Helper: build `r.cycleType` cleanly via `IsCycle.cycleType` / `Disjoint.cycleType`. -/
private lemma cycleType_swap_fin {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (Equiv.swap a b).cycleType = {2} := by
  have hcyc : (Equiv.swap a b).IsCycle := by
    refine ⟨a, by simp [hab.symm], fun x hx => ?_⟩
    have hx_mem : x = a ∨ x = b := by
      by_contra h; push Not at h
      exact hx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
    rcases hx_mem with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp⟩
  have hsupp : (Equiv.swap a b).support = {a, b} := by
    ext x; simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · subst hxa; simp [hab.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa, hxb]
  rw [hcyc.cycleType, hsupp, Finset.card_pair hab]

private lemma cycleType_three_fin {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Equiv.swap a c * Equiv.swap a b).cycleType = {3} := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap a c * Equiv.swap a b
  have hσa : σ a = b := by simp [σ, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
  have hσb : σ b = c := by simp [σ]
  have hσc : σ c = a := by simp [σ, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hfix : ∀ x : Fin n, x ≠ a → x ≠ b → x ≠ c → σ x = x := fun x hxa hxb hxc => by
    simp [σ, Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc]
  have hsupp : σ.support = {a, b, c} := by
    ext x; simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · subst hxa; simp [hσa, hab.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [hσb, hbc.symm, hxa]
      · by_cases hxc : x = c
        · subst hxc; simp [hσc, hac, hxa, hxb]
        · simp [hfix x hxa hxb hxc, hxa, hxb, hxc]
  have hcyc : σ.IsCycle := by
    refine ⟨a, by rw [hσa]; exact hab.symm, fun x hx => ?_⟩
    have hx_mem : x ∈ ({a, b, c} : Finset (Fin n)) := hsupp ▸ Equiv.Perm.mem_support.mpr hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [hσa]⟩
    · exact ⟨2, by simp [pow_two, Equiv.Perm.mul_apply, hσa, hσb]⟩
  rw [hcyc.cycleType, hsupp]
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma perm_eq_of_vals5 {p q : Equiv.Perm (Fin 5)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3) (h4 : p 4 = q 4) :
    p = q :=
  Equiv.Perm.ext fun i => by fin_cases i <;> assumption

private lemma perm_eq_of_vals6 {p q : Equiv.Perm (Fin 6)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3)
    (h4 : p 4 = q 4) (h5 : p 5 = q 5) :
    p = q :=
  Equiv.Perm.ext fun i => by fin_cases i <;> assumption

private lemma mem_alternating_of_swap_mul_swap {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
    Equiv.Perm.sign_swap hcd]; rfl

/-- Every non-identity centralizer in `A_5` is abelian (zero slow `decide`!). -/
lemma a5_centralizer_abelian (x : alternatingGroup (Fin 5)) (hx : x ≠ 1) :
    IsAbelianGroup (Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 5)))) := by
  let r22 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
  let r3 : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 0 1
  let r5 : Equiv.Perm (Fin 5) := Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1
  have hr22_ct : r22.cycleType = {2, 2} := by
    have hdisj : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 5) 1) (Equiv.swap 2 3) := by
      intro i; fin_cases i <;> decide
    rw [Equiv.Perm.Disjoint.cycleType_mul hdisj, cycleType_swap_fin (by decide), cycleType_swap_fin (by decide)]; rfl
  have hr3_ct : r3.cycleType = {3} := cycleType_three_fin (by decide) (by decide) (by decide)
  have hr5_ct : r5.cycleType = {5} := by
    have hcyc : r5.IsCycle := by
      refine ⟨0, by decide, fun i hi => ?_⟩
      fin_cases i
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨4, by decide⟩
    rw [hcyc.cycleType]
    have hcard : r5.support.card = 5 := by
      have : r5.support = Finset.univ := by ext i; fin_cases i <;> decide
      rw [this]; simp
    rw [hcard]
  have hct_cases :
      x.1.cycleType = r22.cycleType ∨ x.1.cycleType = r3.cycleType ∨ x.1.cycleType = r5.cycleType := by
    rw [hr22_ct, hr3_ct, hr5_ct]
    have hsum : x.1.cycleType.sum ≤ 5 := by
      have := Equiv.Perm.sum_cycleType x.1
      have hcard : x.1.support.card ≤ 5 := by simpa using Finset.card_le_univ x.1.support
      omega
    have hge2 : ∀ a ∈ x.1.cycleType, 2 ≤ a := fun _ ha => Equiv.Perm.two_le_of_mem_cycleType ha
    have hne0 : x.1.cycleType ≠ 0 := fun h0 => hx (Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp h0))
    have hsign : Equiv.Perm.sign x.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp x.2
    have heven : Even (x.1.cycleType.sum + Multiset.card x.1.cycleType) := by
      have hs := Equiv.Perm.sign_of_cycleType x.1
      rw [hsign] at hs
      exact (neg_one_pow_eq_one_iff_even (by decide)).mp hs.symm
    set L := x.1.cycleType.sort (· ≤ ·)
    have hL_perm : (L : Multiset ℕ) = x.1.cycleType := Multiset.sort_eq x.1.cycleType (· ≤ ·)
    have hL_sum : L.sum ≤ 5 := by simpa [← hL_perm] using hsum
    have hL_ge2 : ∀ a ∈ L, 2 ≤ a := fun a ha => hge2 a (hL_perm ▸ Multiset.mem_coe.mpr ha)
    have hL_ne : L ≠ [] := fun h => hne0 (by rw [← hL_perm, h]; rfl)
    have hL_even : Even (L.sum + L.length) := by simpa [← hL_perm] using heven
    rw [← hL_perm]
    match L, hL_ne, hL_sum, hL_ge2, hL_even with
    | [a], _, h1, h2, h4 =>
      have ha2 := h2 a (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at h1 h4
      rcases h4 with ⟨k, hk⟩
      have ha : a = 3 ∨ a = 5 := by omega
      rcases ha with rfl | rfl
      · right; left; rfl
      · right; right; rfl
    | [a, b], _, h1, h2, h4 =>
      have ha2 := h2 a (by simp)
      have hb2 := h2 b (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at h1 h4
      rcases h4 with ⟨k, hk⟩
      have hpair : a = 2 ∧ b = 2 := by omega
      rw [hpair.1, hpair.2]; left; rfl
    | a :: b :: c :: _, _, h1, h2, _ =>
      have ha2 := h2 a (by simp); have hb2 := h2 b (by simp); have hc2 := h2 c (by simp)
      simp only [List.sum_cons] at h1; omega
  have htransfer : ∀ (r : alternatingGroup (Fin 5)), x.1.cycleType = r.1.cycleType →
      IsAbelianGroup (Subgroup.centralizer ({r} : Set (alternatingGroup (Fin 5)))) →
      IsAbelianGroup (Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 5)))) := by
    intro r hct hr
    obtain ⟨e⟩ := alternating_conj_centralizer_equiv (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct)
    intro a b; exact e.injective (by rw [map_mul, map_mul, hr])
  rcases hct_cases with hct | hct | hct
  · -- `r22 = (0 1)(2 3)`: centralizer in `A_5` is `V_4 = {1, (0 1)(2 3), (0 2)(1 3), (0 3)(1 2)}`!
    let r22A : alternatingGroup (Fin 5) := ⟨r22, mem_alternating_of_swap_mul_swap 0 1 2 3 (by decide) (by decide)⟩
    apply htransfer r22A hct
    -- Show every `g ∈ C_{A_5}(r22A)` satisfies `g * g = 1` via instant `Fin 5 × Fin 5` table lookup!
    let cand : Fin 8 → Equiv.Perm (Fin 5)
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => Equiv.swap 0 1 * Equiv.swap 2 3
      | ⟨2, _⟩ => Equiv.swap 0 2 * Equiv.swap 1 3
      | ⟨3, _⟩ => Equiv.swap 0 3 * Equiv.swap 1 2
      | ⟨4, _⟩ => Equiv.swap 0 1
      | ⟨5, _⟩ => Equiv.swap 2 3
      | ⟨6, _⟩ => Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2
      | ⟨7, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 0 3
    have hlookup : ∀ v0 v2 : Fin 5, v0 ≠ 4 → v2 ≠ 4 → v0 ≠ v2 → r22 v0 ≠ v2 →
        ∃ k : Fin 8, cand k 0 = v0 ∧ cand k 1 = r22 v0 ∧ cand k 2 = v2 ∧ cand k 3 = r22 v2 ∧ cand k 4 = 4 := by
      decide
    have hcand_prop : ∀ k : Fin 8, (cand k * cand k = 1 ∧ Equiv.Perm.sign (cand k) = 1) ∨
        Equiv.Perm.sign (cand k) = -1 := by decide
    have hsq1 : ∀ g : Subgroup.centralizer ({r22A} : Set (alternatingGroup (Fin 5))), g * g = 1 := by
      intro g
      have hcomm : g.1.1 * r22 = r22 * g.1.1 :=
        (congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp g.2) r22A rfl)).symm
      have hg_app : ∀ i : Fin 5, g.1.1 (r22 i) = r22 (g.1.1 i) :=
        fun i => congrArg (fun p : Equiv.Perm (Fin 5) => p i) hcomm
      have hfix4 : g.1.1 4 = 4 := by
        have h4 := hg_app 4
        have hr4 : r22 4 = 4 := by decide
        rw [hr4] at h4
        exact (by decide : ∀ v : Fin 5, r22 v = v → v = 4) (g.1.1 4) h4.symm
      have h0 := hg_app 0; have h2 := hg_app 2
      have hr0 : r22 0 = 1 := by decide
      have hr2 : r22 2 = 3 := by decide
      rw [hr0] at h0; rw [hr2] at h2
      have hne4_0 : g.1.1 0 ≠ 4 := fun he => absurd (g.1.1.injective (he.trans hfix4.symm)) (by decide)
      have hne4_2 : g.1.1 2 ≠ 4 := fun he => absurd (g.1.1.injective (he.trans hfix4.symm)) (by decide)
      have hne02 : g.1.1 0 ≠ g.1.1 2 := fun he => absurd (g.1.1.injective he) (by decide)
      have hne12 : r22 (g.1.1 0) ≠ g.1.1 2 := fun he => absurd (g.1.1.injective (h0.trans he)) (by decide)
      obtain ⟨k, hk0, hk1, hk2, hk3, hk4⟩ := hlookup (g.1.1 0) (g.1.1 2) hne4_0 hne4_2 hne02 hne12
      have hgk : g.1.1 = cand k :=
        perm_eq_of_vals5 hk0.symm (h0.trans hk1.symm) hk2.symm (h2.trans hk3.symm) (hfix4.trans hk4.symm)
      rcases hcand_prop k with ⟨hsq, _⟩ | hodd
      · apply Subtype.ext; apply Subtype.ext; change g.1.1 * g.1.1 = 1; rw [hgk]; exact hsq
      · exfalso
        have hsign : Equiv.Perm.sign g.1.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp g.1.2
        rw [hgk, hodd] at hsign; exact absurd hsign (by decide)
    -- Every group where `g^2 = 1` for all `g` is abelian!
    intro a b
    have hinv : ∀ g : Subgroup.centralizer ({r22A} : Set (alternatingGroup (Fin 5))), g⁻¹ = g :=
      fun g => inv_eq_of_mul_eq_one_right (hsq1 g)
    calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv b, hinv a]
  · -- `r3 = (0 1 2)`: centralizer in `A_5` is `⟨r3⟩` (order 3)!
    let r3A : alternatingGroup (Fin 5) := ⟨r3, mem_alternating_of_swap_mul_swap 0 2 0 1 (by decide) (by decide)⟩
    apply htransfer r3A hct
    let cand : Fin 6 → Equiv.Perm (Fin 5)
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => r3
      | ⟨2, _⟩ => r3 * r3
      | ⟨3, _⟩ => Equiv.swap 3 4
      | ⟨4, _⟩ => r3 * Equiv.swap 3 4
      | ⟨5, _⟩ => r3 * r3 * Equiv.swap 3 4
    have hlookup : ∀ v0 v3 v4 : Fin 5, r3 v0 ≠ v0 → r3 v3 = v3 → r3 v4 = v4 → v3 ≠ v4 →
        ∃ k : Fin 6, cand k 0 = v0 ∧ cand k 1 = r3 v0 ∧ cand k 2 = r3 (r3 v0) ∧ cand k 3 = v3 ∧ cand k 4 = v4 := by
      decide
    have hcand_prop : ∀ k : Fin 6, (cand k = 1 ∨ cand k = r3 ∨ cand k = r3 * r3) ∨
        Equiv.Perm.sign (cand k) = -1 := by decide
    have hpow : ∀ g : Subgroup.centralizer ({r3A} : Set (alternatingGroup (Fin 5))),
        g.1.1 = 1 ∨ g.1.1 = r3 ∨ g.1.1 = r3 * r3 := by
      intro g
      have hcomm : g.1.1 * r3 = r3 * g.1.1 :=
        (congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp g.2) r3A rfl)).symm
      have hg_app : ∀ i : Fin 5, g.1.1 (r3 i) = r3 (g.1.1 i) :=
        fun i => congrArg (fun p : Equiv.Perm (Fin 5) => p i) hcomm
      have hsign : Equiv.Perm.sign g.1.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp g.1.2
      have h1 := hg_app 0; have h2 := hg_app 1; have h3 := hg_app 3; have h4 := hg_app 4
      have hr01 : r3 0 = 1 := by decide
      have hr12 : r3 1 = 2 := by decide
      have hr33 : r3 3 = 3 := by decide
      have hr44 : r3 4 = 4 := by decide
      rw [hr01] at h1; rw [hr12] at h2; rw [hr33] at h3; rw [hr44] at h4
      have hv0_ne : r3 (g.1.1 0) ≠ g.1.1 0 := fun he =>
        absurd (g.1.1.injective (h1.trans he)) (by decide)
      have hv34 : g.1.1 3 ≠ g.1.1 4 := fun he => absurd (g.1.1.injective he) (by decide)
      obtain ⟨k, hk0, hk1, hk2, hk3, hk4⟩ := hlookup (g.1.1 0) (g.1.1 3) (g.1.1 4) hv0_ne h3.symm h4.symm hv34
      have hgk : g.1.1 = cand k :=
        perm_eq_of_vals5 hk0.symm (h1.trans hk1.symm) ((h2.trans (congrArg r3 h1)).trans hk2.symm) hk3.symm hk4.symm
      rcases hcand_prop k with hev | hodd
      · rwa [hgk]
      · exfalso; rw [hgk, hodd] at hsign; exact absurd hsign (by decide)
    intro a b
    apply Subtype.ext; apply Subtype.ext
    change a.1.1 * b.1.1 = b.1.1 * a.1.1
    rcases hpow a with ha | ha | ha <;> rcases hpow b with hb | hb | hb <;> rw [ha, hb] <;> group
  · -- `r5 = (0 1 2 3 4)`: centralizer in `A_5` is `⟨r5⟩` (order 5)!
    let r5A : alternatingGroup (Fin 5) := ⟨r5, by
      show Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 ∈ alternatingGroup (Fin 5)
      rw [mul_assoc (Equiv.swap 0 4 * Equiv.swap 0 3)]
      exact (alternatingGroup (Fin 5)).mul_mem
        (mem_alternating_of_swap_mul_swap 0 4 0 3 (by decide) (by decide))
        (mem_alternating_of_swap_mul_swap 0 2 0 1 (by decide) (by decide))⟩
    apply htransfer r5A hct
    have hpow : ∀ g : Subgroup.centralizer ({r5A} : Set (alternatingGroup (Fin 5))),
        ∃ k : Fin 5, g.1.1 = r5 ^ k.1 := by
      intro g
      have hcomm : g.1.1 * r5 = r5 * g.1.1 :=
        (congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp g.2) r5A rfl)).symm
      have hg_pow : ∀ j : ℕ, g.1.1 ((r5 ^ j) 0) = (r5 ^ j) (g.1.1 0) := by
        intro j
        have hc := Commute.pow_right hcomm j
        exact congrArg (fun p : Equiv.Perm (Fin 5) => p 0) hc
      have h0_eq : ∃ k : Fin 5, g.1.1 0 = (r5 ^ k.1) 0 := by
        generalize hv0 : g.1.1 0 = v0
        fin_cases v0
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩
        · exact ⟨4, by decide⟩
      obtain ⟨k, hk⟩ := h0_eq
      refine ⟨k, ?_⟩
      ext i
      have hi : ∃ j : Fin 5, i = (r5 ^ j.1) 0 := by
        fin_cases i
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩
        · exact ⟨4, by decide⟩
      obtain ⟨j, rfl⟩ := hi
      rw [hg_pow j.1, hk, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add]
    intro a b
    apply Subtype.ext; apply Subtype.ext
    change a.1.1 * b.1.1 = b.1.1 * a.1.1
    obtain ⟨ka, hka⟩ := hpow a; obtain ⟨kb, hkb⟩ := hpow b
    rw [hka, hkb, ← pow_add, add_comm, pow_add]

private def a6R22 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3
private def a6R3 : Equiv.Perm (Fin 6) := Equiv.swap 0 2 * Equiv.swap 0 1
private def a6C2 : Equiv.Perm (Fin 6) := Equiv.swap 3 5 * Equiv.swap 3 4
private def a6R33 : Equiv.Perm (Fin 6) := a6R3 * a6C2
private def a6R42 : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 4 5
private def a6G4 : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 4 5
private def a6S2 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 4 5
private def a6FRaw : DihedralGroup 4 → Equiv.Perm (Fin 6)
  | DihedralGroup.r k => a6G4 ^ k.val
  | DihedralGroup.sr k => a6S2 * a6G4 ^ k.val

private lemma a6_r22_lookup : ∀ (v0 v2 : Fin 6) (sw : Bool),
    a6R22 v0 ≠ v0 → a6R22 v2 ≠ v2 → v0 ≠ v2 → a6R22 v0 ≠ v2 →
    let v4 : Fin 6 := if sw then 5 else 4
    let v5 : Fin 6 := if sw then 4 else 5
    ∃ d : DihedralGroup 4,
      (a6FRaw d 0 = v0 ∧ a6FRaw d 1 = a6R22 v0 ∧ a6FRaw d 2 = v2 ∧ a6FRaw d 3 = a6R22 v2 ∧ a6FRaw d 4 = v4 ∧ a6FRaw d 5 = v5) ∨
      ((a6FRaw d * Equiv.swap (4 : Fin 6) 5) 0 = v0 ∧ (a6FRaw d * Equiv.swap (4 : Fin 6) 5) 1 = a6R22 v0 ∧
       (a6FRaw d * Equiv.swap (4 : Fin 6) 5) 2 = v2 ∧ (a6FRaw d * Equiv.swap (4 : Fin 6) 5) 3 = a6R22 v2 ∧
       (a6FRaw d * Equiv.swap (4 : Fin 6) 5) 4 = v4 ∧ (a6FRaw d * Equiv.swap (4 : Fin 6) 5) 5 = v5) := by decide

private lemma a6_r3_lookup : ∀ (v0 v3 v4 : Fin 6), a6R3 v0 ≠ v0 → a6R3 v3 = v3 → a6R3 v4 = v4 → v3 ≠ v4 →
    ∃ (a b : Fin 3),
      ((a6R3 ^ a.1 * a6C2 ^ b.1) 0 = v0 ∧ (a6R3 ^ a.1 * a6C2 ^ b.1) 1 = a6R3 v0 ∧ (a6R3 ^ a.1 * a6C2 ^ b.1) 2 = a6R3 (a6R3 v0) ∧
       (a6R3 ^ a.1 * a6C2 ^ b.1) 3 = v3 ∧ (a6R3 ^ a.1 * a6C2 ^ b.1) 4 = v4) ∨
      ((a6R3 ^ a.1 * a6C2 ^ b.1 * Equiv.swap (4 : Fin 6) 5) 0 = v0 ∧ (a6R3 ^ a.1 * a6C2 ^ b.1 * Equiv.swap (4 : Fin 6) 5) 1 = a6R3 v0 ∧
       (a6R3 ^ a.1 * a6C2 ^ b.1 * Equiv.swap (4 : Fin 6) 5) 2 = a6R3 (a6R3 v0) ∧
       (a6R3 ^ a.1 * a6C2 ^ b.1 * Equiv.swap (4 : Fin 6) 5) 3 = v3 ∧ (a6R3 ^ a.1 * a6C2 ^ b.1 * Equiv.swap (4 : Fin 6) 5) 4 = v4) := by
  decide

private lemma a6_r33_lookup : ∀ (v0 v3 : Fin 6), v0 ≠ v3 → a6R33 v0 ≠ v3 → a6R33 (a6R33 v0) ≠ v3 →
    let sw : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
    ∃ (a b : Fin 3),
      ((a6R3 ^ a.1 * a6C2 ^ b.1) 0 = v0 ∧ (a6R3 ^ a.1 * a6C2 ^ b.1) 1 = a6R33 v0 ∧ (a6R3 ^ a.1 * a6C2 ^ b.1) 2 = a6R33 (a6R33 v0) ∧
       (a6R3 ^ a.1 * a6C2 ^ b.1) 3 = v3 ∧ (a6R3 ^ a.1 * a6C2 ^ b.1) 4 = a6R33 v3 ∧ (a6R3 ^ a.1 * a6C2 ^ b.1) 5 = a6R33 (a6R33 v3)) ∨
      ((sw * (a6R3 ^ a.1 * a6C2 ^ b.1)) 0 = v0 ∧ (sw * (a6R3 ^ a.1 * a6C2 ^ b.1)) 1 = a6R33 v0 ∧
       (sw * (a6R3 ^ a.1 * a6C2 ^ b.1)) 2 = a6R33 (a6R33 v0) ∧ (sw * (a6R3 ^ a.1 * a6C2 ^ b.1)) 3 = v3 ∧
       (sw * (a6R3 ^ a.1 * a6C2 ^ b.1)) 4 = a6R33 v3 ∧ (sw * (a6R3 ^ a.1 * a6C2 ^ b.1)) 5 = a6R33 (a6R33 v3)) := by decide

private lemma a6_r42_lookup : ∀ (v0 v4 : Fin 6), (a6R42 * a6R42) v0 ≠ v0 → (a6R42 * a6R42) v4 = v4 →
    ∃ k : Fin 4,
      ((a6R42 ^ k.1) 0 = v0 ∧ (a6R42 ^ k.1) 1 = a6R42 v0 ∧ (a6R42 ^ k.1) 2 = a6R42 (a6R42 v0) ∧
       (a6R42 ^ k.1) 3 = a6R42 (a6R42 (a6R42 v0)) ∧ (a6R42 ^ k.1) 4 = v4 ∧ (a6R42 ^ k.1) 5 = a6R42 v4) ∨
      ((a6R42 ^ k.1 * Equiv.swap (4 : Fin 6) 5) 0 = v0 ∧ (a6R42 ^ k.1 * Equiv.swap (4 : Fin 6) 5) 1 = a6R42 v0 ∧
       (a6R42 ^ k.1 * Equiv.swap (4 : Fin 6) 5) 2 = a6R42 (a6R42 v0) ∧ (a6R42 ^ k.1 * Equiv.swap (4 : Fin 6) 5) 3 = a6R42 (a6R42 (a6R42 v0)) ∧
       (a6R42 ^ k.1 * Equiv.swap (4 : Fin 6) 5) 4 = v4 ∧ (a6R42 ^ k.1 * Equiv.swap (4 : Fin 6) 5) 5 = a6R42 v4) := by decide

private def a6R5 : Equiv.Perm (Fin 6) := Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1

private def a6R22A : alternatingGroup (Fin 6) :=
  ⟨a6R22, mem_alternating_of_swap_mul_swap 0 1 2 3 (by decide) (by decide)⟩

private def a6R3A : alternatingGroup (Fin 6) :=
  ⟨a6R3, mem_alternating_of_swap_mul_swap 0 2 0 1 (by decide) (by decide)⟩

private def a6R33A : alternatingGroup (Fin 6) :=
  ⟨a6R33, (alternatingGroup (Fin 6)).mul_mem
    (mem_alternating_of_swap_mul_swap 0 2 0 1 (by decide) (by decide))
    (mem_alternating_of_swap_mul_swap 3 5 3 4 (by decide) (by decide))⟩

private def a6R42A : alternatingGroup (Fin 6) :=
  ⟨a6R42, by
    show Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 4 5 ∈ alternatingGroup (Fin 6)
    rw [mul_assoc (Equiv.swap 0 3 * Equiv.swap 0 2)]
    exact (alternatingGroup (Fin 6)).mul_mem
      (mem_alternating_of_swap_mul_swap 0 3 0 2 (by decide) (by decide))
      (mem_alternating_of_swap_mul_swap 0 1 4 5 (by decide) (by decide))⟩

private def a6R5A : alternatingGroup (Fin 6) :=
  ⟨a6R5, by
    show Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 ∈ alternatingGroup (Fin 6)
    rw [mul_assoc (Equiv.swap 0 4 * Equiv.swap 0 3)]
    exact (alternatingGroup (Fin 6)).mul_mem
      (mem_alternating_of_swap_mul_swap 0 4 0 3 (by decide) (by decide))
      (mem_alternating_of_swap_mul_swap 0 2 0 1 (by decide) (by decide))⟩

private lemma a6_cent_r22 :
    IsAbelianOrDihedral (Subgroup.centralizer ({a6R22A} : Set (alternatingGroup (Fin 6)))) := by
  right; refine ⟨4, ?_⟩
  have hfRaw_mul : ∀ a b : DihedralGroup 4, a6FRaw (a * b) = a6FRaw a * a6FRaw b := by decide
  have hfRaw_inj : ∀ a b : DihedralGroup 4, a6FRaw a = a6FRaw b → a = b := by decide
  have hg4_mem : a6G4 ∈ alternatingGroup (Fin 6) := by
    show Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 4 5 ∈ alternatingGroup (Fin 6)
    rw [mul_assoc (Equiv.swap 0 3 * Equiv.swap 0 1)]
    exact (alternatingGroup (Fin 6)).mul_mem
      (mem_alternating_of_swap_mul_swap 0 3 0 1 (by decide) (by decide))
      (mem_alternating_of_swap_mul_swap 0 2 4 5 (by decide) (by decide))
  have hs2_mem : a6S2 ∈ alternatingGroup (Fin 6) :=
    mem_alternating_of_swap_mul_swap 0 1 4 5 (by decide) (by decide)
  have hg4_comm : a6G4 * a6R22 = a6R22 * a6G4 := by decide
  have hs2_comm : a6S2 * a6R22 = a6R22 * a6S2 := by decide
  let g4C : Subgroup.centralizer ({a6R22A} : Set (alternatingGroup (Fin 6))) :=
    ⟨⟨a6G4, hg4_mem⟩, by rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; exact Subtype.ext hg4_comm.symm⟩
  let s2C : Subgroup.centralizer ({a6R22A} : Set (alternatingGroup (Fin 6))) :=
    ⟨⟨a6S2, hs2_mem⟩, by rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; exact Subtype.ext hs2_comm.symm⟩
  let f : DihedralGroup 4 →* Subgroup.centralizer ({a6R22A} : Set (alternatingGroup (Fin 6))) :=
    { toFun := fun d => match d with
        | DihedralGroup.r k => g4C ^ k.val
        | DihedralGroup.sr k => s2C * g4C ^ k.val
      map_one' := by change g4C ^ (0 : ZMod 4).val = 1; simp
      map_mul' := fun a b => by
        apply Subtype.ext; apply Subtype.ext
        have hval : ∀ d : DihedralGroup 4, (match d with
            | DihedralGroup.r k => g4C ^ k.val
            | DihedralGroup.sr k => s2C * g4C ^ k.val).1.1 = a6FRaw d := by
          intro d; cases d <;> simp [a6FRaw, g4C, s2C]
        change (match a * b with | DihedralGroup.r k => g4C ^ k.val | DihedralGroup.sr k => s2C * g4C ^ k.val).1.1 =
          (match a with | DihedralGroup.r k => g4C ^ k.val | DihedralGroup.sr k => s2C * g4C ^ k.val).1.1 *
          (match b with | DihedralGroup.r k => g4C ^ k.val | DihedralGroup.sr k => s2C * g4C ^ k.val).1.1
        rw [hval (a * b), hval a, hval b]
        exact hfRaw_mul a b }
  have hval : ∀ d : DihedralGroup 4, (f d).1.1 = a6FRaw d := fun d => by
    cases d <;> simp [f, a6FRaw, g4C, s2C]
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      exact hfRaw_inj a b (by rw [← hval a, ← hval b]; exact congrArg (fun z => z.1.1) hab)
    · intro u
      have hcomm : u.1.1 * a6R22 = a6R22 * u.1.1 :=
        (congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp u.2) a6R22A rfl)).symm
      have hu_app : ∀ i : Fin 6, u.1.1 (a6R22 i) = a6R22 (u.1.1 i) :=
        fun i => congrArg (fun p : Equiv.Perm (Fin 6) => p i) hcomm
      have hsign : Equiv.Perm.sign u.1.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp u.1.2
      have h4 := hu_app 4; have h5 := hu_app 5
      have hr4 : a6R22 4 = 4 := by decide
      have hr5 : a6R22 5 = 5 := by decide
      rw [hr4] at h4; rw [hr5] at h5
      have hne45 : u.1.1 4 ≠ u.1.1 5 := fun he => absurd (u.1.1.injective he) (by decide)
      have h45 : (u.1.1 4 = 4 ∧ u.1.1 5 = 5) ∨ (u.1.1 4 = 5 ∧ u.1.1 5 = 4) :=
        (by decide : ∀ v4 v5 : Fin 6, a6R22 v4 = v4 → a6R22 v5 = v5 → v4 ≠ v5 →
          (v4 = 4 ∧ v5 = 5) ∨ (v4 = 5 ∧ v5 = 4)) (u.1.1 4) (u.1.1 5) h4.symm h5.symm hne45
      have h0 := hu_app 0; have h2 := hu_app 2
      have hr0 : a6R22 0 = 1 := by decide
      have hr2 : a6R22 2 = 3 := by decide
      rw [hr0] at h0; rw [hr2] at h2
      have h0ne : a6R22 (u.1.1 0) ≠ u.1.1 0 := fun he => absurd (u.1.1.injective (h0.trans he)) (by decide)
      have h2ne : a6R22 (u.1.1 2) ≠ u.1.1 2 := fun he => absurd (u.1.1.injective (h2.trans he)) (by decide)
      have h02ne : u.1.1 0 ≠ u.1.1 2 := fun he => absurd (u.1.1.injective he) (by decide)
      have h12ne : a6R22 (u.1.1 0) ≠ u.1.1 2 := fun he => absurd (u.1.1.injective (h0.trans he)) (by decide)
      have hrun : ∀ (sw : Bool), u.1.1 4 = (if sw then 5 else 4) → u.1.1 5 = (if sw then 4 else 5) →
          ∃ d : DihedralGroup 4, f d = u := by
        intro sw hu4 hu5
        obtain ⟨d, ⟨d0, d1, d2, d3, d4, d5⟩ | ⟨d0, d1, d2, d3, d4, d5⟩⟩ :=
          a6_r22_lookup (u.1.1 0) (u.1.1 2) sw h0ne h2ne h02ne h12ne
        · refine ⟨d, Subtype.ext (Subtype.ext ?_)⟩
          rw [hval d]
          exact perm_eq_of_vals6 d0 (d1.trans h0.symm) d2 (d3.trans h2.symm) (d4.trans hu4.symm) (d5.trans hu5.symm)
        · exfalso
          have hu_eq : u.1.1 = (f d).1.1 * Equiv.swap 4 5 := by
            rw [hval d]
            exact perm_eq_of_vals6 d0.symm (h0.trans d1.symm) d2.symm (h2.trans d3.symm) (hu4.trans d4.symm) (hu5.trans d5.symm)
          have hfd : Equiv.Perm.sign (f d).1.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp (f d).1.2
          rw [hu_eq, map_mul, hfd, Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5), one_mul] at hsign
          exact absurd hsign (by decide)
      rcases h45 with ⟨hu4, hu5⟩ | ⟨hu4, hu5⟩
      · exact hrun false hu4 hu5
      · exact hrun true hu4 hu5
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

private lemma a6_cent_r3 :
    IsAbelianOrDihedral (Subgroup.centralizer ({a6R3A} : Set (alternatingGroup (Fin 6)))) := by
  left
  have hcomm_rc : a6R3 * a6C2 = a6C2 * a6R3 := by decide
  have hrc_sign : ∀ a b : Fin 3, Equiv.Perm.sign (a6R3 ^ a.1 * a6C2 ^ b.1) = 1 := by decide
  have hmem9 : ∀ g : Subgroup.centralizer ({a6R3A} : Set (alternatingGroup (Fin 6))),
      ∃ a b : Fin 3, g.1.1 = a6R3 ^ a.1 * a6C2 ^ b.1 := by
    intro g
    have hcomm : g.1.1 * a6R3 = a6R3 * g.1.1 :=
      (congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp g.2) a6R3A rfl)).symm
    have hg_app : ∀ i : Fin 6, g.1.1 (a6R3 i) = a6R3 (g.1.1 i) :=
      fun i => congrArg (fun p : Equiv.Perm (Fin 6) => p i) hcomm
    have hsign : Equiv.Perm.sign g.1.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp g.1.2
    have h1 := hg_app 0; have h2 := hg_app 1; have h3 := hg_app 3; have h4 := hg_app 4
    have hr01 : a6R3 0 = 1 := by decide
    have hr12 : a6R3 1 = 2 := by decide
    have hr33 : a6R3 3 = 3 := by decide
    have hr44 : a6R3 4 = 4 := by decide
    rw [hr01] at h1; rw [hr12] at h2; rw [hr33] at h3; rw [hr44] at h4
    have hv0_ne : a6R3 (g.1.1 0) ≠ g.1.1 0 := fun he => absurd (g.1.1.injective (h1.trans he)) (by decide)
    have hv34 : g.1.1 3 ≠ g.1.1 4 := fun he => absurd (g.1.1.injective he) (by decide)
    have heq_of5 : ∀ p : Equiv.Perm (Fin 6),
        p 0 = g.1.1 0 → p 1 = g.1.1 1 → p 2 = g.1.1 2 → p 3 = g.1.1 3 → p 4 = g.1.1 4 → g.1.1 = p := by
      intro p hp0 hp1 hp2 hp3 hp4
      have hp5 : p 5 = g.1.1 5 := by
        have hne : ∀ j : Fin 6, j ≠ 5 → p 5 ≠ g.1.1 j := by
          intro j hj he
          have : p 5 = p j := he.trans (by fin_cases j <;> first | exact hp0.symm | exact hp1.symm | exact hp2.symm | exact hp3.symm | exact hp4.symm | exact (hj rfl).elim)
          exact hj (p.injective this).symm
        obtain ⟨j, hj⟩ : ∃ j : Fin 6, g.1.1 j = p 5 := ⟨g.1.1⁻¹ (p 5), by simp⟩
        by_cases hj5 : j = 5
        · rw [← hj, hj5]
        · exact (hne j hj5 hj.symm).elim
      exact perm_eq_of_vals6 hp0.symm hp1.symm hp2.symm hp3.symm hp4.symm hp5.symm
    obtain ⟨a, b, ⟨p0, p1, p2, p3, p4⟩ | ⟨p0, p1, p2, p3, p4⟩⟩ :=
      a6_r3_lookup (g.1.1 0) (g.1.1 3) (g.1.1 4) hv0_ne h3.symm h4.symm hv34
    · exact ⟨a, b, heq_of5 _ p0 (p1.trans h1.symm) (p2.trans (h2.trans (congrArg a6R3 h1)).symm) p3 p4⟩
    · exfalso
      have hg_eq : g.1.1 = a6R3 ^ a.1 * a6C2 ^ b.1 * Equiv.swap 4 5 :=
        heq_of5 _ p0 (p1.trans h1.symm) (p2.trans (h2.trans (congrArg a6R3 h1)).symm) p3 p4
      rw [hg_eq, map_mul, hrc_sign a b, Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5), one_mul] at hsign
      exact absurd hsign (by decide)
  intro u v
  apply Subtype.ext; apply Subtype.ext
  change u.1.1 * v.1.1 = v.1.1 * u.1.1
  obtain ⟨a1, b1, hu⟩ := hmem9 u; obtain ⟨a2, b2, hv⟩ := hmem9 v
  rw [hu, hv]
  have hcr : ∀ m n : ℕ, a6C2 ^ m * a6R3 ^ n = a6R3 ^ n * a6C2 ^ m :=
    fun m n => (Commute.pow_pow hcomm_rc n m).symm
  calc a6R3 ^ a1.1 * a6C2 ^ b1.1 * (a6R3 ^ a2.1 * a6C2 ^ b2.1)
      = a6R3 ^ a1.1 * (a6C2 ^ b1.1 * a6R3 ^ a2.1) * a6C2 ^ b2.1 := by group
    _ = a6R3 ^ a1.1 * (a6R3 ^ a2.1 * a6C2 ^ b1.1) * a6C2 ^ b2.1 := by rw [hcr]
    _ = (a6R3 ^ a1.1 * a6R3 ^ a2.1) * (a6C2 ^ b1.1 * a6C2 ^ b2.1) := by group
    _ = (a6R3 ^ a2.1 * a6R3 ^ a1.1) * (a6C2 ^ b2.1 * a6C2 ^ b1.1) := by
        have ha : a6R3 ^ a1.1 * a6R3 ^ a2.1 = a6R3 ^ a2.1 * a6R3 ^ a1.1 := by
          rw [← pow_add, add_comm, pow_add]
        have hb : a6C2 ^ b1.1 * a6C2 ^ b2.1 = a6C2 ^ b2.1 * a6C2 ^ b1.1 := by
          rw [← pow_add, add_comm, pow_add]
        rw [ha, hb]
    _ = a6R3 ^ a2.1 * (a6R3 ^ a1.1 * a6C2 ^ b2.1) * a6C2 ^ b1.1 := by group
    _ = a6R3 ^ a2.1 * (a6C2 ^ b2.1 * a6R3 ^ a1.1) * a6C2 ^ b1.1 := by rw [← hcr]
    _ = a6R3 ^ a2.1 * a6C2 ^ b2.1 * (a6R3 ^ a1.1 * a6C2 ^ b1.1) := by group

private lemma a6_cent_r33 :
    IsAbelianOrDihedral (Subgroup.centralizer ({a6R33A} : Set (alternatingGroup (Fin 6)))) := by
  left
  have hcomm_rc : a6R3 * a6C2 = a6C2 * a6R3 := by decide
  let sw : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
  have hsw_sign : Equiv.Perm.sign sw = -1 := by decide
  have hrc_sign : ∀ a b : Fin 3, Equiv.Perm.sign (a6R3 ^ a.1 * a6C2 ^ b.1) = 1 := by decide
  have hmem9 : ∀ g : Subgroup.centralizer ({a6R33A} : Set (alternatingGroup (Fin 6))),
      ∃ a b : Fin 3, g.1.1 = a6R3 ^ a.1 * a6C2 ^ b.1 := by
    intro g
    have hcomm : g.1.1 * a6R33 = a6R33 * g.1.1 :=
      (congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp g.2) a6R33A rfl)).symm
    have hg_app : ∀ i : Fin 6, g.1.1 (a6R33 i) = a6R33 (g.1.1 i) :=
      fun i => congrArg (fun p : Equiv.Perm (Fin 6) => p i) hcomm
    have hsign : Equiv.Perm.sign g.1.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp g.1.2
    have h0 := hg_app 0; have h1 := hg_app 1; have h3 := hg_app 3; have h4 := hg_app 4
    have hr0 : a6R33 0 = 1 := by decide
    have hr1 : a6R33 1 = 2 := by decide
    have hr3' : a6R33 3 = 4 := by decide
    have hr4' : a6R33 4 = 5 := by decide
    rw [hr0] at h0; rw [hr1] at h1; rw [hr3'] at h3; rw [hr4'] at h4
    have h03 : g.1.1 0 ≠ g.1.1 3 := fun he => absurd (g.1.1.injective he) (by decide)
    have h13 : a6R33 (g.1.1 0) ≠ g.1.1 3 := fun he => absurd (g.1.1.injective (h0.trans he)) (by decide)
    have h23 : a6R33 (a6R33 (g.1.1 0)) ≠ g.1.1 3 := fun he =>
      absurd (g.1.1.injective ((h1.trans (congrArg a6R33 h0)).trans he)) (by decide)
    obtain ⟨a, b, ⟨p0, p1, p2, p3, p4, p5⟩ | ⟨p0, p1, p2, p3, p4, p5⟩⟩ :=
      a6_r33_lookup (g.1.1 0) (g.1.1 3) h03 h13 h23
    · exact ⟨a, b, perm_eq_of_vals6 p0.symm (h0.trans p1.symm) ((h1.trans (congrArg a6R33 h0)).trans p2.symm)
        p3.symm (h3.trans p4.symm) ((h4.trans (congrArg a6R33 h3)).trans p5.symm)⟩
    · exfalso
      have hg_eq : g.1.1 = sw * (a6R3 ^ a.1 * a6C2 ^ b.1) :=
        perm_eq_of_vals6 p0.symm (h0.trans p1.symm) ((h1.trans (congrArg a6R33 h0)).trans p2.symm)
          p3.symm (h3.trans p4.symm) ((h4.trans (congrArg a6R33 h3)).trans p5.symm)
      rw [hg_eq, map_mul, hsw_sign, hrc_sign a b, mul_one] at hsign
      exact absurd hsign (by decide)
  intro u v
  apply Subtype.ext; apply Subtype.ext
  change u.1.1 * v.1.1 = v.1.1 * u.1.1
  obtain ⟨a1, b1, hu⟩ := hmem9 u; obtain ⟨a2, b2, hv⟩ := hmem9 v
  rw [hu, hv]
  have hcr : ∀ m n : ℕ, a6C2 ^ m * a6R3 ^ n = a6R3 ^ n * a6C2 ^ m :=
    fun m n => (Commute.pow_pow hcomm_rc n m).symm
  calc a6R3 ^ a1.1 * a6C2 ^ b1.1 * (a6R3 ^ a2.1 * a6C2 ^ b2.1)
      = a6R3 ^ a1.1 * (a6C2 ^ b1.1 * a6R3 ^ a2.1) * a6C2 ^ b2.1 := by group
    _ = a6R3 ^ a1.1 * (a6R3 ^ a2.1 * a6C2 ^ b1.1) * a6C2 ^ b2.1 := by rw [hcr]
    _ = (a6R3 ^ a1.1 * a6R3 ^ a2.1) * (a6C2 ^ b1.1 * a6C2 ^ b2.1) := by group
    _ = (a6R3 ^ a2.1 * a6R3 ^ a1.1) * (a6C2 ^ b2.1 * a6C2 ^ b1.1) := by
        have ha : a6R3 ^ a1.1 * a6R3 ^ a2.1 = a6R3 ^ a2.1 * a6R3 ^ a1.1 := by
          rw [← pow_add, add_comm, pow_add]
        have hb : a6C2 ^ b1.1 * a6C2 ^ b2.1 = a6C2 ^ b2.1 * a6C2 ^ b1.1 := by
          rw [← pow_add, add_comm, pow_add]
        rw [ha, hb]
    _ = a6R3 ^ a2.1 * (a6R3 ^ a1.1 * a6C2 ^ b2.1) * a6C2 ^ b1.1 := by group
    _ = a6R3 ^ a2.1 * (a6C2 ^ b2.1 * a6R3 ^ a1.1) * a6C2 ^ b1.1 := by rw [← hcr]
    _ = a6R3 ^ a2.1 * a6C2 ^ b2.1 * (a6R3 ^ a1.1 * a6C2 ^ b1.1) := by group

private lemma a6_cent_r42 :
    IsAbelianOrDihedral (Subgroup.centralizer ({a6R42A} : Set (alternatingGroup (Fin 6)))) := by
  left
  have hr42_sign : ∀ k : Fin 4, Equiv.Perm.sign (a6R42 ^ k.1) = 1 := fun k => by
    rw [map_pow, show Equiv.Perm.sign a6R42 = 1 from Equiv.Perm.mem_alternatingGroup.mp a6R42A.2, one_pow]
  have hpow : ∀ g : Subgroup.centralizer ({a6R42A} : Set (alternatingGroup (Fin 6))),
      ∃ k : Fin 4, g.1.1 = a6R42 ^ k.1 := by
    intro g
    have hcomm : g.1.1 * a6R42 = a6R42 * g.1.1 :=
      (congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp g.2) a6R42A rfl)).symm
    have hg_app : ∀ i : Fin 6, g.1.1 (a6R42 i) = a6R42 (g.1.1 i) :=
      fun i => congrArg (fun p : Equiv.Perm (Fin 6) => p i) hcomm
    have hsign : Equiv.Perm.sign g.1.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp g.1.2
    have h0 := hg_app 0; have h1 := hg_app 1; have h2 := hg_app 2; have h4 := hg_app 4
    have hr0 : a6R42 0 = 1 := by decide
    have hr1 : a6R42 1 = 2 := by decide
    have hr2 : a6R42 2 = 3 := by decide
    have hr4 : a6R42 4 = 5 := by decide
    rw [hr0] at h0; rw [hr1] at h1; rw [hr2] at h2; rw [hr4] at h4
    have hg_sq : ∀ i : Fin 6, g.1.1 ((a6R42 * a6R42) i) = (a6R42 * a6R42) (g.1.1 i) := fun i => by
      simp only [Equiv.Perm.mul_apply]
      exact (hg_app (a6R42 i)).trans (congrArg a6R42 (hg_app i))
    have h4s : (a6R42 * a6R42) (g.1.1 4) = g.1.1 4 := by
      have := hg_sq 4; have hf : (a6R42 * a6R42) 4 = 4 := by decide
      rw [hf] at this; exact this.symm
    have h0s : (a6R42 * a6R42) (g.1.1 0) ≠ g.1.1 0 := fun he => by
      have := (hg_sq 0).trans he
      exact absurd (g.1.1.injective this) (by decide)
    have h2' : g.1.1 2 = a6R42 (a6R42 (g.1.1 0)) := h1.trans (congrArg a6R42 h0)
    have h3' : g.1.1 3 = a6R42 (a6R42 (a6R42 (g.1.1 0))) := h2.trans (congrArg a6R42 h2')
    obtain ⟨k, ⟨p0, p1, p2, p3, p4, p5⟩ | ⟨p0, p1, p2, p3, p4, p5⟩⟩ :=
      a6_r42_lookup (g.1.1 0) (g.1.1 4) h0s h4s
    · exact ⟨k, perm_eq_of_vals6 p0.symm (h0.trans p1.symm) (h2'.trans p2.symm)
        (h3'.trans p3.symm) p4.symm (h4.trans p5.symm)⟩
    · exfalso
      have hg_eq : g.1.1 = a6R42 ^ k.1 * Equiv.swap 4 5 :=
        perm_eq_of_vals6 p0.symm (h0.trans p1.symm) (h2'.trans p2.symm)
          (h3'.trans p3.symm) p4.symm (h4.trans p5.symm)
      rw [hg_eq, map_mul, hr42_sign k, Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5), one_mul] at hsign
      exact absurd hsign (by decide)
  intro u v
  apply Subtype.ext; apply Subtype.ext
  change u.1.1 * v.1.1 = v.1.1 * u.1.1
  obtain ⟨ku, hku⟩ := hpow u; obtain ⟨kv, hkv⟩ := hpow v
  rw [hku, hkv, ← pow_add, add_comm, pow_add]

private lemma a6_cent_r5 :
    IsAbelianOrDihedral (Subgroup.centralizer ({a6R5A} : Set (alternatingGroup (Fin 6)))) := by
  left
  have hpow : ∀ g : Subgroup.centralizer ({a6R5A} : Set (alternatingGroup (Fin 6))),
      ∃ k : Fin 5, g.1.1 = a6R5 ^ k.1 := by
    intro g
    have hcomm : g.1.1 * a6R5 = a6R5 * g.1.1 :=
      (congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp g.2) a6R5A rfl)).symm
    have hg_app : ∀ i : Fin 6, g.1.1 (a6R5 i) = a6R5 (g.1.1 i) :=
      fun i => congrArg (fun p : Equiv.Perm (Fin 6) => p i) hcomm
    have hfix5 : g.1.1 5 = 5 := by
      have h5 := hg_app 5
      have hr5' : a6R5 5 = 5 := by decide
      rw [hr5'] at h5
      exact (by decide : ∀ v : Fin 6, a6R5 v = v → v = 5) (g.1.1 5) h5.symm
    have hg_pow : ∀ j : ℕ, g.1.1 ((a6R5 ^ j) 0) = (a6R5 ^ j) (g.1.1 0) := fun j =>
      congrArg (fun p : Equiv.Perm (Fin 6) => p 0) (Commute.pow_right hcomm j)
    have hne5 : g.1.1 0 ≠ 5 := fun he =>
      absurd (g.1.1.injective (he.trans hfix5.symm)) (by decide)
    have h0_eq : ∃ k : Fin 5, g.1.1 0 = (a6R5 ^ k.1) 0 := by
      generalize hv0 : g.1.1 0 = v0
      rw [hv0] at hne5
      fin_cases v0
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨4, by decide⟩
      · exact (hne5 rfl).elim
    obtain ⟨k, hk⟩ := h0_eq
    refine ⟨k, ?_⟩
    ext i
    by_cases hi5 : i = 5
    · subst hi5
      have hr5k : (a6R5 ^ k.1) 5 = 5 := by fin_cases k <;> decide
      rw [hfix5, hr5k]
    · have hi : ∃ j : Fin 5, i = (a6R5 ^ j.1) 0 := by
        fin_cases i
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩
        · exact ⟨4, by decide⟩
        · exact (hi5 rfl).elim
      obtain ⟨j, rfl⟩ := hi
      rw [hg_pow j.1, hk, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add]
  intro u v
  apply Subtype.ext; apply Subtype.ext
  change u.1.1 * v.1.1 = v.1.1 * u.1.1
  obtain ⟨ku, hku⟩ := hpow u; obtain ⟨kv, hkv⟩ := hpow v
  rw [hku, hkv, ← pow_add, add_comm, pow_add]

/-- Every non-identity centralizer in `A_6` is abelian or dihedral (`D_8` for `(2,2)`, abelian for
all other cycle types; zero slow `decide`!). -/
lemma a6_centralizer_abelian_or_dihedral (x : alternatingGroup (Fin 6)) (hx : x ≠ 1) :
    IsAbelianOrDihedral (Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 6)))) := by
  have hr22_ct : a6R22.cycleType = {2, 2} := by
    have hd : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 6) 1) (Equiv.swap 2 3) := by
      intro i; fin_cases i <;> decide
    change (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 2 3).cycleType = {2, 2}
    rw [Equiv.Perm.Disjoint.cycleType_mul hd, cycleType_swap_fin (by decide), cycleType_swap_fin (by decide)]; rfl
  have hr3_ct : a6R3.cycleType = {3} := cycleType_three_fin (by decide) (by decide) (by decide)
  have hc2_ct : a6C2.cycleType = {3} := cycleType_three_fin (by decide) (by decide) (by decide)
  have hr33_ct : a6R33.cycleType = {3, 3} := by
    have hd : Equiv.Perm.Disjoint a6R3 a6C2 := by intro i; fin_cases i <;> decide
    change (a6R3 * a6C2).cycleType = {3, 3}
    rw [Equiv.Perm.Disjoint.cycleType_mul hd, hr3_ct, hc2_ct]; rfl
  have hr42_ct : a6R42.cycleType = {4, 2} := by
    let cyc4 : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1
    have hd : Equiv.Perm.Disjoint cyc4 (Equiv.swap 4 5) := by intro i; fin_cases i <;> decide
    have h4 : cyc4.IsCycle := by
      refine ⟨0, by decide, fun i hi => ?_⟩
      fin_cases i
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exfalso; exact hi (by decide)
      · exfalso; exact hi (by decide)
    have h4_ct : cyc4.cycleType = {4} := by
      rw [h4.cycleType]
      have hcard : cyc4.support = {0, 1, 2, 3} := by ext i; fin_cases i <;> decide
      rw [hcard]; decide
    change (cyc4 * Equiv.swap 4 5).cycleType = {4, 2}
    rw [Equiv.Perm.Disjoint.cycleType_mul hd, h4_ct, cycleType_swap_fin (by decide)]; rfl
  have hr5_ct : a6R5.cycleType = {5} := by
    have hcyc : a6R5.IsCycle := by
      refine ⟨0, by decide, fun i hi => ?_⟩
      fin_cases i
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨4, by decide⟩
      · exfalso; exact hi (by decide)
    rw [hcyc.cycleType]
    have hcard : a6R5.support = {0, 1, 2, 3, 4} := by ext i; fin_cases i <;> decide
    rw [hcard]; decide
  have hct_cases :
      x.1.cycleType = a6R22.cycleType ∨ x.1.cycleType = a6R3.cycleType ∨
      x.1.cycleType = a6R33.cycleType ∨ x.1.cycleType = a6R42.cycleType ∨
      x.1.cycleType = a6R5.cycleType := by
    rw [hr22_ct, hr3_ct, hr33_ct, hr42_ct, hr5_ct]
    have hsum : x.1.cycleType.sum ≤ 6 := by
      have := Equiv.Perm.sum_cycleType x.1
      have hcard : x.1.support.card ≤ 6 := by simpa using Finset.card_le_univ x.1.support
      omega
    have hge2 : ∀ a ∈ x.1.cycleType, 2 ≤ a := fun _ ha => Equiv.Perm.two_le_of_mem_cycleType ha
    have hne0 : x.1.cycleType ≠ 0 := fun h0 => hx (Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp h0))
    have hsign : Equiv.Perm.sign x.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp x.2
    have heven : Even (x.1.cycleType.sum + Multiset.card x.1.cycleType) := by
      have hs := Equiv.Perm.sign_of_cycleType x.1
      rw [hsign] at hs
      exact (neg_one_pow_eq_one_iff_even (by decide)).mp hs.symm
    set L := x.1.cycleType.sort (· ≤ ·)
    have hL_perm : (L : Multiset ℕ) = x.1.cycleType := Multiset.sort_eq x.1.cycleType (· ≤ ·)
    have hL_sum : L.sum ≤ 6 := by simpa [← hL_perm] using hsum
    have hL_ge2 : ∀ a ∈ L, 2 ≤ a := fun a ha => hge2 a (hL_perm ▸ Multiset.mem_coe.mpr ha)
    have hL_ne : L ≠ [] := fun h => hne0 (by rw [← hL_perm, h]; rfl)
    have hL_sorted : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have hL_even : Even (L.sum + L.length) := by simpa [← hL_perm] using heven
    rw [← hL_perm]
    match L, hL_ne, hL_sum, hL_ge2, hL_sorted, hL_even with
    | [a], _, h1, h2, _, h4 =>
      have ha2 := h2 a (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at h1 h4
      rcases h4 with ⟨k, hk⟩
      have ha : a = 3 ∨ a = 5 := by omega
      rcases ha with rfl | rfl
      · right; left; rfl
      · right; right; right; right; rfl
    | [a, b], _, h1, h2, h3, h4 =>
      have ha2 := h2 a (by simp); have hb2 := h2 b (by simp)
      have hab : a ≤ b := (List.pairwise_cons.mp h3).1 b (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at h1 h4
      rcases h4 with ⟨k, hk⟩
      have hpair : (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) ∨ (a = 2 ∧ b = 4) := by omega
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rfl
      · right; right; left; rfl
      · right; right; right; left
        change ({2, 4} : Multiset ℕ) = {4, 2}
        exact Multiset.pair_comm 2 4
    | [a, b, c], _, h1, h2, _, h4 =>
      have ha2 := h2 a (by simp); have hb2 := h2 b (by simp); have hc2 := h2 c (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at h1 h4
      rcases h4 with ⟨k, hk⟩; omega
    | a :: b :: c :: d :: _, _, h1, h2, _, _ =>
      have ha2 := h2 a (by simp); have hb2 := h2 b (by simp)
      have hc2 := h2 c (by simp); have hd2 := h2 d (by simp)
      simp only [List.sum_cons] at h1; omega
  have htransfer : ∀ (r : alternatingGroup (Fin 6)), x.1.cycleType = r.1.cycleType →
      IsAbelianOrDihedral (Subgroup.centralizer ({r} : Set (alternatingGroup (Fin 6)))) →
      IsAbelianOrDihedral (Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 6)))) := by
    intro r hct hr
    obtain ⟨e⟩ := alternating_conj_centralizer_equiv (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct)
    rcases hr with hab | ⟨m, ⟨ed⟩⟩
    · left; intro a b; exact e.injective (by rw [map_mul, map_mul, hab])
    · right; exact ⟨m, ⟨e.trans ed⟩⟩
  rcases hct_cases with hct | hct | hct | hct | hct
  · exact htransfer a6R22A hct a6_cent_r22
  · exact htransfer a6R3A hct a6_cent_r3
  · exact htransfer a6R33A hct a6_cent_r33
  · exact htransfer a6R42A hct a6_cent_r42
  · exact htransfer a6R5A hct a6_cent_r5

/-- `center (SL_n(ZMod 2)) = ⊥` for every `n`. -/
lemma center_sl_zmod2_bot (n : ℕ) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  change A.1 = 1
  rw [Subgroup.mem_center_iff] at hA
  have hoff : ∀ i j : Fin n, i ≠ j → A.1 i j = 0 := by
    intro i j hij
    let E' : Matrix.SpecialLinearGroup (Fin n) (ZMod 2) :=
      ⟨Matrix.transvection j i 1, Matrix.det_transvection_of_ne j i hij.symm 1⟩
    have hEA' : E'.1 * A.1 = A.1 * E'.1 := congrArg Subtype.val (hA E')
    have hii2 : (Matrix.transvection j i (1 : ZMod 2) * A.1) i i =
        (A.1 * Matrix.transvection j i (1 : ZMod 2)) i i := congrFun (congrFun hEA' i) i
    have hL : (Matrix.transvection j i (1 : ZMod 2) * A.1) i i = A.1 i i := by
      simp [Matrix.transvection, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.single, hij.symm]
    have hR : (A.1 * Matrix.transvection j i (1 : ZMod 2)) i i = A.1 i i + A.1 i j := by
      rw [Matrix.mul_transvection_apply_same]; ring
    rw [hL, hR] at hii2
    linear_combination -hii2
  ext i j
  by_cases hij : i = j
  · subst hij
    generalize hx : A.1 i i = x
    have hfin : x = 0 ∨ x = 1 := by
      rcases x with ⟨v, hv⟩
      interval_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hfin with h0 | h1
    · exfalso
      have hdet0 : A.1.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i (fun k => by
        by_cases hki : i = k
        · subst hki; exact hx.trans h0
        · exact hoff i k hki)
      rw [A.2] at hdet0
      exact one_ne_zero hdet0
    · simpa [Matrix.one_apply] using h1
  · simpa [Matrix.one_apply, hij] using hoff i j hij

/-- Nontrivial homomorphism `PSL_3(𝔽_2) →* S_7` via linear action on `(𝔽_2)^3 \ {0}`. -/
private lemma exists_psl3_2_perm7 :
    ∃ φ : PSL 3 (ZMod 2) →* Equiv.Perm (Fin 7), ∃ g, φ g ≠ 1 := by
  let V := { v : Fin 3 → ZMod 2 // v ≠ 0 }
  have hcardV : Fintype.card V = 7 := by decide
  let e : V ≃ Fin 7 := Fintype.equivFinOfCardEq hcardV
  let actSL : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) →* Equiv.Perm V :=
    { toFun := fun M =>
        { toFun := fun v => ⟨M.1.mulVec v.1, by
            intro h0
            have h1 : M⁻¹.1.mulVec (M.1.mulVec v.1) = 0 := by rw [h0, Matrix.mulVec_zero]
            rw [Matrix.mulVec_mulVec, sl_inv_mul_val M, Matrix.one_mulVec] at h1
            exact v.2 h1⟩
          invFun := fun v => ⟨M⁻¹.1.mulVec v.1, by
            intro h0
            have h1 : M.1.mulVec (M⁻¹.1.mulVec v.1) = 0 := by rw [h0, Matrix.mulVec_zero]
            rw [Matrix.mulVec_mulVec, sl_mul_inv_val M, Matrix.one_mulVec] at h1
            exact v.2 h1⟩
          left_inv := fun v => Subtype.ext (by
            dsimp only
            rw [Matrix.mulVec_mulVec, sl_inv_mul_val M, Matrix.one_mulVec])
          right_inv := fun v => Subtype.ext (by
            dsimp only
            rw [Matrix.mulVec_mulVec, sl_mul_inv_val M, Matrix.one_mulVec]) }
      map_one' := by ext v; simp
      map_mul' := fun A B => by ext v; simp [Matrix.mulVec_mulVec] }
  let actFin7 : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) →* Equiv.Perm (Fin 7) :=
    (permCongrMulEquiv e).toMonoidHom.comp actSL
  let φ : PSL 3 (ZMod 2) →* Equiv.Perm (Fin 7) :=
    QuotientGroup.lift _ actFin7 (by
      intro M hM
      rw [center_sl_zmod2_bot] at hM
      rw [Subgroup.mem_bot.mp hM]; exact actFin7.ker.one_mem)
  let E01 : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) :=
    ⟨Matrix.transvection 0 1 1, Matrix.det_transvection_of_ne 0 1 (by decide) 1⟩
  refine ⟨φ, toPSL 3 (ZMod 2) E01, ?_⟩
  intro h1
  have hact1 : actSL E01 = 1 :=
    (permCongrMulEquiv e).injective (by simpa [φ, actFin7] using h1)
  let e1 : V := ⟨![0, 1, 0], by decide⟩
  have hev := congrArg (fun f : Equiv.Perm V => (f e1).1 0) hact1
  have hval : (Matrix.transvection (0 : Fin 3) 1 (1 : ZMod 2)).mulVec ![0, 1, 0] 0 = 1 := by decide
  simp [actSL, E01, e1, hval] at hev

/-! ### Explicit isomorphism `A_8 ≃* SL_4(𝔽_2)` via the 15 `{4,4}`-partition tables -/

private def a8Table7 : Fin 16 → List ℕ
  | ⟨1, _⟩  => [15, 51, 85, 105, 153, 165, 195]
  | ⟨2, _⟩  => [15, 57, 83, 101, 149, 163, 201]
  | ⟨3, _⟩  => [15, 53, 89, 99, 147, 169, 197]
  | ⟨4, _⟩  => [45, 51, 71, 89, 139, 149, 225]
  | ⟨5, _⟩  => [29, 51, 75, 101, 135, 169, 209]
  | ⟨6, _⟩  => [27, 39, 77, 113, 149, 169, 195]
  | ⟨7, _⟩  => [23, 43, 89, 101, 141, 177, 195]
  | ⟨8, _⟩  => [43, 53, 77, 83, 135, 153, 225]
  | ⟨9, _⟩  => [23, 45, 75, 113, 153, 163, 197]
  | ⟨10, _⟩ => [29, 39, 83, 105, 139, 177, 197]
  | ⟨11, _⟩ => [27, 53, 71, 105, 141, 163, 209]
  | ⟨12, _⟩ => [39, 57, 75, 85, 141, 147, 225]
  | ⟨13, _⟩ => [27, 45, 85, 99, 135, 177, 201]
  | ⟨14, _⟩ => [23, 57, 77, 99, 139, 165, 209]
  | ⟨15, _⟩ => [29, 43, 71, 113, 147, 165, 201]
  | _       => []

private def vecToFin16 (v : Fin 4 → ZMod 2) : Fin 16 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val, by
    have h0 := ZMod.val_lt (v 0); have h1 := ZMod.val_lt (v 1)
    have h2 := ZMod.val_lt (v 2); have h3 := ZMod.val_lt (v 3)
    omega⟩

private def fin16ToVec (k : Fin 16) : Fin 4 → ZMod 2 :=
  fun i => (((k.1 >>> i.1) % 2 : ℕ) : ZMod 2)

private lemma vecToFin16_fin16ToVec (k : Fin 16) : vecToFin16 (fin16ToVec k) = k := by
  revert k; decide

private lemma fin16ToVec_vecToFin16 (v : Fin 4 → ZMod 2) : fin16ToVec (vecToFin16 v) = v := by
  have hval : ∀ (a0 a1 a2 a3 : ZMod 2) (i : Fin 4),
      fin16ToVec (vecToFin16 ![a0, a1, a2, a3]) i = ![a0, a1, a2, a3] i := by decide
  have hv : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
  rw [hv]
  funext i
  exact hval (v 0) (v 1) (v 2) (v 3) i

private def a8HasMask (k : Fin 16) (m : Fin 256) : Bool :=
  (m.1 ∈ a8Table7 k) || ((255 - m.1) ∈ a8Table7 k)

private def boolFunToMask (s : Fin 8 → Bool) : Fin 256 :=
  ⟨(if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0) +
   (if s 3 then 8 else 0) + (if s 4 then 16 else 0) + (if s 5 then 32 else 0) +
   (if s 6 then 64 else 0) + (if s 7 then 128 else 0), by
    split_ifs <;> omega⟩

private def maskToBoolFun (m : Fin 256) : Fin 8 → Bool :=
  fun i => m.1.testBit i.1

private lemma boolFunToMask_maskToBoolFun (m : Fin 256) :
    boolFunToMask (maskToBoolFun m) = m := by
  have hstep : ∀ n : ℕ, (if n.testBit 0 then 1 else 0) + 2 * (n / 2) = n := by
    intro n
    rw [Nat.testBit_zero]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h] <;> omega
  have htb : ∀ (n k : ℕ), n.testBit (k + 1) = (n / 2).testBit k := by
    intro n k; exact Nat.testBit_succ n k
  apply Fin.ext
  change (if m.1.testBit 0 then 1 else 0) + (if m.1.testBit 1 then 2 else 0) +
    (if m.1.testBit 2 then 4 else 0) + (if m.1.testBit 3 then 8 else 0) +
    (if m.1.testBit 4 then 16 else 0) + (if m.1.testBit 5 then 32 else 0) +
    (if m.1.testBit 6 then 64 else 0) + (if m.1.testBit 7 then 128 else 0) = m.1
  have hmul_ite : ∀ (b : Bool) (c : ℕ), (if b then c else 0) = c * (if b then 1 else 0) := by
    intro b c; cases b <;> simp
  rw [hmul_ite _ 2, hmul_ite _ 4, hmul_ite _ 8, hmul_ite _ 16, hmul_ite _ 32, hmul_ite _ 64, hmul_ite _ 128]
  set n0 := m.1
  set n1 := n0 / 2; set n2 := n1 / 2; set n3 := n2 / 2; set n4 := n3 / 2
  set n5 := n4 / 2; set n6 := n5 / 2; set n7 := n6 / 2
  have e0 := hstep n0; have e1 := hstep n1; have e2 := hstep n2; have e3 := hstep n3
  have e4 := hstep n4; have e5 := hstep n5; have e6 := hstep n6; have e7 := hstep n7
  have h7_0 : n7 / 2 = 0 := by have := m.2; omega
  have b1 : n0.testBit 1 = n1.testBit 0 := htb n0 0
  have b2 : n0.testBit 2 = n2.testBit 0 := (htb n0 1).trans (htb n1 0)
  have b3 : n0.testBit 3 = n3.testBit 0 := (htb n0 2).trans ((htb n1 1).trans (htb n2 0))
  have b4 : n0.testBit 4 = n4.testBit 0 := (htb n0 3).trans ((htb n1 2).trans ((htb n2 1).trans (htb n3 0)))
  have b5 : n0.testBit 5 = n5.testBit 0 := (htb n0 4).trans ((htb n1 3).trans ((htb n2 2).trans ((htb n3 1).trans (htb n4 0))))
  have b6 : n0.testBit 6 = n6.testBit 0 := (htb n0 5).trans ((htb n1 4).trans ((htb n2 3).trans ((htb n3 2).trans ((htb n4 1).trans (htb n5 0)))))
  have b7 : n0.testBit 7 = n7.testBit 0 := (htb n0 6).trans ((htb n1 5).trans ((htb n2 4).trans ((htb n3 3).trans ((htb n4 2).trans ((htb n5 1).trans (htb n6 0))))))
  rw [b1, b2, b3, b4, b5, b6, b7]
  omega

private lemma testBit_bit_sum (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8) :
    (((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0) : ℕ).testBit i.1) =
    match i with
    | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
    | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7 := by
  have hcons0 : ∀ (b : Bool) (n : ℕ), ((if b then 1 else 0) + 2 * n).testBit 0 = b := by
    intro b n; rw [Nat.testBit_zero]; cases b <;> simp
  have hconsS : ∀ (b : Bool) (n k : ℕ), ((if b then 1 else 0) + 2 * n).testBit (k + 1) = n.testBit k := by
    intro b n k; rw [Nat.testBit_succ]; congr 1
    cases b
    · simp
    · simp; omega
  have hnest : (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0) =
      (if b0 then 1 else 0) + 2 * ((if b1 then 1 else 0) + 2 * ((if b2 then 1 else 0) +
      2 * ((if b3 then 1 else 0) + 2 * ((if b4 then 1 else 0) + 2 * ((if b5 then 1 else 0) +
      2 * ((if b6 then 1 else 0) + 2 * ((if b7 then 1 else 0) + 2 * 0))))))) := by
    have hm : ∀ (b : Bool) (c : ℕ), (if b then c else 0) = c * (if b then 1 else 0) := by
      intro b c; cases b <;> simp
    rw [hm b1 2, hm b2 4, hm b3 8, hm b4 16, hm b5 32, hm b6 64, hm b7 128]; ring
  rw [hnest]
  rcases i with ⟨k, hk⟩
  interval_cases k
  · exact hcons0 _ _
  · rw [hconsS, hcons0]
  · rw [hconsS, hconsS, hcons0]
  · rw [hconsS, hconsS, hconsS, hcons0]
  · rw [hconsS, hconsS, hconsS, hconsS, hcons0]
  · rw [hconsS, hconsS, hconsS, hconsS, hconsS, hcons0]
  · rw [hconsS, hconsS, hconsS, hconsS, hconsS, hconsS, hcons0]
  · rw [hconsS, hconsS, hconsS, hconsS, hconsS, hconsS, hconsS, hcons0]

private lemma maskToBoolFun_boolFunToMask (s : Fin 8 → Bool) :
    maskToBoolFun (boolFunToMask s) = s := by
  funext i
  have h := testBit_bit_sum (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) i
  change (boolFunToMask s).1.testBit i.1 = s i
  unfold boolFunToMask
  dsimp only
  rw [h]
  fin_cases i <;> rfl

private def permMask (g : Equiv.Perm (Fin 8)) (m : Fin 256) : Fin 256 :=
  boolFunToMask (fun i => maskToBoolFun m (g⁻¹ i))

private lemma permMask_one (m : Fin 256) : permMask 1 m = m := by
  simp [permMask, boolFunToMask_maskToBoolFun]

private lemma permMask_mul (g₁ g₂ : Equiv.Perm (Fin 8)) (m : Fin 256) :
    permMask (g₁ * g₂) m = permMask g₁ (permMask g₂ m) := by
  simp [permMask, maskToBoolFun_boolFunToMask, Equiv.Perm.mul_apply]

private lemma permMask_comp (g : Equiv.Perm (Fin 8)) (m : Fin 256) :
    permMask g ⟨255 - m.1, by omega⟩ = ⟨255 - (permMask g m).1, by omega⟩ := by
  have hcomp_sum : ∀ s : Fin 8 → Bool,
      (boolFunToMask (fun i => !(s i))).1 = 255 - (boolFunToMask s).1 := by
    intro s
    have hadd : (boolFunToMask (fun i => !(s i))).1 + (boolFunToMask s).1 = 255 := by
      unfold boolFunToMask; dsimp only
      have h2 : ∀ k : ℕ, ∀ b : Bool, (if !b then k else 0) + (if b then k else 0) = k := by
        intro k b; cases b <;> simp
      have := h2 1 (s 0); have := h2 2 (s 1); have := h2 4 (s 2); have := h2 8 (s 3)
      have := h2 16 (s 4); have := h2 32 (s 5); have := h2 64 (s 6); have := h2 128 (s 7)
      omega
    omega
  have hcomp_bit : ∀ (x : Fin 256) (i : Fin 8),
      maskToBoolFun ⟨255 - x.1, by omega⟩ i = !(maskToBoolFun x i) := by
    intro x i
    have hbf : (⟨255 - x.1, by omega⟩ : Fin 256) = boolFunToMask (fun j => !(maskToBoolFun x j)) := by
      apply Fin.ext
      rw [hcomp_sum (maskToBoolFun x), boolFunToMask_maskToBoolFun]
    rw [hbf, maskToBoolFun_boolFunToMask]
  apply Fin.ext
  unfold permMask
  have hfun : (fun i => maskToBoolFun ⟨255 - m.1, by omega⟩ (g⁻¹ i)) =
      (fun i => !(maskToBoolFun m (g⁻¹ i))) := by
    funext i; exact hcomp_bit m (g⁻¹ i)
  rw [hfun, hcomp_sum]

private lemma a8HasMask_inj (k₁ k₂ : Fin 16) (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0)
    (heq : ∀ m : Fin 256, a8HasMask k₁ m = a8HasMask k₂ m) : k₁ = k₂ := by
  have hcheck : ∀ a b : Fin 16, a ≠ 0 → b ≠ 0 →
      (∀ n ∈ a8Table7 a, n ∈ a8Table7 b ∨ (255 - n) ∈ a8Table7 b) → a = b := by decide
  have hlt : ∀ a : Fin 16, ∀ n ∈ a8Table7 a, n < 256 := by decide
  refine hcheck k₁ k₂ h1 h2 (fun n hn => ?_)
  have h := heq ⟨n, hlt k₁ n hn⟩
  simp only [a8HasMask, hn, decide_true, Bool.true_or] at h
  exact (Bool.or_eq_true _ _).mp h.symm |>.imp decide_eq_true_eq.mp decide_eq_true_eq.mp

private lemma a8HasMask_card14 (k : Fin 16) (hk : k ≠ 0) :
    (Finset.univ.filter (fun m : Fin 256 => a8HasMask k m = true)).card = 14 := by
  let L : List ℕ := a8Table7 k ++ (a8Table7 k).map (fun n => 255 - n)
  have hL_props : ∀ a : Fin 16, a ≠ 0 →
      (a8Table7 a ++ (a8Table7 a).map (fun n => 255 - n)).Nodup ∧
      (a8Table7 a ++ (a8Table7 a).map (fun n => 255 - n)).length = 14 ∧
      ∀ n ∈ (a8Table7 a ++ (a8Table7 a).map (fun n => 255 - n)), n < 256 := by decide
  obtain ⟨hnodup, hlen, hlt⟩ := hL_props k hk
  have hS_eq : (Finset.univ.filter (fun m : Fin 256 => a8HasMask k m = true)).image Fin.val = L.toFinset := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, L,
      List.mem_append, List.mem_map, a8HasMask, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨m, hm1 | hm2, rfl⟩
      · exact Or.inl hm1
      · exact Or.inr ⟨255 - m.1, hm2, by omega⟩
    · rintro (hn1 | ⟨x, hx, rfl⟩)
      · exact ⟨⟨n, hlt n (List.mem_append_left _ hn1)⟩, Or.inl hn1, rfl⟩
      · have hxlt : x < 256 := hlt x (List.mem_append_left _ hx)
        exact ⟨⟨255 - x, by omega⟩, Or.inr (by rwa [show 255 - (255 - x) = x by omega]), rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hS_eq, List.toFinset_card_of_nodup hnodup, hlen]

private def a8GenMat (k : Fin 6) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  match k with
  | ⟨0, _⟩ => !![0, 1, 1, 1; 1, 1, 1, 0; 0, 0, 1, 1; 0, 0, 1, 0]
  | ⟨1, _⟩ => !![1, 1, 0, 1; 1, 0, 1, 1; 0, 0, 0, 1; 0, 0, 1, 1]
  | ⟨2, _⟩ => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1]
  | ⟨3, _⟩ => !![1, 1, 1, 1; 0, 1, 0, 1; 1, 0, 0, 1; 0, 1, 0, 0]
  | ⟨4, _⟩ => !![1, 0, 1, 0; 1, 1, 1, 1; 1, 0, 0, 0; 0, 1, 1, 0]
  | ⟨5, _⟩ => !![0, 1, 0, 1; 1, 0, 1, 0; 1, 0, 1, 1; 0, 1, 1, 1]

private def a8GenPerm (k : Fin 6) : Equiv.Perm (Fin 8) :=
  Equiv.swap (0 : Fin 8) ⟨k.1 + 2, by omega⟩ * Equiv.swap 0 1

private lemma a8GenMat_det (k : Fin 6) : (a8GenMat k).det = 1 := by
  fin_cases k <;> decide

private lemma a8Gen_table7 (k : Fin 6) :
    ∀ v : Fin 16, v ≠ 0 →
      vecToFin16 ((a8GenMat k).mulVec (fin16ToVec v)) ≠ 0 ∧
      ∀ n ∈ a8Table7 v, ∃ hn : n < 256,
        a8HasMask (vecToFin16 ((a8GenMat k).mulVec (fin16ToVec v)))
          (permMask (a8GenPerm k) ⟨n, hn⟩) = true := by
  fin_cases k <;> decide

private lemma a8Gen_compat (k : Fin 6) (v : Fin 16) (hv : v ≠ 0) (m : Fin 256) :
    a8HasMask v m =
      a8HasMask (vecToFin16 ((a8GenMat k).mulVec (fin16ToVec v))) (permMask (a8GenPerm k) m) := by
  set w := vecToFin16 ((a8GenMat k).mulVec (fin16ToVec v))
  have ⟨hw_ne, htab⟩ := a8Gen_table7 k v hv
  -- First: `a8HasMask v x = true → a8HasMask w (permMask g x) = true`!
  have hfwd : ∀ x : Fin 256, a8HasMask v x = true → a8HasMask w (permMask (a8GenPerm k) x) = true := by
    intro x hx
    simp only [a8HasMask, Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx1 | hx2
    · obtain ⟨_, hres⟩ := htab x.1 hx1
      exact hres
    · obtain ⟨hn, hres⟩ := htab (255 - x.1) hx2
      have hpc := permMask_comp (a8GenPerm k) x
      rw [hpc] at hres
      simp only [a8HasMask, Bool.or_eq_true, decide_eq_true_eq] at hres ⊢
      have h255 : 255 - (255 - (permMask (a8GenPerm k) x).1) = (permMask (a8GenPerm k) x).1 := by omega
      rw [h255] at hres
      exact hres.symm
  -- By cardinality 14 + injectivity of `permMask g`, the filtered sets are equal under `image`!
  set Sv := Finset.univ.filter (fun x : Fin 256 => a8HasMask v x = true)
  set Sw := Finset.univ.filter (fun x : Fin 256 => a8HasMask w x = true)
  have hinj : Function.Injective (permMask (a8GenPerm k)) := by
    intro a b hab
    have := congrArg (permMask (a8GenPerm k)⁻¹) hab
    rw [← permMask_mul, ← permMask_mul, inv_mul_cancel, permMask_one, permMask_one] at this
    exact this
  have hsub : Sv.image (permMask (a8GenPerm k)) ⊆ Sw := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwd x (Finset.mem_filter.mp hx).2⟩
  have hcard_eq : (Sv.image (permMask (a8GenPerm k))).card = Sw.card := by
    rw [Finset.card_image_of_injective _ hinj, a8HasMask_card14 v hv, a8HasMask_card14 w hw_ne]
  have himg_eq : Sv.image (permMask (a8GenPerm k)) = Sw :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact hfwd m
  · intro hm
    have hmem : permMask (a8GenPerm k) m ∈ Sw := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    rw [← himg_eq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxe⟩
    rw [← hinj hxe]
    exact (Finset.mem_filter.mp hx).2

/-- Nontrivial homomorphism `PSL_4(𝔽_2) →* S_8` via the explicit isomorphism `A_8 ≃* SL_4(𝔽_2)`. -/
private lemma exists_psl4_2_perm8 :
    ∃ φ : PSL 4 (ZMod 2) →* Equiv.Perm (Fin 8), ∃ g, φ g ≠ 1 := by
  let P (g : Equiv.Perm (Fin 8)) (M : Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)) : Prop :=
    ∀ v : Fin 16, v ≠ 0 → ∀ m : Fin 256,
      a8HasMask v m = a8HasMask (vecToFin16 (M.1.mulVec (fin16ToVec v))) (permMask g m)
  have hMv_ne0 : ∀ (M : Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)) (v : Fin 16), v ≠ 0 →
      vecToFin16 (M.1.mulVec (fin16ToVec v)) ≠ 0 := by
    intro M v hv h0
    have hv0 : M.1.mulVec (fin16ToVec v) = 0 := by
      have := congrArg fin16ToVec h0
      rw [fin16ToVec_vecToFin16] at this
      have h0' : fin16ToVec 0 = 0 := by ext i; simp [fin16ToVec]
      rwa [h0'] at this
    have hv0' : fin16ToVec v = 0 := by
      calc fin16ToVec v = (M⁻¹.1 * M.1).mulVec (fin16ToVec v) := by
            rw [sl_inv_mul_val M, Matrix.one_mulVec]
        _ = M⁻¹.1.mulVec (M.1.mulVec (fin16ToVec v)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    exact hv (by rw [← vecToFin16_fin16ToVec v, hv0']; decide)
  have hM_uniq : ∀ g M₁ M₂, P g M₁ → P g M₂ → M₁ = M₂ := by
    intro g M₁ M₂ h1 h2
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro j
    let vj : Fin 4 → ZMod 2 := Pi.single j 1
    have hvj_ne : vecToFin16 vj ≠ 0 := by fin_cases j <;> decide
    have hMv1_ne := hMv_ne0 M₁ (vecToFin16 vj) hvj_ne
    have hMv2_ne := hMv_ne0 M₂ (vecToFin16 vj) hvj_ne
    have hmask_eq : ∀ m' : Fin 256,
        a8HasMask (vecToFin16 (M₁.1.mulVec (fin16ToVec (vecToFin16 vj)))) m' =
        a8HasMask (vecToFin16 (M₂.1.mulVec (fin16ToVec (vecToFin16 vj)))) m' := by
      intro m'
      let m := permMask g⁻¹ m'
      have hm' : permMask g m = m' := by
        rw [← permMask_mul, mul_inv_cancel, permMask_one]
      have e1 := h1 (vecToFin16 vj) hvj_ne m
      have e2 := h2 (vecToFin16 vj) hvj_ne m
      rw [hm'] at e1 e2
      exact e1.symm.trans e2
    have hfin := a8HasMask_inj _ _ hMv1_ne hMv2_ne hmask_eq
    have hvec := congrArg fin16ToVec hfin
    rw [fin16ToVec_vecToFin16, fin16ToVec_vecToFin16, fin16ToVec_vecToFin16] at hvec
    simpa [vj] using hvec
  have hP_one : P 1 1 := by
    intro v _ m
    rw [permMask_one]
    simp [vecToFin16_fin16ToVec]
  have hP_mul : ∀ g₁ g₂ M₁ M₂, P g₁ M₁ → P g₂ M₂ → P (g₁ * g₂) (M₁ * M₂) := by
    intro g₁ g₂ M₁ M₂ h1 h2 v hv m
    have hMv2_ne := hMv_ne0 M₂ v hv
    rw [permMask_mul, h2 v hv m, h1 _ hMv2_ne (permMask g₂ m), fin16ToVec_vecToFin16]
    simp [Matrix.mulVec_mulVec]
  have hP_inv : ∀ g M, P g M → P g⁻¹ M⁻¹ := by
    intro g M h v hv m
    have hMv_ne := hMv_ne0 M⁻¹ v hv
    have hstep := h (vecToFin16 (M⁻¹.1.mulVec (fin16ToVec v))) hMv_ne (permMask g⁻¹ m)
    rw [fin16ToVec_vecToFin16, Matrix.mulVec_mulVec, ← permMask_mul, mul_inv_cancel,
      permMask_one, sl_mul_inv_val M, Matrix.one_mulVec, vecToFin16_fin16ToVec] at hstep
    exact hstep.symm
  let Stab15 : Subgroup (Equiv.Perm (Fin 8)) :=
    { carrier := { g | ∃ M, P g M }
      one_mem' := ⟨1, hP_one⟩
      mul_mem' := fun ⟨M₁, h1⟩ ⟨M₂, h2⟩ => ⟨M₁ * M₂, hP_mul _ _ M₁ M₂ h1 h2⟩
      inv_mem' := fun ⟨M, h⟩ => ⟨M⁻¹, hP_inv _ M h⟩ }
  have hgen_mem : ∀ k : Fin 6, a8GenPerm k ∈ Stab15 := fun k =>
    ⟨⟨a8GenMat k, a8GenMat_det k⟩, a8Gen_compat k⟩
  have hswap0_mem : ∀ a b : Fin 8, a ≠ 0 → b ≠ 0 → Equiv.swap 0 a * Equiv.swap 0 b ∈ Stab15 := by
    intro a b ha hb
    have hmem1 : ∀ x : Fin 8, x ≠ 0 → Equiv.swap 0 x * Equiv.swap 0 1 ∈ Stab15 := by
      intro x hx0
      by_cases hx1 : x = 1
      · subst hx1; rw [Equiv.swap_mul_self]; exact Stab15.one_mem
      · have hx2 : 2 ≤ x.1 := by omega
        have hxeq : x = ⟨(x.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hxeq]
        exact hgen_mem ⟨x.1 - 2, by omega⟩
    have h1 : Equiv.swap 0 a * Equiv.swap 0 1 ∈ Stab15 := hmem1 a ha
    have h2 : (Equiv.swap 0 b * Equiv.swap 0 1)⁻¹ ∈ Stab15 := Stab15.inv_mem (hmem1 b hb)
    have hprod : (Equiv.swap 0 a * Equiv.swap 0 1) * (Equiv.swap 0 b * Equiv.swap 0 1)⁻¹ =
        Equiv.swap 0 a * Equiv.swap 0 b := by
      have hsinv : ∀ u v : Fin 8, (Equiv.swap u v)⁻¹ = Equiv.swap u v := fun u v => rfl
      rw [mul_inv_rev, hsinv, hsinv, ← mul_assoc, mul_assoc (Equiv.swap 0 a),
        Equiv.swap_mul_self, mul_one]
    rw [← hprod]
    exact Stab15.mul_mem h1 h2
  have hA8_le : alternatingGroup (Fin 8) ≤ Stab15 := by
    rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    rintro σ hσ
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :
        ∃ a b c : Fin 8, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ σ = Equiv.swap a b * Equiv.swap a c := by
      have hcard3 : σ.support.card = 3 := hσ.card_support
      obtain ⟨a, b, c, hab, hac, hbc, hsupp⟩ := Finset.card_eq_three.mp hcard3
      have ha : a ∈ σ.support := hsupp ▸ by simp
      have hσa : σ a ≠ a := Equiv.Perm.mem_support.mp ha
      have hσa_mem : σ a ∈ σ.support := Equiv.Perm.apply_mem_support.mpr ha
      rw [hsupp] at hσa_mem
      have hcases : σ a = b ∨ σ a = c := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσa_mem
        rcases hσa_mem with h | h | h
        · exact (hσa h).elim
        · exact Or.inl h
        · exact Or.inr h
      have hfix : ∀ x : Fin 8, x ≠ a → x ≠ b → x ≠ c → σ x = x := by
        intro x hxa hxb hxc
        by_contra hne
        have hx : x ∈ σ.support := Equiv.Perm.mem_support.mpr hne
        rw [hsupp] at hx; simp [hxa, hxb, hxc] at hx
      rcases hcases with hσab | hσac
      · have hσb : σ b = c := by
          have hb : b ∈ σ.support := hsupp ▸ by simp
          have hσb_ne : σ b ≠ b := Equiv.Perm.mem_support.mp hb
          have hσb_mem : σ b ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hb
          rw [hsupp] at hσb_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hσb_mem
          rcases hσb_mem with hba | hbb | hbc'
          · exfalso
            have hc : c ∈ σ.support := hsupp ▸ by simp
            have hσc_ne : σ c ≠ c := Equiv.Perm.mem_support.mp hc
            have hσc_mem : σ c ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hc
            rw [hsupp] at hσc_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσc_mem
            rcases hσc_mem with hca | hcb | hcc
            · exact hbc (σ.injective (hba.trans hca.symm))
            · exact hac (σ.injective (hσab.trans hcb.symm))
            · exact hσc_ne hcc
          · exact (hσb_ne hbb).elim
          · exact hbc'
        have hσc : σ c = a := by
          have hc : c ∈ σ.support := hsupp ▸ by simp
          have hσc_ne : σ c ≠ c := Equiv.Perm.mem_support.mp hc
          have hσc_mem : σ c ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hc
          rw [hsupp] at hσc_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hσc_mem
          rcases hσc_mem with hca | hcb | hcc
          · exact hca
          · exact (hac (σ.injective (hσab.trans hcb.symm))).elim
          · exact (hσc_ne hcc).elim
        refine ⟨a, c, b, hac, hab, hbc.symm, ?_⟩
        refine Equiv.Perm.ext fun x => ?_
        by_cases hxa : x = a
        · subst hxa
          rw [hσab, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
        · by_cases hxb : x = b
          · subst hxb
            rw [hσb, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
          · by_cases hxc : x = c
            · subst hxc
              rw [hσc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right]
            · rw [hfix x hxa hxb hxc, Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc]
      · have hσc : σ c = b := by
          have hc : c ∈ σ.support := hsupp ▸ by simp
          have hσc_ne : σ c ≠ c := Equiv.Perm.mem_support.mp hc
          have hσc_mem : σ c ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hc
          rw [hsupp] at hσc_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hσc_mem
          rcases hσc_mem with hca | hcb | hcc
          · exfalso
            have hb : b ∈ σ.support := hsupp ▸ by simp
            have hσb_ne : σ b ≠ b := Equiv.Perm.mem_support.mp hb
            have hσb_mem : σ b ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hb
            rw [hsupp] at hσb_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσb_mem
            rcases hσb_mem with hba | hbb | hbc'
            · exact hbc.symm (σ.injective (hca.trans hba.symm))
            · exact hσb_ne hbb
            · exact hab (σ.injective (hσac.trans hbc'.symm))
          · exact hcb
          · exact (hσc_ne hcc).elim
        have hσb : σ b = a := by
          have hb : b ∈ σ.support := hsupp ▸ by simp
          have hσb_ne : σ b ≠ b := Equiv.Perm.mem_support.mp hb
          have hσb_mem : σ b ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hb
          rw [hsupp] at hσb_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hσb_mem
          rcases hσb_mem with hba | hbb | hbc'
          · exact hba
          · exact (hσb_ne hbb).elim
          · exact (hab (σ.injective (hσac.trans hbc'.symm))).elim
        refine ⟨a, b, c, hab, hac, hbc, ?_⟩
        refine Equiv.Perm.ext fun x => ?_
        by_cases hxa : x = a
        · subst hxa
          rw [hσac, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · by_cases hxb : x = b
          · subst hxb
            rw [hσb, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_right]
          · by_cases hxc : x = c
            · subst hxc
              rw [hσc, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
            · rw [hfix x hxa hxb hxc, Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    change Equiv.swap a b * Equiv.swap a c ∈ Stab15
    have hconj0 : ∀ u v : Fin 8, u ≠ 0 → v ≠ 0 → u ≠ v →
        Equiv.swap u v = Equiv.swap 0 u * Equiv.swap 0 v * Equiv.swap 0 u := by
      intro u v hu hv huv
      refine Equiv.Perm.ext fun x => ?_
      by_cases hx0 : x = 0
      · subst hx0
        rw [Equiv.swap_apply_of_ne_of_ne hu.symm hv.symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu huv, Equiv.swap_apply_right]
      · by_cases hxu : x = u
        · subst hxu
          rw [Equiv.swap_apply_left, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv huv.symm]
        · by_cases hxv : x = v
          · subst hxv
            rw [Equiv.swap_apply_right, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hv huv.symm, Equiv.swap_apply_right, Equiv.swap_apply_left]
          · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hx0 hxu, Equiv.swap_apply_of_ne_of_ne hx0 hxv,
              Equiv.swap_apply_of_ne_of_ne hx0 hxu]
    by_cases ha0 : a = 0
    · subst ha0; exact hswap0_mem b c hab.symm hac.symm
    · by_cases hb0 : b = 0
      · subst hb0
        have heq : Equiv.swap a 0 * Equiv.swap a c = Equiv.swap 0 c * Equiv.swap 0 a := by
          rw [Equiv.swap_comm a 0, hconj0 a c ha0 hbc.symm hac,
            ← mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [heq]; exact hswap0_mem c a hbc.symm ha0
      · by_cases hc0 : c = 0
        · subst hc0
          have heq : Equiv.swap a b * Equiv.swap a 0 = Equiv.swap 0 a * Equiv.swap 0 b := by
            rw [Equiv.swap_comm a 0, hconj0 a b ha0 hb0 hab, mul_assoc, Equiv.swap_mul_self, mul_one]
          rw [heq]; exact hswap0_mem a b ha0 hb0
        · have heq : Equiv.swap a b * Equiv.swap a c =
              (Equiv.swap 0 a * Equiv.swap 0 b) * (Equiv.swap 0 c * Equiv.swap 0 a) := by
            rw [hconj0 a b ha0 hb0 hab, hconj0 a c ha0 hc0 hac]
            simp only [mul_assoc]
            rw [← mul_assoc (Equiv.swap 0 a) (Equiv.swap 0 a), Equiv.swap_mul_self, one_mul]
          rw [heq]
          exact Stab15.mul_mem (hswap0_mem a b ha0 hb0) (hswap0_mem c a hc0 ha0)
  let Φ : alternatingGroup (Fin 8) →* Matrix.SpecialLinearGroup (Fin 4) (ZMod 2) :=
    { toFun := fun g => Classical.choose (hA8_le g.2)
      map_one' := hM_uniq 1 _ 1 (Classical.choose_spec (hA8_le (1 : alternatingGroup (Fin 8)).2)) hP_one
      map_mul' := fun g₁ g₂ =>
        hM_uniq (g₁.1 * g₂.1) _ _
          (Classical.choose_spec (hA8_le (g₁ * g₂).2))
          (hP_mul g₁.1 g₂.1 _ _
            (Classical.choose_spec (hA8_le g₁.2))
            (Classical.choose_spec (hA8_le g₂.2))) }
  have hΦ_nontriv : ∃ g : alternatingGroup (Fin 8), Φ g ≠ 1 := by
    let g0 : alternatingGroup (Fin 8) := ⟨a8GenPerm 0,
      mem_alternating_of_swap_mul_swap 0 2 0 1 (by decide) (by decide)⟩
    refine ⟨g0, ?_⟩
    have hspec := Classical.choose_spec (hA8_le g0.2)
    have hval : Φ g0 = ⟨a8GenMat 0, a8GenMat_det 0⟩ :=
      hM_uniq (a8GenPerm 0) (Φ g0) ⟨a8GenMat 0, a8GenMat_det 0⟩ hspec (a8Gen_compat 0)
    rw [hval]
    intro h1
    have h00 := congrFun (congrFun (congrArg Subtype.val h1) 0) 0
    revert h00; decide
  have : IsSimpleGroup (alternatingGroup (Fin 8)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hΦ_inj : Function.Injective Φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Φ.ker with hbot | htop
    · exact hbot
    · exfalso
      obtain ⟨g, hg⟩ := hΦ_nontriv
      exact hg (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g))
  have hcard_A8 : Fintype.card (alternatingGroup (Fin 8)) = 20160 := by
    have h2 := two_mul_card_alternatingGroup_fin 8 (by decide)
    have h8 : (8 : ℕ).factorial = 40320 := by decide
    omega
  have hcard_SL4 : Fintype.card (Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)) = 20160 := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_SL_field]
    simp [ZMod.card, Fin.prod_univ_four]
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨hΦ_inj, ?_⟩
    exact (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (hcard_A8.trans hcard_SL4.symm))).mp hΦ_inj
  let isoSL : Matrix.SpecialLinearGroup (Fin 4) (ZMod 2) ≃* alternatingGroup (Fin 8) :=
    (MulEquiv.ofBijective Φ hΦ_bij).symm
  let actSL : Matrix.SpecialLinearGroup (Fin 4) (ZMod 2) →* Equiv.Perm (Fin 8) :=
    (alternatingGroup (Fin 8)).subtype.comp isoSL.toMonoidHom
  let φ : PSL 4 (ZMod 2) →* Equiv.Perm (Fin 8) :=
    QuotientGroup.lift _ actSL (by
      intro M hM
      rw [center_sl_zmod2_bot] at hM
      rw [Subgroup.mem_bot.mp hM]; exact actSL.ker.one_mem)
  let M0 : Matrix.SpecialLinearGroup (Fin 4) (ZMod 2) := ⟨a8GenMat 0, a8GenMat_det 0⟩
  refine ⟨φ, toPSL 4 (ZMod 2) M0, ?_⟩
  intro h1
  have hact1 : actSL M0 = 1 := h1
  have hiso1 : isoSL M0 = 1 := Subtype.ext hact1
  have hM1 : M0 = 1 := isoSL.injective (by rw [hiso1, map_one])
  have h00 : (a8GenMat 0) 0 0 = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 0 0 :=
    congrFun (congrFun (congrArg Subtype.val hM1) 0) 0
  revert h00; decide

end ConcretePermActions

/-! ## Section 5: Theorem 1.3 — Minimal Permutation Degree `M_b(g)` -/

section MinPermDeg

private lemma minPermDeg_le {G : Type*} [Group G] {n : ℕ}
    (φ : G →* Equiv.Perm (Fin n)) (hnt : ∃ g, φ g ≠ 1) :
    minPermDeg G ≤ n :=
  Nat.sInf_le ⟨φ, hnt⟩

private lemma exists_nontriv_perm_of_surj_finite {G Q : Type*} [Group G] [Group Q] [Fintype Q]
    (hQ : 1 < Fintype.card Q) (φ : G →* Q) (hsurj : Function.Surjective φ) :
    ∃ n : ℕ, ∃ ψ : G →* Equiv.Perm (Fin n), ∃ g : G, ψ g ≠ 1 := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let leftAct : Q →* Equiv.Perm Q :=
    { toFun := fun q => Equiv.mulLeft q
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp }
  let ψ : G →* Equiv.Perm (Fin (Fintype.card Q)) :=
    ((permCongrMulEquiv e).toMonoidHom.comp leftAct).comp φ
  have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hQ
  obtain ⟨q, hq⟩ := exists_ne (1 : Q)
  obtain ⟨g, rfl⟩ := hsurj q
  refine ⟨Fintype.card Q, ψ, g, ?_⟩
  intro h1
  have hL : leftAct (φ g) = 1 :=
    (permCongrMulEquiv e).injective (by simpa [ψ] using h1)
  have : φ g * 1 = 1 := congrArg (fun p : Equiv.Perm Q => p 1) hL
  exact hq (by simpa using this)

private lemma le_minPermDeg {G : Type*} [Group G] {m : ℕ}
    (hne : ∃ n : ℕ, ∃ ψ : G →* Equiv.Perm (Fin n), ∃ g : G, ψ g ≠ 1)
    (hle : ∀ n : ℕ, ∀ φ : G →* Equiv.Perm (Fin n), (∃ g, φ g ≠ 1) → m ≤ n) :
    m ≤ minPermDeg G := by
  refine le_csInf hne ?_
  rintro n ⟨φ, hnt⟩
  exact hle n φ hnt

private lemma card_psl_gt_one_zmod2 (g : ℕ) (hg : 3 ≤ g) :
    1 < Fintype.card (PSL g (ZMod 2)) := by
  have : NeZero g := ⟨by omega⟩
  have h1 : Nat.card (PSL g (ZMod 2)) = Nat.card (Matrix.SpecialLinearGroup (Fin g) (ZMod 2)) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin g) (ZMod 2)))
    have hbot : Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin g) (ZMod 2))) = 1 := by
      rw [center_sl_zmod2_bot]; exact Nat.card_unique
    rw [hbot, mul_one] at hlag
    exact hlag.symm
  rw [← Nat.card_eq_fintype_card, h1, Matrix.card_SL_field]
  simp only [ZMod.card]
  have hsub : (2 : ℕ) - 1 = 1 := rfl
  rw [hsub, Nat.div_one]
  have h0 : 2 ≤ 2 ^ g - 2 ^ (0 : ℕ) := by
    have : 8 ≤ 2 ^ g := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hg)
    omega
  have hge1 : ∀ i : Fin g, 1 ≤ 2 ^ g - 2 ^ (i : ℕ) := by
    intro i
    have : 2 ^ i.1 < 2 ^ g := Nat.pow_lt_pow_right (by decide) i.2
    omega
  have hle : (2 ^ g - 2 ^ (0 : ℕ)) ≤ ∏ i : Fin g, (2 ^ g - 2 ^ (i : ℕ)) := by
    let i0 : Fin g := ⟨0, by omega⟩
    calc 2 ^ g - 2 ^ (0 : ℕ) = ∏ i ∈ ({i0} : Finset (Fin g)), (2 ^ g - 2 ^ (i : ℕ)) := by simp [i0]
      _ ≤ ∏ i ∈ (Finset.univ : Finset (Fin g)), (2 ^ g - 2 ^ (i : ℕ)) :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) (fun i _ _ => hge1 i)
  omega

private lemma minPermDeg_SQuot_le_of_twist_trivial {g : ℕ} (hg : 3 ≤ g) {b : Bool}
    (H : HandlebodyDatum g b) {n : ℕ} (φ : H.K →* Equiv.Perm (Fin n))
    (hnt : ∃ x, φ x ≠ 1)
    (htw : φ (H.twist (H.cutDisk ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩)) = 1) :
    minPermDeg H.SQuot ≤ n := by
  have hTw_le : H.Tw.subgroupOf H.detHom.ker ≤ φ.ker := by
    have hng := (lem_2_1_perfection_proved g hg b H).2.1.2.1
    rw [hng]
    exact Subgroup.normalClosure_le_normal (by rintro _ rfl; exact htw)
  have hker_le : H.psiK.ker ≤ φ.ker := by rw [H.psiK_ker]; exact hTw_le
  let eQ : (H.K ⧸ H.psiK.ker) ≃* H.SQuot :=
    QuotientGroup.quotientKerEquivOfSurjective H.psiK H.psiK_surj
  let φbar : H.SQuot →* Equiv.Perm (Fin n) :=
    (QuotientGroup.lift H.psiK.ker φ hker_le).comp eQ.symm.toMonoidHom
  have hfact : ∀ x : H.K, φbar (H.psiK x) = φ x := by
    intro x
    have h1 : eQ.symm (H.psiK x) = QuotientGroup.mk x := by
      apply eQ.injective
      rw [eQ.apply_symm_apply]
      rfl
    simp [φbar, h1]
  obtain ⟨x, hx⟩ := hnt
  exact minPermDeg_le φbar ⟨H.psiK x, by rw [hfact]; exact hx⟩

private lemma twist_nontrivial_doubling (T : HandlebodyTower) (g : ℕ) (hg : 4 ≤ g) (b : Bool)
    (n : ℕ) (φ : (T.datum g (Nat.le_of_succ_le hg) b).K →* Equiv.Perm (Fin n))
    (hx1 : φ ((T.datum g (Nat.le_of_succ_le hg) b).twist
      ((T.datum g (Nat.le_of_succ_le hg) b).cutDisk
        ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_of_succ_le hg)⟩)) ≠ 1) :
    2 * minPermDeg (T.datum (g - 1) (Nat.le_sub_one_of_lt hg) true).K ≤ n := by
  classical
  let H := T.datum g (Nat.le_of_succ_le hg) b
  let Hprev := T.datum (g - 1) (Nat.le_sub_one_of_lt hg) true
  let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_of_succ_le hg)⟩
  let i1 : Fin g := ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
    (Nat.le_of_succ_le hg)⟩
  let j0 : Fin (g - 1) := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_sub_one_of_lt hg)⟩
  let x1 : Equiv.Perm (Fin n) := φ (H.twist (H.cutDisk i0))
  let x2 : Equiv.Perm (Fin n) := φ (H.twist (H.cutDisk i1))
  have hcard_conj : ∀ D : H.Disk, (φ (H.twist D)).support.card = x1.support.card := by
    intro D
    obtain ⟨k, hk⟩ := H.trans_disk (H.cutDisk i0) D
    have hconj : φ (H.twist D) = φ k * x1 * (φ k)⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul, hk]
    rw [hconj, Equiv.Perm.support_conj, Finset.card_map]
  have hs_pos : 0 < x1.support.card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro h; exact hx1 (Equiv.Perm.support_eq_empty_iff.mp h)
  have hinter : ∃ a : Fin n, a ∈ x1.support ∧ a ∈ x2.support := by
    by_contra hdisj
    push Not at hdisj
    have hdisj12 : Disjoint x1.support x2.support := Finset.disjoint_left.mpr hdisj
    have hdisj_conn : ∀ D D' : H.Disk, H.ConnPair D D' →
        Disjoint (φ (H.twist D)).support (φ (H.twist D')).support := by
      intro D D' hDD'
      obtain ⟨k, hk1, hk2⟩ := H.trans_pair (H.cutDisk i0) (H.cutDisk i1) D D'
        (H.cutDisk_conn i0 i1 (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)) hDD'
      have h1 : φ (H.twist D) = φ k * x1 * (φ k)⁻¹ := by
        rw [← map_inv, ← map_mul, ← map_mul, hk1]
      have h2 : φ (H.twist D') = φ k * x2 * (φ k)⁻¹ := by
        rw [← map_inv, ← map_mul, ← map_mul, hk2]
      rw [h1, h2, Equiv.Perm.support_conj, Equiv.Perm.support_conj]
      refine Finset.disjoint_left.mpr (fun w hw1 hw2 => ?_)
      rcases Finset.mem_map.mp hw1 with ⟨u1, hu1, rfl⟩
      rcases Finset.mem_map.mp hw2 with ⟨u2, hu2, heq⟩
      have hu : u1 = u2 := (φ k).toEmbedding.injective heq.symm
      exact Finset.disjoint_left.mp hdisj12 hu1 (hu ▸ hu2)
    obtain ⟨a, b', c, d, x, y, z, hlan, hab, hac, had, -, -, -, hbc, hbd, hcd⟩ := H.lantern
    set xa := φ (H.twist a); set xb := φ (H.twist b')
    set xc := φ (H.twist c); set xd := φ (H.twist d)
    set xx := φ (H.twist x); set xy := φ (H.twist y); set xz := φ (H.twist z)
    have hsupp_mul_le : ∀ p q : Equiv.Perm (Fin n),
        (p * q).support ⊆ p.support ∪ q.support := by
      intro p q w hw
      rw [Equiv.Perm.mem_support] at hw
      rw [Finset.mem_union, Equiv.Perm.mem_support, Equiv.Perm.mem_support]
      by_contra h; push Not at h
      exact hw (by simp [Equiv.Perm.mul_apply, h.2, h.1])
    have hsupp_disj_eq : ∀ p q : Equiv.Perm (Fin n), Disjoint p.support q.support →
        (p * q).support = p.support ∪ q.support := by
      intro p q hpq
      apply Finset.Subset.antisymm (hsupp_mul_le p q)
      intro w hw
      rw [Equiv.Perm.mem_support]
      rcases Finset.mem_union.mp hw with hp | hq
      · have hqfix : q w = w := Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp hpq hp)
        rw [Equiv.Perm.mul_apply, hqfix]
        exact Equiv.Perm.mem_support.mp hp
      · have hqw_mem : q w ∈ q.support := Equiv.Perm.apply_mem_support.mpr hq
        have hpfix : p (q w) = q w := Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hpq hqw_mem)
        rw [Equiv.Perm.mul_apply, hpfix]
        exact Equiv.Perm.mem_support.mp hq
    have hd_ab := hdisj_conn a b' hab
    have hd_ac := hdisj_conn a c hac
    have hd_ad := hdisj_conn a d had
    have hd_bc := hdisj_conn b' c hbc
    have hd_bd := hdisj_conn b' d hbd
    have hd_cd := hdisj_conn c d hcd
    have hsupp_lhs : (xa * xb * xc * xd).support.card = 4 * x1.support.card := by
      have h1 : (xa * xb).support = xa.support ∪ xb.support := hsupp_disj_eq xa xb hd_ab
      have hd_abc : Disjoint (xa * xb).support xc.support := by
        rw [h1]; exact Finset.disjoint_union_left.mpr ⟨hd_ac, hd_bc⟩
      have h2 : (xa * xb * xc).support = xa.support ∪ xb.support ∪ xc.support := by
        rw [hsupp_disj_eq (xa * xb) xc hd_abc, h1]
      have hd_abcd : Disjoint (xa * xb * xc).support xd.support := by
        rw [h2]; exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hd_ad, hd_bd⟩, hd_cd⟩
      rw [hsupp_disj_eq (xa * xb * xc) xd hd_abcd,
        Finset.card_union_of_disjoint hd_abcd,
        hsupp_disj_eq (xa * xb) xc hd_abc,
        Finset.card_union_of_disjoint hd_abc,
        h1, Finset.card_union_of_disjoint hd_ab,
        hcard_conj a, hcard_conj b', hcard_conj c, hcard_conj d]
      ring
    have hsupp_rhs : (xx * xy * xz).support.card ≤ 3 * x1.support.card := by
      have hsub : (xx * xy * xz).support ⊆ xx.support ∪ xy.support ∪ xz.support := by
        calc (xx * xy * xz).support ⊆ (xx * xy).support ∪ xz.support := hsupp_mul_le _ _
          _ ⊆ (xx.support ∪ xy.support) ∪ xz.support :=
            Finset.union_subset_union_left (hsupp_mul_le _ _)
      calc (xx * xy * xz).support.card
          ≤ (xx.support ∪ xy.support ∪ xz.support).card := Finset.card_le_card hsub
        _ ≤ (xx.support ∪ xy.support).card + xz.support.card := Finset.card_union_le _ _
        _ ≤ xx.support.card + xy.support.card + xz.support.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = 3 * x1.support.card := by
          rw [hcard_conj x, hcard_conj y, hcard_conj z]; ring
    have heq_lan : xa * xb * xc * xd = xx * xy * xz := by
      simpa [xa, xb, xc, xd, xx, xy, xz, map_mul] using congrArg φ hlan
    rw [heq_lan] at hsupp_lhs
    omega
  obtain ⟨ι, hι_comm, hι_twist⟩ := T.embed g hg b
  let ψ : Hprev.K →* Equiv.Perm (Fin n) := φ.comp ι
  have hψ_comm : ∀ h : Hprev.K, ψ h * x1 = x1 * ψ h := by
    intro h
    change φ (ι h) * φ (H.twist (H.cutDisk i0)) = φ (H.twist (H.cutDisk i0)) * φ (ι h)
    rw [← map_mul, ← map_mul, hι_comm h]
  have hψ_pres_supp : ∀ h : Hprev.K, ∀ a : Fin n, a ∈ x1.support → ψ h a ∈ x1.support := by
    intro h a ha
    rw [Equiv.Perm.mem_support] at ha ⊢
    intro hfix
    have hcomm := congrArg (fun p : Equiv.Perm (Fin n) => p a) (hψ_comm h)
    simp only [Equiv.Perm.mul_apply] at hcomm
    rw [hfix] at hcomm
    exact ha ((ψ h).injective hcomm)
  let Supp := { a : Fin n // a ∈ x1.support }
  let scSetoid : Setoid Supp :=
    { r := fun a b => x1.SameCycle a.1 b.1
      iseqv := ⟨fun a => Equiv.Perm.SameCycle.refl x1 a.1,
        fun h => h.symm, fun h1 h2 => h1.trans h2⟩ }
  let O := Quotient scSetoid
  have hψ_sc : ∀ (h : Hprev.K) (a b : Supp),
      x1.SameCycle a.1 b.1 → x1.SameCycle (ψ h a.1) (ψ h b.1) := by
    rintro h a b ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hc : (x1 ^ k) * ψ h = ψ h * (x1 ^ k) := Commute.zpow_left (hψ_comm h).symm k
    have := congrArg (fun p : Equiv.Perm (Fin n) => p a.1) hc
    simp only [Equiv.Perm.mul_apply] at this
    rw [this, hk]
  let actO : Hprev.K →* Equiv.Perm O :=
    { toFun := fun h =>
        { toFun := Quotient.map' (fun a : Supp => ⟨ψ h a.1, hψ_pres_supp h a.1 a.2⟩)
            (fun a b hab => hψ_sc h a b hab)
          invFun := Quotient.map' (fun a : Supp => ⟨ψ h⁻¹ a.1, hψ_pres_supp h⁻¹ a.1 a.2⟩)
            (fun a b hab => hψ_sc h⁻¹ a b hab)
          left_inv := fun q => Quotient.inductionOn' q (fun a => by
            apply Quotient.sound'
            have : ψ h⁻¹ (ψ h a.1) = a.1 := by
              rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
            change x1.SameCycle (ψ h⁻¹ (ψ h a.1)) a.1
            rw [this])
          right_inv := fun q => Quotient.inductionOn' q (fun a => by
            apply Quotient.sound'
            have : ψ h (ψ h⁻¹ a.1) = a.1 := by
              rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
            change x1.SameCycle (ψ h (ψ h⁻¹ a.1)) a.1
            rw [this]) }
      map_one' := by
        ext q; refine Quotient.inductionOn' q (fun a => by
          apply Quotient.sound'
          change x1.SameCycle (ψ 1 a.1) a.1
          rw [map_one]; exact Equiv.Perm.SameCycle.refl x1 a.1)
      map_mul' := fun h₁ h₂ => by
        ext q; refine Quotient.inductionOn' q (fun a => by
          apply Quotient.sound'
          change x1.SameCycle (ψ (h₁ * h₂) a.1) (ψ h₁ (ψ h₂ a.1))
          rw [map_mul, Equiv.Perm.mul_apply]) }
  have hactO_nontriv : ∃ h : Hprev.K, actO h ≠ 1 := by
    by_contra hall
    push Not at hall
    let resSupp : Hprev.K →* Equiv.Perm Supp :=
      { toFun := fun h =>
          { toFun := fun a => ⟨ψ h a.1, hψ_pres_supp h a.1 a.2⟩
            invFun := fun a => ⟨ψ h⁻¹ a.1, hψ_pres_supp h⁻¹ a.1 a.2⟩
            left_inv := fun a => Subtype.ext (by
              dsimp only
              rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
            right_inv := fun a => Subtype.ext (by
              dsimp only
              rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl) }
        map_one' := by ext a; simp
        map_mul' := fun h₁ h₂ => by ext a; simp [map_mul, Equiv.Perm.mul_apply] }
    have hcomm_res : ∀ h₁ h₂ : Hprev.K, resSupp h₁ * resSupp h₂ = resSupp h₂ * resSupp h₁ := by
      intro h₁ h₂
      refine Equiv.Perm.ext fun a => Subtype.ext ?_
      have hsc1 : x1.SameCycle (ψ h₁ a.1) a.1 :=
        Quotient.exact' (congrArg (fun f : Equiv.Perm O => f (Quotient.mk' a)) (hall h₁))
      have hsc2 : x1.SameCycle (ψ h₂ a.1) a.1 :=
        Quotient.exact' (congrArg (fun f : Equiv.Perm O => f (Quotient.mk' a)) (hall h₂))
      obtain ⟨k₁, hk₁⟩ := hsc1.symm
      obtain ⟨k₂, hk₂⟩ := hsc2.symm
      have hc1 : ψ h₁ * (x1 ^ k₂) = (x1 ^ k₂) * ψ h₁ := Commute.zpow_right (hψ_comm h₁) k₂
      have hc2 : ψ h₂ * (x1 ^ k₁) = (x1 ^ k₁) * ψ h₂ := Commute.zpow_right (hψ_comm h₂) k₁
      change ψ h₁ (ψ h₂ a.1) = ψ h₂ (ψ h₁ a.1)
      rw [← hk₂, ← hk₁]
      have e1 : ψ h₁ ((x1 ^ k₂) a.1) = (x1 ^ k₂) (ψ h₁ a.1) :=
        congrArg (fun p : Equiv.Perm (Fin n) => p a.1) hc1
      have e2 : ψ h₂ ((x1 ^ k₁) a.1) = (x1 ^ k₁) (ψ h₂ a.1) :=
        congrArg (fun p : Equiv.Perm (Fin n) => p a.1) hc2
      rw [e1, e2, ← hk₁, ← hk₂, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← zpow_add, add_comm, zpow_add]
    have hKprev_perf : commutator Hprev.K = ⊤ :=
      (lem_2_1_perfection_proved (g - 1) (Nat.le_sub_one_of_lt hg) true Hprev).2.2.1
    have hres_triv : ∀ h : Hprev.K, resSupp h = 1 := by
      have hker : commutator Hprev.K ≤ resSupp.ker := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
          map_inv, map_inv, hcomm_res a b]; group
      intro h
      exact MonoidHom.mem_ker.mp (hker (hKprev_perf ▸ Subgroup.mem_top h))
    obtain ⟨a, ha1, ha2⟩ := hinter
    have hfix : ψ (Hprev.twist (Hprev.cutDisk j0)) a = a := by
      have := congrArg (fun p : Equiv.Perm Supp => (p ⟨a, ha1⟩).1)
        (hres_triv (Hprev.twist (Hprev.cutDisk j0)))
      simpa [resSupp] using this
    have hx2_eq : ψ (Hprev.twist (Hprev.cutDisk j0)) = x2 := by
      dsimp only [ψ, x2, j0, i1, MonoidHom.comp_apply]
      rw [hι_twist]
    rw [hx2_eq] at hfix
    exact Equiv.Perm.mem_support.mp ha2 hfix
  have h2O_le : 2 * Fintype.card O ≤ n := by
    have hfiber : ∀ q : O, 2 ≤ (Finset.univ.filter (fun a : Supp => Quotient.mk' a = q)).card := by
      intro q
      refine Quotient.inductionOn' q (fun a => ?_)
      let b : Supp := ⟨x1 a.1, Equiv.Perm.apply_mem_support.mpr a.2⟩
      have hab : a ≠ b := fun h => Equiv.Perm.mem_support.mp a.2 (congrArg Subtype.val h).symm
      have ha_mem : a ∈ Finset.univ.filter (fun u : Supp => Quotient.mk' u = Quotient.mk' a) := by simp
      have hb_mem : b ∈ Finset.univ.filter (fun u : Supp => Quotient.mk' u = Quotient.mk' a) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Quotient.sound'
        exact ⟨-1, by simp [b]⟩
      have hsub : ({a, b} : Finset Supp) ⊆
          Finset.univ.filter (fun u : Supp => Quotient.mk' u = Quotient.mk' a) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      calc 2 = ({a, b} : Finset Supp).card := (Finset.card_pair hab).symm
        _ ≤ (Finset.univ.filter (fun u : Supp => Quotient.mk' u = Quotient.mk' a)).card :=
          Finset.card_le_card hsub
    have hsum : 2 * Fintype.card O ≤ Fintype.card Supp := by
      calc 2 * Fintype.card O = ∑ _q : O, 2 := by simp [mul_comm]
        _ ≤ ∑ q : O, (Finset.univ.filter (fun a : Supp => Quotient.mk' a = q)).card :=
          Finset.sum_le_sum (fun q _ => hfiber q)
        _ = Fintype.card Supp := by
          rw [← Finset.card_biUnion]
          · congr 1; ext a; simp
          · intro q₁ _ q₂ _ hne
            exact Finset.disjoint_filter.mpr (fun a _ h1 h2 => hne (h1.symm.trans h2))
    have hSupp_le : Fintype.card Supp ≤ n := by
      simp [Supp]
    exact le_trans hsum hSupp_le
  let eO : O ≃ Fin (Fintype.card O) := Fintype.equivFin O
  let actFin : Hprev.K →* Equiv.Perm (Fin (Fintype.card O)) :=
    (permCongrMulEquiv eO).toMonoidHom.comp actO
  obtain ⟨h, hh⟩ := hactO_nontriv
  have hleO : minPermDeg Hprev.K ≤ Fintype.card O :=
    minPermDeg_le actFin ⟨h, fun h1 => hh ((permCongrMulEquiv eO).injective (by simpa [actFin] using h1))⟩
  change 2 * minPermDeg Hprev.K ≤ n
  omega

private lemma choose_two_le_pow_sub_three (g : ℕ) (hg : 10 ≤ g) :
    g.choose 2 ≤ 2 ^ (g - 3) := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hkle : k ≤ k.choose 2 := by
      rw [Nat.choose_two_right]
      have h9 : 9 ≤ k - 1 := by omega
      have : 2 * k ≤ k * (k - 1) := by nlinarith
      omega
    have hpow : 2 ^ (k + 1 - 3) = 2 * 2 ^ (k - 3) := by
      have : k + 1 - 3 = (k - 3) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    omega

private lemma bBound_le_two_mul_prev (g : ℕ) (hg : 4 ≤ g) :
    bBound g ≤ 2 * bBound (g - 1) := by
  by_cases h10 : g ≤ 10
  · interval_cases g <;> decide
  · have hg11 : 11 ≤ g := by omega
    have hb1 : bBound g = g.choose 2 := by
      match g, hg11 with | n + 10, _ => rfl
    have hb2 : bBound (g - 1) = (g - 1).choose 2 := by
      match g, hg11 with | n + 11, _ => rfl
    rw [hb1, hb2, Nat.choose_two_right, Nat.choose_two_right]
    have h1 : g - 1 - 1 = g - 2 := by omega
    rw [h1]
    have hmul : g * (g - 1) ≤ 2 * ((g - 1) * (g - 2)) := by
      have : 9 ≤ g - 2 := by omega
      have : g ≤ 2 * (g - 2) := by omega
      nlinarith
    have heven : 2 ∣ (g - 1) * (g - 2) := by
      rcases Nat.even_or_odd (g - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hgt : g - 1 = 2 * t := by omega
        exact ⟨t * (g - 2), by rw [hgt]; ring⟩
      · have : g - 2 = 2 * t := by omega
        exact ⟨(g - 1) * t, by rw [this]; ring⟩
    omega

private lemma pow_half_le_bBound_le14 (g : ℕ) (hg3 : 3 ≤ g) (hg14 : g ≤ 14) :
    2 ^ ((g - 1) / 2) ≤ bBound g := by
  interval_cases g <;> decide

private lemma pow_half_le_choose_ge15 : ∀ g : ℕ, 15 ≤ g →
    2 ^ ((g - 1) / 2) ≤ g.choose (g / 2 - 3) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro hg
    by_cases h16 : g ≤ 16
    · interval_cases g <;> decide
    · have hg17 : 17 ≤ g := by omega
      have hprev := ih (g - 2) (by omega) (by omega)
      set m := g - 2
      set r := m / 2 - 3
      have hm_eq : g = m + 2 := by omega
      have hr_eq : g / 2 - 3 = r + 1 := by omega
      have hexp : (g - 1) / 2 = (m - 1) / 2 + 1 := by omega
      have hpascal : 2 * m.choose r ≤ (m + 2).choose (r + 1) := by
        have h1 : (m + 2).choose (r + 1) = (m + 1).choose r + (m + 1).choose (r + 1) :=
          Nat.choose_succ_succ (m + 1) r
        have h2 : (m + 1).choose r = m.choose (r - 1) + m.choose r := by
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          rw [hr', Nat.choose_succ_succ]; simp
        have h3 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
          Nat.choose_succ_succ m r
        omega
      rw [hexp, pow_succ, mul_comm, hr_eq, hm_eq]
      exact le_trans (Nat.mul_le_mul_left 2 hprev) hpascal

/-- **Theorem 1.3 proved**: exact `M_b(3) = 7`, `M_b(4) = 8`, twist-nontrivial doubling,
`b(g) ≤ M_b(g)`, and `2^⌊(g - 1)/2⌋ ≤ M_b(g)`. -/
theorem thm_1_3_perm_deg_proved (T : HandlebodyTower) (hBKP : BKP2019Input T) :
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
  have hK_hne : ∀ g (hg : 3 ≤ g) (b : Bool),
      ∃ n : ℕ, ∃ ψ : (T.datum g hg b).K →* Equiv.Perm (Fin n), ∃ x, ψ x ≠ 1 := by
    intro g hg b
    set H := T.datum g hg b
    obtain ⟨π, hπ⟩ := hBKP.exists_psl2 g hg b
    exact exists_nontriv_perm_of_surj_finite (card_psl_gt_one_zmod2 g hg)
      (π.comp H.psiK) (hπ.comp H.psiK_surj)
  have hSQuot_bBound : ∀ g (hg : 3 ≤ g) (b : Bool),
      bBound g ≤ minPermDeg (T.datum g hg b).SQuot := by
    intro g hg b
    by_cases h9 : g ≤ 9
    · exact hBKP.perm_deg_small g hg h9 b
    · have hg10 : 10 ≤ g := by omega
      have hbkp := hBKP.perm_deg_bkp g hg hg10 2 (le_refl 2) (by omega) b
      have hbg : bBound g = g.choose 2 := by match g, hg10 with | n + 10, _ => rfl
      rw [hbg]
      have hpow : g.choose 2 ≤ 2 ^ (g - 2 - if Even g then 1 else 0) :=
        le_trans (choose_two_le_pow_sub_three g hg10)
          (Nat.pow_le_pow_right (by decide) (by split_ifs <;> omega))
      exact le_trans (le_min hpow (le_refl _)) hbkp
  have hM3 : ∀ b : Bool, minPermDeg (T.datum 3 (Nat.le_refl 3) b).K = 7 := by
    intro b
    set H := T.datum 3 (Nat.le_refl 3) b
    apply le_antisymm
    · obtain ⟨π, hπ⟩ := hBKP.exists_psl2 3 (Nat.le_refl 3) b
      obtain ⟨ρ, q, hq⟩ := exists_psl3_2_perm7
      obtain ⟨s, rfl⟩ := hπ q
      obtain ⟨k, rfl⟩ := H.psiK_surj s
      exact minPermDeg_le ((ρ.comp π).comp H.psiK) ⟨k, hq⟩
    · apply le_minPermDeg (hK_hne 3 (Nat.le_refl 3) b)
      intro n φ hnt
      by_contra hlt
      push Not at hlt
      have hn6 : n ≤ 6 := by omega
      let embPerm : Equiv.Perm (Fin n) →* Equiv.Perm (Fin 6) :=
        { toFun := fun p =>
            { toFun := fun i => if hi : i.1 < n then ⟨(p ⟨i.1, hi⟩).1, lt_of_lt_of_le (p ⟨i.1, hi⟩).2 hn6⟩ else i
              invFun := fun i => if hi : i.1 < n then ⟨(p⁻¹ ⟨i.1, hi⟩).1, lt_of_lt_of_le (p⁻¹ ⟨i.1, hi⟩).2 hn6⟩ else i
              left_inv := fun i => by
                by_cases hi : i.1 < n
                · simp [hi, (p ⟨i.1, hi⟩).2]
                · simp [hi]
              right_inv := fun i => by
                by_cases hi : i.1 < n
                · simp [hi]
                · simp [hi] }
          map_one' := by ext i; by_cases hi : i.1 < n <;> simp
          map_mul' := fun p q => by
            ext i; by_cases hi : i.1 < n
            · simp [hi, (q ⟨i.1, hi⟩).2, Equiv.Perm.mul_apply]
            · simp [hi] }
      have hemb_inj : Function.Injective embPerm := by
        intro p q hpq
        ext i
        have := congrArg (fun r : Equiv.Perm (Fin 6) => (r ⟨i.1, lt_of_lt_of_le i.2 hn6⟩).1) hpq
        simpa [embPerm, i.2] using this
      let φ6 : H.K →* Equiv.Perm (Fin 6) := embPerm.comp φ
      have hK_perf : commutator H.K = ⊤ := (lem_2_1_perfection_proved 3 (Nat.le_refl 3) b H).2.2.1
      have hsign1 : ∀ x : H.K, Equiv.Perm.sign (φ6 x) = 1 := by
        have hle : commutator H.K ≤ (Equiv.Perm.sign.comp φ6).ker := by
          rw [commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨a, c, rfl⟩
          rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
            map_inv, map_inv]
          rw [mul_comm ((Equiv.Perm.sign.comp φ6) a)]; group
        intro x
        exact MonoidHom.mem_ker.mp (hle (hK_perf ▸ Subgroup.mem_top x))
      let φA6 : H.K →* alternatingGroup (Fin 6) :=
        { toFun := fun x => ⟨φ6 x, Equiv.Perm.mem_alternatingGroup.mpr (hsign1 x)⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun _ _ => by apply Subtype.ext; simp }
      have hP_perf : commutator φA6.range = ⊤ :=
        perfect_of_surj φA6.rangeRestrict φA6.rangeRestrict_surjective hK_perf
      have hP_nt : Nontrivial φA6.range := by
        obtain ⟨x, hx⟩ := hnt
        refine ⟨⟨φA6 x, x, rfl⟩, 1, fun h => hx (hemb_inj ?_)⟩
        have := congrArg (fun z : φA6.range => z.1.1) h
        simpa [φA6, φ6] using this
      have hP_ns : ¬ Group.IsSolvable φA6.range := by
        intro hsol
        have := eq_one_of_perfect_solvable hP_perf hsol
        obtain ⟨a, b', hab⟩ := hP_nt
        exact hab ((this a).trans (this b').symm)
      set i0 : Fin 3 := ⟨0, by decide⟩
      have htw1 : φ (H.twist (H.cutDisk i0)) = 1 := by
        classical
        by_contra htw_ne
        have htwA6_ne : φA6 (H.twist (H.cutDisk i0)) ≠ 1 := by
          intro h1
          exact htw_ne (hemb_inj (by simpa [φA6, φ6] using congrArg Subtype.val h1))
        by_cases htop : φA6.range = ⊤
        · have hsurjA6 : Function.Surjective φA6 := MonoidHom.range_eq_top.mp htop
          have : IsSimpleGroup (alternatingGroup (Fin 6)) :=
            alternatingGroup.isSimpleGroup (by simp)
          have hA6_nab : ¬ IsAbelianGroup (alternatingGroup (Fin 6)) := by
            intro hab
            have := hab ⟨Equiv.swap 0 2 * Equiv.swap 0 1,
                mem_alternating_of_swap_mul_swap 0 2 0 1 (by decide) (by decide)⟩
              ⟨Equiv.swap 0 3 * Equiv.swap 0 1,
                mem_alternating_of_swap_mul_swap 0 3 0 1 (by decide) (by decide)⟩
            have h0 := congrArg (fun p : alternatingGroup (Fin 6) => p.1 0) this
            revert h0; decide
          have hnot := (lem_3_1_parts123 (Nat.le_refl 3) H (alternatingGroup (Fin 6))
            hA6_nab φA6 hsurjA6 htwA6_ne).2.2
          exact hnot (a6_centralizer_abelian_or_dihedral _ htwA6_ne)
        · have : IsSimpleGroup (alternatingGroup (Fin 6)) :=
            alternatingGroup.isSimpleGroup (by simp)
          have hA6_card : Fintype.card (alternatingGroup (Fin 6)) = 360 := by
            have h2 := two_mul_card_alternatingGroup_fin 6 (by decide)
            have h6 : (6 : ℕ).factorial = 720 := by decide
            omega
          have hidx_ge6 : 6 ≤ φA6.range.index := by
            let act : alternatingGroup (Fin 6) →* Equiv.Perm (alternatingGroup (Fin 6) ⧸ φA6.range) :=
              MulAction.toPermHom (alternatingGroup (Fin 6)) (alternatingGroup (Fin 6) ⧸ φA6.range)
            have hact_nt : act.ker ≠ ⊤ := by
              intro hker
              apply htop
              rw [eq_top_iff]; intro g _
              have hg : act g = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top g)
              have hq : (QuotientGroup.mk (g * 1) : alternatingGroup (Fin 6) ⧸ φA6.range) =
                  QuotientGroup.mk 1 := congrArg (fun f => f (QuotientGroup.mk 1)) hg
              rw [mul_one, QuotientGroup.eq] at hq
              simpa using φA6.range.inv_mem hq
            have hact_inj : Function.Injective act := by
              rw [← MonoidHom.ker_eq_bot_iff]
              exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal act.ker).resolve_right hact_nt
            have hcard_le : 360 ≤ (φA6.range.index).factorial := by
              have h1 := Nat.card_le_card_of_injective act hact_inj
              rw [Nat.card_eq_fintype_card, hA6_card, Nat.card_eq_fintype_card,
                Fintype.card_perm, ← Nat.card_eq_fintype_card] at h1
              simpa [Subgroup.index] using h1
            by_contra hlt6; push Not at hlt6
            have hfac : (φA6.range.index).factorial ≤ 120 :=
              le_trans (Nat.factorial_le (show φA6.range.index ≤ 5 by omega)) (by decide)
            omega
          have hP_le60 : Fintype.card φA6.range ≤ 60 := by
            have hlag := Subgroup.card_mul_index φA6.range
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hA6_card] at hlag
            nlinarith
          have h60 := min_nonsolvable_order_and_A5 φA6.range hP_ns
          have hP_eq60 : Fintype.card φA6.range = 60 := le_antisymm hP_le60 h60.1
          obtain ⟨eA5⟩ := h60.2 hP_eq60
          let ψA5 : H.K →* alternatingGroup (Fin 5) := eA5.toMonoidHom.comp φA6.rangeRestrict
          have hsurjA5 : Function.Surjective ψA5 :=
            eA5.surjective.comp φA6.rangeRestrict_surjective
          have htwA5_ne : ψA5 (H.twist (H.cutDisk i0)) ≠ 1 := by
            intro h1
            have : φA6.rangeRestrict (H.twist (H.cutDisk i0)) = 1 :=
              eA5.injective (by simpa [ψA5] using h1)
            exact htwA6_ne (congrArg Subtype.val this)
          have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
            alternatingGroup.isSimpleGroup (by simp)
          have hA5_nab : ¬ IsAbelianGroup (alternatingGroup (Fin 5)) := by
            intro hab
            have := hab ⟨Equiv.swap 0 2 * Equiv.swap 0 1,
                mem_alternating_of_swap_mul_swap 0 2 0 1 (by decide) (by decide)⟩
              ⟨Equiv.swap 0 3 * Equiv.swap 0 1,
                mem_alternating_of_swap_mul_swap 0 3 0 1 (by decide) (by decide)⟩
            have h0 := congrArg (fun p : alternatingGroup (Fin 5) => p.1 0) this
            revert h0; decide
          have hnot := (lem_3_1_parts123 (Nat.le_refl 3) H (alternatingGroup (Fin 5))
            hA5_nab ψA5 hsurjA5 htwA5_ne).2.2
          exact hnot (Or.inl (a5_centralizer_abelian _ htwA5_ne))
      have h7 : 7 ≤ n := le_trans (hSQuot_bBound 3 (Nat.le_refl 3) b)
        (minPermDeg_SQuot_le_of_twist_trivial (Nat.le_refl 3) H φ hnt htw1)
      omega
  have hM_bBound : ∀ g (hg : 3 ≤ g) (b : Bool),
      bBound g ≤ minPermDeg (T.datum g hg b).K := by
    intro g hg
    induction g, hg using Nat.le_induction with
    | base => intro b; rw [hM3 b]; rfl
    | succ k hk ih =>
      intro b
      set H := T.datum (k + 1) (Nat.le_succ_of_le hk) b
      apply le_minPermDeg (hK_hne (k + 1) (Nat.le_succ_of_le hk) b)
      intro n φ hnt
      set i0 : Fin (k + 1) := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_succ_of_le hk)⟩
      by_cases htw : φ (H.twist (H.cutDisk i0)) = 1
      · exact le_trans (hSQuot_bBound (k + 1) (Nat.le_succ_of_le hk) b)
          (minPermDeg_SQuot_le_of_twist_trivial (Nat.le_succ_of_le hk) H φ hnt htw)
      · have hdbl := twist_nontrivial_doubling T (k + 1) (Nat.succ_le_succ hk) b n φ htw
        change 2 * minPermDeg (T.datum k hk true).K ≤ n at hdbl
        have hprev : bBound k ≤ minPermDeg (T.datum k hk true).K := ih true
        have harith := bBound_le_two_mul_prev (k + 1) (Nat.succ_le_succ hk)
        simp only [Nat.add_sub_cancel] at harith
        omega
  have hM4 : ∀ b : Bool, minPermDeg (T.datum 4 (Nat.le_succ 3) b).K = 8 := by
    intro b
    set H := T.datum 4 (Nat.le_succ 3) b
    apply le_antisymm
    · obtain ⟨π, hπ⟩ := hBKP.exists_psl2 4 (Nat.le_succ 3) b
      obtain ⟨ρ, q, hq⟩ := exists_psl4_2_perm8
      obtain ⟨s, rfl⟩ := hπ q
      obtain ⟨k, rfl⟩ := H.psiK_surj s
      exact minPermDeg_le ((ρ.comp π).comp H.psiK) ⟨k, hq⟩
    · exact hM_bBound 4 (Nat.le_succ 3) b
  have hM_exp : ∀ g (hg : 3 ≤ g) (b : Bool),
      2 ^ ((g - 1) / 2) ≤ minPermDeg (T.datum g hg b).K := by
    intro g hg
    induction g, hg using Nat.le_induction with
    | base =>
      intro b
      exact le_trans (pow_half_le_bBound_le14 3 (le_refl 3) (by decide))
        (hM_bBound 3 (le_refl 3) b)
    | succ k hk ih =>
      intro b
      by_cases h14 : k + 1 ≤ 14
      · exact le_trans (pow_half_le_bBound_le14 (k + 1) (Nat.le_succ_of_le hk) h14)
          (hM_bBound (k + 1) (Nat.le_succ_of_le hk) b)
      · have hg15 : 15 ≤ k + 1 := by omega
        set H := T.datum (k + 1) (Nat.le_succ_of_le hk) b
        apply le_minPermDeg (hK_hne (k + 1) (Nat.le_succ_of_le hk) b)
        intro n φ hnt
        set i0 : Fin (k + 1) := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_succ_of_le hk)⟩
        by_cases htw : φ (H.twist (H.cutDisk i0)) = 1
        · have hbkp := hBKP.perm_deg_bkp (k + 1) (Nat.le_succ_of_le hk) (by omega)
            ((k + 1) / 2 - 3) (by omega) (by omega) b
          have hpow1 : 2 ^ ((k + 1 - 1) / 2) ≤
              2 ^ (k + 1 - ((k + 1) / 2 - 3) - if Even (k + 1) then 1 else 0) :=
            Nat.pow_le_pow_right (by decide) (by split_ifs <;> omega)
          have hpow2 : 2 ^ ((k + 1 - 1) / 2) ≤ (k + 1).choose ((k + 1) / 2 - 3) :=
            pow_half_le_choose_ge15 (k + 1) hg15
          exact le_trans (le_trans (le_min hpow1 hpow2) hbkp)
            (minPermDeg_SQuot_le_of_twist_trivial (Nat.le_succ_of_le hk) H φ hnt htw)
        · have hdbl := twist_nontrivial_doubling T (k + 1) (Nat.succ_le_succ hk) b n φ htw
          change 2 * minPermDeg (T.datum k hk true).K ≤ n at hdbl
          have hprev := ih true
          have hexp_le : 2 ^ (k / 2) ≤ 2 * 2 ^ ((k - 1) / 2) := by
            have h1 : k / 2 ≤ (k - 1) / 2 + 1 := by omega
            calc 2 ^ (k / 2) ≤ 2 ^ ((k - 1) / 2 + 1) := Nat.pow_le_pow_right (by decide) h1
              _ = 2 * 2 ^ ((k - 1) / 2) := by rw [pow_succ, mul_comm]
          have : k + 1 - 1 = k := by omega
          rw [this]
          exact le_trans hexp_le (le_trans (Nat.mul_le_mul_left 2 hprev) hdbl)
  exact ⟨fun b => ⟨hM3 b, hM4 b⟩, twist_nontrivial_doubling T,
    fun g hg b => ⟨hM_bBound g hg b, hM_exp g hg b⟩⟩

end MinPermDeg

end Handlebody081.Algebra

end
