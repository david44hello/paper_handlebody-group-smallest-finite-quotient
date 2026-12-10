/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases

/-!
# Unconditional Proof of Dickson's `PSL_2(𝔽_p)` Generation Criterion for `p ≡ 1 (mod 5)`

Proves from scratch (using only Lean's three standard foundations) that for any prime `p ≡ 1 (mod 5)`,
two non-commuting order-5 elements `A, B ∈ SL_2(𝔽_p)` acting irreducibly on `𝔽_p^2` whose quotient
`A B⁻¹` avoids the `A_5`-trace locus `{0, ±1, ±φ, ±φ⁻¹}` generate a subgroup whose commutator
subgroup is all of `SL_2(𝔽_p)`:
- When `p ∣ |H|`, Cauchy's theorem produces a unipotent element of order `p` and irreducibility
  produces a second with a distinct fixed line; their powers generate all elementary transvections
  in that basis and hence all of `SL_2(𝔽_p)`.
- When `p ∤ |H|`, every nontrivial element of `G = H / (H ∩ {±I}) ≤ PSL_2(𝔽_p)` fixes exactly two
  points of `ℙ^1(𝔽_{p^2})`. Felix Klein's orbit-counting equation `(r - 2) |G| + 2 = ∑ |O_i|`
  forces `|G| = 60` with all point stabilizers of order `∈ {2, 3, 5}`, contradicting the trace
  assumption on `A B⁻¹`.
-/

public section

namespace Handlebody081.TQFT

open Handlebody081
open scoped commutatorElement

section SL2Helpers

variable {F : Type*} [Field F]

private lemma sl2_det_eq (M : Matrix.SpecialLinearGroup (Fin 2) F) :
    M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact M.2

/-- Explicit negation `-M` in `SL_2(F)` (`det(-M) = (-1)^2 det(M) = 1`). -/
private def negSL2 (M : Matrix.SpecialLinearGroup (Fin 2) F) :
    Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨-M.1, by simp [Matrix.det_neg, M.2]⟩

private lemma negSL2_val (M : Matrix.SpecialLinearGroup (Fin 2) F) :
    (negSL2 M).1 = -M.1 := rfl

private lemma negSL2_one_mul (M : Matrix.SpecialLinearGroup (Fin 2) F) :
    negSL2 (1 : Matrix.SpecialLinearGroup (Fin 2) F) * M = negSL2 M := by
  apply Subtype.ext; apply Matrix.ext; intro i j
  change ((-1 : Matrix (Fin 2) (Fin 2) F) * M.1) i j = (-M.1) i j
  simp

/-- Upper elementary transvection `E_{01}(t) ∈ SL_2(F)`. -/
private def transU (t : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Lower elementary transvection `E_{10}(t) ∈ SL_2(F)`. -/
private def transL (t : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

/-- Diagonal element `diag(a, a⁻¹) ∈ SL_2(F)` for `a ≠ 0`. -/
private def diagSL2 (a : F) (ha : a ≠ 0) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩

/-- Weyl element `W = !![0, 1; -1, 0] ∈ SL_2(F)`. -/
private def weylSL2 : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

private lemma transU_mul (s t : F) : transU s * transU t = transU (s + t) := by
  apply Subtype.ext; apply Matrix.ext; intro i j
  change ((transU s).1 * (transU t).1) i j = (transU (s + t)).1 i j
  fin_cases i <;> fin_cases j <;>
    simp [transU, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma transL_mul (s t : F) : transL s * transL t = transL (s + t) := by
  apply Subtype.ext; apply Matrix.ext; intro i j
  change ((transL s).1 * (transL t).1) i j = (transL (s + t)).1 i j
  fin_cases i <;> fin_cases j <;>
    simp [transL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma transU_inv (t : F) : (transU t)⁻¹ = transU (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [transU_mul, add_neg_cancel]
  apply Subtype.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [transU]

private lemma transL_inv (t : F) : (transL t)⁻¹ = transL (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [transL_mul, add_neg_cancel]
  apply Subtype.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [transL]

private lemma diagSL2_inv (a : F) (ha : a ≠ 0) :
    (diagSL2 a ha)⁻¹ = diagSL2 a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext; apply Matrix.ext; intro i j
  change ((diagSL2 a ha).1 * (diagSL2 a⁻¹ (inv_ne_zero ha)).1) i j = (1 : Matrix (Fin 2) (Fin 2) F) i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSL2, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]

private lemma transU_pow (t : F) (n : ℕ) : (transU t) ^ n = transU ((n : F) * t) := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [transU]
  | succ n ih =>
    rw [pow_succ, ih, transU_mul]; congr 1; push_cast; ring

private lemma transL_pow (t : F) (n : ℕ) : (transL t) ^ n = transL ((n : F) * t) := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [transL]
  | succ n ih =>
    rw [pow_succ, ih, transL_mul]; congr 1; push_cast; ring

private lemma weylSL2_eq : weylSL2 (F := F) = transU 1 * transL (-1) * transU 1 := by
  apply Subtype.ext; apply Matrix.ext; intro i j
  change (weylSL2 (F := F)).1 i j =
    ((transU (1 : F)).1 * (transL (-1 : F)).1 * (transU (1 : F)).1) i j
  fin_cases i <;> fin_cases j <;>
    simp [weylSL2, transU, transL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagSL2_eq (a : F) (ha : a ≠ 0) :
    diagSL2 a ha = transU a * transL (-a⁻¹) * transU a * (weylSL2 (F := F))⁻¹ := by
  have h1 : diagSL2 a ha * weylSL2 = transU a * transL (-a⁻¹) * transU a := by
    apply Subtype.ext; apply Matrix.ext; intro i j
    change ((diagSL2 a ha).1 * (weylSL2 (F := F)).1) i j =
      ((transU a).1 * (transL (-a⁻¹)).1 * (transU a).1) i j
    fin_cases i <;> fin_cases j <;>
      simp [diagSL2, weylSL2, transU, transL, Matrix.mul_apply, Fin.sum_univ_two,
        mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]
  rw [← h1, mul_inv_cancel_right]

/-- Any subgroup of `SL_2(F)` containing all upper and lower transvections is all of `SL_2(F)`. -/
private lemma sl2_eq_top_of_transvections (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    (hU : ∀ t : F, transU t ∈ H) (hL : ∀ t : F, transL t ∈ H) : H = ⊤ := by
  have hW : weylSL2 (F := F) ∈ H := by
    rw [weylSL2_eq]; exact H.mul_mem (H.mul_mem (hU 1) (hL (-1))) (hU 1)
  have hD : ∀ (a : F) (ha : a ≠ 0), diagSL2 a ha ∈ H := fun a ha => by
    rw [diagSL2_eq a ha]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hU a) (hL (-a⁻¹))) (hU a)) (H.inv_mem hW)
  have hmem_a_ne : ∀ M : Matrix.SpecialLinearGroup (Fin 2) F, M.1 0 0 ≠ 0 → M ∈ H := by
    intro M ha
    have hdet := sl2_det_eq M
    have hfac : M = transL (M.1 1 0 / M.1 0 0) * diagSL2 (M.1 0 0) ha *
        transU (M.1 0 1 / M.1 0 0) := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      change M.1 i j =
        ((transL (M.1 1 0 / M.1 0 0)).1 * (diagSL2 (M.1 0 0) ha).1 *
          (transU (M.1 0 1 / M.1 0 0)).1) i j
      fin_cases i <;> fin_cases j <;>
        simp [transL, transU, diagSL2, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [ha]
      · field_simp [ha]
      · field_simp [ha]; linear_combination hdet
    rw [hfac]
    exact H.mul_mem (H.mul_mem (hL _) (hD _ ha)) (hU _)
  rw [eq_top_iff]
  intro M _
  by_cases ha : M.1 0 0 = 0
  · have hc : M.1 1 0 ≠ 0 := by
      have hdet := sl2_det_eq M
      rw [ha, zero_mul, zero_sub] at hdet
      intro hc0; rw [hc0, mul_zero, neg_zero] at hdet; exact zero_ne_one hdet
    have hWM : (weylSL2 * M).1 0 0 ≠ 0 := by
      change ((weylSL2 (F := F)).1 * M.1) 0 0 ≠ 0
      simpa [weylSL2, Matrix.mul_apply, Fin.sum_univ_two] using hc
    have h1 : weylSL2 * M ∈ H := hmem_a_ne (weylSL2 * M) hWM
    have h2 : weylSL2⁻¹ * (weylSL2 * M) ∈ H := H.mul_mem (H.inv_mem hW) h1
    simpa [inv_mul_cancel_left] using h2
  · exact hmem_a_ne M ha

/-- 2×2 Cayley–Hamilton identity in `SL_2(F)`: `M^2 = tr(M) • M - 1`. -/
private lemma sl2_cayley_hamilton (M : Matrix.SpecialLinearGroup (Fin 2) F) :
    M.1 * M.1 = (M.1 0 0 + M.1 1 1) • M.1 - 1 := by
  have hdet := sl2_det_eq M
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

/-- Every central element of `SL_2(F)` is `±1`. -/
private lemma sl2_mem_center_iff (M : Matrix.SpecialLinearGroup (Fin 2) F) :
    M ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ↔
    M = 1 ∨ M = negSL2 1 := by
  constructor
  · intro hM
    rw [Subgroup.mem_center_iff] at hM
    have hU : (transU (1 : F)).1 * M.1 = M.1 * (transU (1 : F)).1 :=
      congrArg Subtype.val (hM (transU 1))
    have hL : (transL (1 : F)).1 * M.1 = M.1 * (transL (1 : F)).1 :=
      congrArg Subtype.val (hM (transL 1))
    have hc : M.1 1 0 = 0 := by
      have e := congrFun (congrFun hU 0) 0
      simp [transU, Matrix.mul_apply, Fin.sum_univ_two] at e
      exact e
    have hb : M.1 0 1 = 0 := by
      have e := congrFun (congrFun hL 0) 0
      simp [transL, Matrix.mul_apply, Fin.sum_univ_two] at e
      exact e
    have had : M.1 0 0 = M.1 1 1 := by
      have e := congrFun (congrFun hU 0) 1
      simp [transU, Matrix.mul_apply, Fin.sum_univ_two] at e
      linear_combination e.symm
    have hdet := sl2_det_eq M
    rw [hb, hc, had, mul_zero, sub_zero] at hdet
    have hsq : (M.1 1 1 - 1) * (M.1 1 1 + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp hsq with h1 | hm1
    · left
      have hval : M.1 1 1 = 1 := sub_eq_zero.mp h1
      apply Subtype.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [had, hb, hc, hval]
    · right
      have hval : M.1 1 1 = -1 := eq_neg_of_add_eq_zero_left hm1
      apply Subtype.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [negSL2, had, hb, hc, hval]
  · intro h
    rcases h with rfl | rfl
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro g
      apply Subtype.ext; apply Matrix.ext; intro i j
      change (g.1 * (-1 : Matrix (Fin 2) (Fin 2) F)) i j =
        ((-1 : Matrix (Fin 2) (Fin 2) F) * g.1) i j
      simp

private lemma sl2_toPSL_eq_iff (X Y : Matrix.SpecialLinearGroup (Fin 2) F) :
    toPSL 2 F X = toPSL 2 F Y ↔ X = Y ∨ X = negSL2 Y := by
  change QuotientGroup.mk X = QuotientGroup.mk Y ↔ _
  rw [QuotientGroup.eq, sl2_mem_center_iff]
  constructor
  · rintro (h | h)
    · left; exact eq_of_inv_mul_eq_one h
    · right
      have h1 : Y = X * negSL2 1 := by rw [← h]; group
      rw [h1]
      apply Subtype.ext; apply Matrix.ext; intro i j
      change X.1 i j = -(X.1 * (-1 : Matrix (Fin 2) (Fin 2) F)) i j
      simp
  · rintro (rfl | rfl)
    · left; simp
    · right
      have hinv : (negSL2 Y)⁻¹ = negSL2 Y⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        apply Subtype.ext
        change (-Y.1) * (-Y⁻¹.1) = 1
        rw [neg_mul_neg]; exact congrArg Subtype.val (mul_inv_cancel Y)
      rw [hinv]
      apply Subtype.ext
      change (-Y⁻¹.1) * Y.1 = -1
      rw [neg_mul]; congr 1; exact congrArg Subtype.val (inv_mul_cancel Y)

/-- If `H ≤ SL_2(F)` (`2 ≠ 0, 3 ≠ 0`) surjects onto `PSL_2(F)`, then `[H, H] = SL_2(F)`. -/
private lemma sl2_commutator_eq_top_of_surj (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    (hsurj : ∀ X : Matrix.SpecialLinearGroup (Fin 2) F, ∃ h ∈ H, X = h ∨ X = negSL2 h) :
    commutator H = ⊤ := by
  have hcomm_lift : ∀ X Y : Matrix.SpecialLinearGroup (Fin 2) F,
      ∃ z ∈ commutator H, z.1 = X * Y * X⁻¹ * Y⁻¹ := by
    intro X Y
    obtain ⟨hX, hhX, hXeq⟩ := hsurj X
    obtain ⟨hY, hhY, hYeq⟩ := hsurj Y
    refine ⟨⁅(⟨hX, hhX⟩ : H), ⟨hY, hhY⟩⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_⟩
    have hneg_inv : ∀ U : Matrix.SpecialLinearGroup (Fin 2) F, (negSL2 U)⁻¹ = negSL2 U⁻¹ := by
      intro U
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      change (-U.1) * (-U⁻¹.1) = 1
      rw [neg_mul_neg]; exact congrArg Subtype.val (mul_inv_cancel U)
    have hXneg : ∀ U V : Matrix.SpecialLinearGroup (Fin 2) F,
        negSL2 U * V * (negSL2 U)⁻¹ * V⁻¹ = U * V * U⁻¹ * V⁻¹ := by
      intro U V
      rw [hneg_inv]
      apply Subtype.ext
      change (-U.1) * V.1 * (-U⁻¹.1) * V⁻¹.1 = U.1 * V.1 * U⁻¹.1 * V⁻¹.1
      simp [neg_mul, mul_neg]
    have hYneg : ∀ U V : Matrix.SpecialLinearGroup (Fin 2) F,
        U * negSL2 V * U⁻¹ * (negSL2 V)⁻¹ = U * V * U⁻¹ * V⁻¹ := by
      intro U V
      rw [hneg_inv]
      apply Subtype.ext
      change U.1 * (-V.1) * U⁻¹.1 * (-V⁻¹.1) = U.1 * V.1 * U⁻¹.1 * V⁻¹.1
      simp [neg_mul, mul_neg]
    change hX * hY * hX⁻¹ * hY⁻¹ = X * Y * X⁻¹ * Y⁻¹
    rcases hXeq with hXeq | hXeq <;> rcases hYeq with hYeq | hYeq
    · rw [hXeq, hYeq]
    · rw [hXeq, hYeq]; exact (hYneg hX hY).symm
    · rw [hXeq, hYeq]; exact (hXneg hX hY).symm
    · rw [hXeq, hYeq, hXneg, hYneg]
  have hU : ∀ t : F, transU t ∈ (commutator H).map H.subtype := by
    intro t
    have hcalc : diagSL2 (2 : F) h2 * transU (t / 3) * (diagSL2 (2 : F) h2)⁻¹ * (transU (t / 3))⁻¹ =
        transU t := by
      rw [diagSL2_inv, transU_inv]
      apply Subtype.ext; apply Matrix.ext; intro i j
      change ((diagSL2 (2 : F) h2).1 * (transU (t / 3)).1 *
        (diagSL2 (2 : F)⁻¹ (inv_ne_zero h2)).1 * (transU (-(t / 3))).1) i j = (transU t).1 i j
      fin_cases i <;> fin_cases j <;>
        simp [diagSL2, transU, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [h2, h3]
      · field_simp [h2, h3]; ring
      · field_simp [h2, h3]
    obtain ⟨z, hz, hzeq⟩ := hcomm_lift (diagSL2 2 h2) (transU (t / 3))
    rw [hcalc] at hzeq
    exact ⟨z, hz, hzeq⟩
  have hL : ∀ t : F, transL t ∈ (commutator H).map H.subtype := by
    intro t
    have h2inv : (2 : F)⁻¹ ≠ 0 := inv_ne_zero h2
    have hcalc : diagSL2 (2 : F)⁻¹ h2inv * transL (t / 3) *
        (diagSL2 (2 : F)⁻¹ h2inv)⁻¹ * (transL (t / 3))⁻¹ = transL t := by
      rw [diagSL2_inv, transL_inv]
      apply Subtype.ext; apply Matrix.ext; intro i j
      change ((diagSL2 (2 : F)⁻¹ h2inv).1 * (transL (t / 3)).1 *
        (diagSL2 (2 : F)⁻¹⁻¹ (inv_ne_zero h2inv)).1 * (transL (-(t / 3))).1) i j =
        (transL t).1 i j
      fin_cases i <;> fin_cases j <;>
        simp [diagSL2, transL, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [h2, h3]
      · field_simp [h2, h3]; ring
      · field_simp [h2, h3]
    obtain ⟨z, hz, hzeq⟩ := hcomm_lift (diagSL2 (2 : F)⁻¹ h2inv) (transL (t / 3))
    rw [hcalc] at hzeq
    exact ⟨z, hz, hzeq⟩
  have hmap : (commutator H).map H.subtype = ⊤ :=
    sl2_eq_top_of_transvections _ hU hL
  rw [eq_top_iff]
  intro x _
  have hx : x.1 ∈ (commutator H).map H.subtype := by rw [hmap]; trivial
  rcases hx with ⟨y, hy, hyx⟩
  have : y = x := Subtype.ext hyx
  rwa [← this]

/-- Trace constraints forced by projective order `2, 3,` or `5` for non-scalar `M ∈ SL_2(F)`. -/
private lemma sl2_trace_of_pow_pm_one
    (M : Matrix.SpecialLinearGroup (Fin 2) F) (hns : M.1 ≠ 1 ∧ M.1 ≠ -1)
    (hord : (M ^ 2 = 1 ∨ M ^ 2 = negSL2 1) ∨
            (M ^ 3 = 1 ∨ M ^ 3 = negSL2 1) ∨
            (M ^ 5 = 1 ∨ M ^ 5 = negSL2 1)) :
    let t := M.1 0 0 + M.1 1 1
    t = 0 ∨ t = 1 ∨ t = -1 ∨ t ^ 2 - t - 1 = 0 ∨ t ^ 2 + t - 1 = 0 := by
  set t : F := M.1 0 0 + M.1 1 1
  have hM_not_scalar : ∀ a b : F, a • M.1 = b • (1 : Matrix (Fin 2) (Fin 2) F) → a = 0 := by
    intro a b hab
    by_contra ha
    have hMsc : M.1 = (a⁻¹ * b) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      calc M.1 = a⁻¹ • (a • M.1) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = a⁻¹ • (b • 1) := by rw [hab]
        _ = (a⁻¹ * b) • 1 := by rw [smul_smul]
    have hdet : M.1.det = 1 := M.2
    rw [hMsc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
    have hsq : (a⁻¹ * b - 1) * (a⁻¹ * b + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp hsq with h1 | hm1
    · have : a⁻¹ * b = 1 := sub_eq_zero.mp h1
      rw [this, one_smul] at hMsc; exact hns.1 hMsc
    · have : a⁻¹ * b = -1 := eq_neg_of_add_eq_zero_left hm1
      rw [this, neg_one_smul] at hMsc; exact hns.2 hMsc
  have hM2 : M.1 * M.1 = t • M.1 - 1 := sl2_cayley_hamilton M
  have hM3 : M.1 * M.1 * M.1 = (t ^ 2 - 1) • M.1 - t • 1 := by
    calc M.1 * M.1 * M.1 = (t • M.1 - 1) * M.1 := by rw [hM2]
      _ = t • (M.1 * M.1) - M.1 := by rw [sub_mul, Matrix.smul_mul, one_mul]
      _ = t • (t • M.1 - 1) - M.1 := by rw [hM2]
      _ = (t ^ 2 - 1) • M.1 - t • 1 := by
          apply Matrix.ext; intro i j; simp [pow_two]; ring
  have hM4 : M.1 * M.1 * M.1 * M.1 = (t ^ 3 - 2 * t) • M.1 - (t ^ 2 - 1) • 1 := by
    calc M.1 * M.1 * M.1 * M.1 = ((t ^ 2 - 1) • M.1 - t • 1) * M.1 := by rw [hM3]
      _ = (t ^ 2 - 1) • (M.1 * M.1) - t • M.1 := by
          rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
      _ = (t ^ 2 - 1) • (t • M.1 - 1) - t • M.1 := by rw [hM2]
      _ = (t ^ 3 - 2 * t) • M.1 - (t ^ 2 - 1) • 1 := by
          apply Matrix.ext; intro i j; simp [pow_two, pow_three]; ring
  have hM5 : M.1 * M.1 * M.1 * M.1 * M.1 =
      (t ^ 4 - 3 * t ^ 2 + 1) • M.1 - (t ^ 3 - 2 * t) • 1 := by
    calc M.1 * M.1 * M.1 * M.1 * M.1 = ((t ^ 3 - 2 * t) • M.1 - (t ^ 2 - 1) • 1) * M.1 := by
          rw [hM4]
      _ = (t ^ 3 - 2 * t) • (M.1 * M.1) - (t ^ 2 - 1) • M.1 := by
          rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
      _ = (t ^ 3 - 2 * t) • (t • M.1 - 1) - (t ^ 2 - 1) • M.1 := by rw [hM2]
      _ = (t ^ 4 - 3 * t ^ 2 + 1) • M.1 - (t ^ 3 - 2 * t) • 1 := by
          apply Matrix.ext; intro i j; simp [pow_succ]; ring
  have hpow2 : (M ^ 2).1 = M.1 * M.1 := by rw [sq]; rfl
  have hpow3 : (M ^ 3).1 = M.1 * M.1 * M.1 := by
    rw [pow_succ, sq]; rfl
  have hpow5 : (M ^ 5).1 = M.1 * M.1 * M.1 * M.1 * M.1 := by
    rw [pow_succ, pow_succ, pow_succ, sq]; rfl
  rcases hord with (h | h) | (h | h) | (h | h)
  · have hv : M.1 * M.1 = 1 := by rw [← hpow2, h]; rfl
    rw [hM2] at hv
    have hsc : t • M.1 = (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      apply Matrix.ext; intro i j; have e := congrFun (congrFun hv i) j; simp at e ⊢; linear_combination e
    left; exact hM_not_scalar t 2 hsc
  · have hv : M.1 * M.1 = -1 := by rw [← hpow2, h]; rfl
    rw [hM2] at hv
    have hsc : t • M.1 = (0 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      apply Matrix.ext; intro i j
      have e := congrFun (congrFun hv i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
        Matrix.one_apply, zero_mul] at e ⊢
      linear_combination e
    left; exact hM_not_scalar t 0 hsc
  · have hv : M.1 * M.1 * M.1 = 1 := by rw [← hpow3, h]; rfl
    rw [hM3] at hv
    have hsc : (t ^ 2 - 1) • M.1 = (t + 1) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      apply Matrix.ext; intro i j; have e := congrFun (congrFun hv i) j; simp at e ⊢; linear_combination e
    have h0 := hM_not_scalar (t ^ 2 - 1) (t + 1) hsc
    have hfac : (t - 1) * (t + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with ht1 | htm1
    · right; left; exact sub_eq_zero.mp ht1
    · right; right; left; exact eq_neg_of_add_eq_zero_left htm1
  · have hv : M.1 * M.1 * M.1 = -1 := by rw [← hpow3, h]; rfl
    rw [hM3] at hv
    have hsc : (t ^ 2 - 1) • M.1 = (t - 1) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      apply Matrix.ext; intro i j; have e := congrFun (congrFun hv i) j; simp at e ⊢; linear_combination e
    have h0 := hM_not_scalar (t ^ 2 - 1) (t - 1) hsc
    have hfac : (t - 1) * (t + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with ht1 | htm1
    · right; left; exact sub_eq_zero.mp ht1
    · right; right; left; exact eq_neg_of_add_eq_zero_left htm1
  · have hv : M.1 * M.1 * M.1 * M.1 * M.1 = 1 := by rw [← hpow5, h]; rfl
    rw [hM5] at hv
    have hsc : (t ^ 4 - 3 * t ^ 2 + 1) • M.1 = (t ^ 3 - 2 * t + 1) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      apply Matrix.ext; intro i j; have e := congrFun (congrFun hv i) j; simp at e ⊢; linear_combination e
    have h0 := hM_not_scalar (t ^ 4 - 3 * t ^ 2 + 1) (t ^ 3 - 2 * t + 1) hsc
    have hfac : (t ^ 2 - t - 1) * (t ^ 2 + t - 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with h1 | h2
    · right; right; right; left; exact h1
    · right; right; right; right; exact h2
  · have hv : M.1 * M.1 * M.1 * M.1 * M.1 = -1 := by rw [← hpow5, h]; rfl
    rw [hM5] at hv
    have hsc : (t ^ 4 - 3 * t ^ 2 + 1) • M.1 = (t ^ 3 - 2 * t - 1) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      apply Matrix.ext; intro i j; have e := congrFun (congrFun hv i) j; simp at e ⊢; linear_combination e
    have h0 := hM_not_scalar (t ^ 4 - 3 * t ^ 2 + 1) (t ^ 3 - 2 * t - 1) hsc
    have hfac : (t ^ 2 - t - 1) * (t ^ 2 + t - 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with h1 | h2
    · right; right; right; left; exact h1
    · right; right; right; right; exact h2

end SL2Helpers

section CaseUnipotent

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Freshman's dream `(A + B)^p = A^p + B^p` for commuting matrices over `ZMod p`. -/
private lemma mat_add_pow_prime (A B : Matrix (Fin 2) (Fin 2) (ZMod p)) (hcomm : Commute A B) :
    (A + B) ^ p = A ^ p + B ^ p := by
  have hp : Nat.Prime p := Fact.out
  rw [hcomm.add_pow, Finset.sum_range_succ]
  have hp_pos : 0 < p := hp.pos
  have hsplit : Finset.range p = insert 0 ((Finset.range (p - 1)).image (· + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hx
      cases x with
      | zero => left; rfl
      | succ y => right; exact ⟨y, by omega, rfl⟩
    · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hmid : ∑ x ∈ (Finset.range (p - 1)).image (· + 1),
      A ^ x * B ^ (p - x) * (p.choose x : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hy_lt : y + 1 < p := by have := Finset.mem_range.mp hy; omega
    have hdvd : p ∣ p.choose (y + 1) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hy_lt)
      have hpdvd : p ∣ p.choose (y + 1) * (y + 1).factorial * (p - (y + 1)).factorial := by
        rw [hfac]; exact Nat.dvd_factorial hp.pos (le_refl p)
      have hnot1 : ¬ (p ∣ (y + 1).factorial) := fun h => by
        have := (hp.dvd_factorial.mp h); omega
      have hnot2 : ¬ (p ∣ (p - (y + 1)).factorial) := fun h => by
        have := (hp.dvd_factorial.mp h); omega
      rcases hp.dvd_mul.mp hpdvd with h1 | h2
      · exact (hp.dvd_mul.mp h1).resolve_right hnot1
      · exact absurd h2 hnot2
    have hcast : ((p.choose (y + 1) : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
      have hz : ((p.choose (y + 1) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      apply Matrix.ext; intro r c; simp [Matrix.natCast_apply, hz]
    rw [hcast, mul_zero]
  rw [hmid, add_zero]
  simp [add_comm]

/-- In `SL_2(𝔽_p)` (`p` odd), an element of order `p` has trace `2` and `(U - I)^2 = 0`. -/
private lemma sl2_unipotent_sq_zero (hp2 : p ≠ 2)
    (U : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (hUp : U ^ p = 1) :
    U.1 0 0 + U.1 1 1 = 2 ∧ (U.1 - 1) * (U.1 - 1) = 0 := by
  have hUval : U.1 ^ p = 1 := by
    have := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) => X.1) hUp
    simpa using this
  have hchar : (U.1 - 1) ^ p = 0 := by
    have hcomm : Commute U.1 (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      simp [Commute, SemiconjBy]
    have hadd := mat_add_pow_prime U.1 (-1) hcomm
    have hneg : (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ p = -1 := by
      have hodd : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
      exact hodd.neg_one_pow
    rw [sub_eq_add_neg, hadd, hUval, hneg, add_neg_cancel]
  have hdet0 : (U.1 - 1).det = 0 := by
    have hd : ((U.1 - 1) ^ p).det = 0 := by rw [hchar, Matrix.det_zero]
    rw [Matrix.det_pow] at hd
    exact eq_zero_of_pow_eq_zero hd
  have htr : U.1 0 0 + U.1 1 1 = 2 := by
    have hdetU := sl2_det_eq U
    rw [Matrix.det_fin_two] at hdet0
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hdet0
    linear_combination hdetU - hdet0
  refine ⟨htr, ?_⟩
  have hCH := sl2_cayley_hamilton U
  rw [htr] at hCH
  calc (U.1 - 1) * (U.1 - 1) = U.1 * U.1 - (2 : ZMod p) • U.1 + 1 := by
        apply Matrix.ext; intro i j; simp [sub_mul, mul_sub, two_smul]; ring
    _ = 0 := by rw [hCH]; apply Matrix.ext; intro i j; simp

/-- Every nontrivial unipotent `U ∈ SL_2(𝔽_p)` (`(U - I)^2 = 0, U ≠ 1`) has a fixed vector. -/
private lemma sl2_unipotent_eigenvec
    (U : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    (hUne : U ≠ 1) (hsq : (U.1 - 1) * (U.1 - 1) = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ U.1.mulVec v = v := by
  have hne : U.1 - 1 ≠ 0 := fun h => hUne (Subtype.ext (sub_eq_zero.mp h))
  have hex : ∃ i j : Fin 2, (U.1 - 1) i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
  rcases hex with ⟨i0, j0, hij⟩
  set v : Fin 2 → ZMod p := fun k => (U.1 - 1) k j0
  have hv0 : v ≠ 0 := fun h => hij (congrFun h i0)
  have hUv : U.1.mulVec v = v := by
    have h0 : (U.1 - 1).mulVec v = 0 := by
      ext k
      have e := congrFun (congrFun hsq k) j0
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, v] using e
    have h1 : U.1.mulVec v - v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h0
    exact sub_eq_zero.mp h1
  exact ⟨v, hv0, hUv⟩

/-- Case 1 (`p ∣ |H|`): irreducibility + a unipotent element of order `p` forces `H = SL_2(𝔽_p)`. -/
private lemma sl2_eq_top_of_p_dvd_card (hp2 : p ≠ 2)
    (A B : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    (hirr : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
      ¬ ((∃ c : ZMod p, A.1.mulVec v = c • v) ∧ (∃ c : ZMod p, B.1.mulVec v = c • v)))
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)))
    (hA : A ∈ H) (hB : B ∈ H) (hpH : p ∣ Nat.card H) :
    H = ⊤ := by
  have : Fintype H := Fintype.ofFinite H
  have hcard : p ∣ Fintype.card H := by simpa [Nat.card_eq_fintype_card] using hpH
  obtain ⟨u, huord⟩ := exists_prime_orderOf_dvd_card p hcard
  set U : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) := u.1
  have hUH : U ∈ H := u.2
  have hUp : U ^ p = 1 := by
    have h1 : u ^ orderOf u = 1 := pow_orderOf_eq_one u
    rw [huord] at h1
    exact congrArg Subtype.val h1
  have hUne : U ≠ 1 := by
    intro h1
    have hu1 : u = 1 := Subtype.ext h1
    rw [hu1, orderOf_one] at huord
    exact (Fact.out : Nat.Prime p).ne_one huord.symm
  obtain ⟨_, hUsq⟩ := sl2_unipotent_sq_zero hp2 U hUp
  obtain ⟨v0, hv0ne, hUv0⟩ := sl2_unipotent_eigenvec U hUne hUsq
  -- Irreducibility yields a conjugate U2 ∈ H with a linearly independent fixed vector v1.
  have hex_conj : ∃ (U2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (v1 : Fin 2 → ZMod p),
      U2 ∈ H ∧ U2 ≠ 1 ∧
      U2.1.mulVec v1 = v1 ∧ v0 0 * v1 1 - v0 1 * v1 0 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hfix : ∀ X ∈ H, ∃ c : ZMod p, X.1.mulVec v0 = c • v0 := by
      intro X hXH
      set U2 := X * U * X⁻¹
      have hU2H : U2 ∈ H := H.mul_mem (H.mul_mem hXH hUH) (H.inv_mem hXH)
      have hU2ne : U2 ≠ 1 := fun h => hUne (by
        have := congrArg (fun Y => X⁻¹ * Y * X) h; simpa [U2, mul_assoc] using this)
      have hU2v1 : U2.1.mulVec (X.1.mulVec v0) = X.1.mulVec v0 := by
        change (X.1 * U.1 * X⁻¹.1).mulVec (X.1.mulVec v0) = X.1.mulVec v0
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc]
        have hXinv : X⁻¹.1 * X.1 = 1 := by
          change (X⁻¹ * X).1 = 1; rw [inv_mul_cancel]; rfl
        rw [hXinv, mul_one, ← Matrix.mulVec_mulVec, hUv0]
      have hdet0 := hnone U2 (X.1.mulVec v0) hU2H hU2ne hU2v1
      by_cases hv00 : v0 0 = 0
      · have hv01 : v0 1 ≠ 0 := fun h1 => hv0ne (by ext k; fin_cases k <;> assumption)
        refine ⟨(X.1.mulVec v0) 1 / v0 1, ?_⟩
        ext k; fin_cases k
        · simp [hv00]
          rw [hv00, zero_mul, zero_sub, neg_eq_zero] at hdet0
          exact (mul_eq_zero.mp hdet0).resolve_left hv01
        · simp [div_mul_cancel₀ _ hv01]
      · refine ⟨(X.1.mulVec v0) 0 / v0 0, ?_⟩
        ext k; fin_cases k
        · simp [div_mul_cancel₀ _ hv00]
        · simp; field_simp [hv00]; linear_combination hdet0
    exact hirr v0 hv0ne ⟨hfix A hA, hfix B hB⟩
  rcases hex_conj with ⟨U2, v1, hU2H, hU2ne, hU2v1, hdetP⟩
  set Pmat : Matrix (Fin 2) (Fin 2) (ZMod p) := !![v0 0, v1 0; v0 1, v1 1]
  have hPdet : Pmat.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [Pmat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h0; exact hdetP (by linear_combination h0)
  set P : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPdet
  let conjSL : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) →*
      Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
    { toFun := fun X => ⟨P⁻¹.1 * X.1 * P.1, by
        rw [Matrix.det_mul, Matrix.det_mul, X.2, mul_one, ← Matrix.det_mul]
        change (P⁻¹ * P).1.det = 1
        rw [inv_mul_cancel]; exact Matrix.det_one⟩
      map_one' := by
        apply Subtype.ext; apply Matrix.ext; intro i j
        change (P⁻¹.1 * (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) * P.1) i j =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j
        rw [Matrix.mul_one]; change (P⁻¹ * P).1 i j = _; rw [inv_mul_cancel]; rfl
      map_mul' := fun X Y => by
        apply Subtype.ext; apply Matrix.ext; intro i j
        change (P⁻¹.1 * (X.1 * Y.1) * P.1) i j =
          ((P⁻¹.1 * X.1 * P.1) * (P⁻¹.1 * Y.1 * P.1)) i j
        have hPP : P.1 * P⁻¹.1 = 1 := by change (P * P⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
        have hcalc : (P⁻¹.1 * X.1 * P.1) * (P⁻¹.1 * Y.1 * P.1) = P⁻¹.1 * (X.1 * Y.1) * P.1 := by
          calc (P⁻¹.1 * X.1 * P.1) * (P⁻¹.1 * Y.1 * P.1)
              = P⁻¹.1 * X.1 * (P.1 * P⁻¹.1) * Y.1 * P.1 := by simp [Matrix.mul_assoc]
            _ = P⁻¹.1 * (X.1 * Y.1) * P.1 := by rw [hPP, mul_one]; simp [Matrix.mul_assoc]
        rw [hcalc] }
  set H' := H.map conjSL
  have hU_e0 : (conjSL U).1.mulVec ![1, 0] = ![1, 0] := by
    have hPe0 : P.1.mulVec ![1, 0] = v0 := by
      ext k; fin_cases k <;> simp [P, Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (P⁻¹.1 * U.1 * P.1).mulVec ![1, 0] = ![1, 0]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPe0, hUv0, ← hPe0, Matrix.mulVec_mulVec]
    have hPP : P⁻¹.1 * P.1 = 1 := by change (P⁻¹ * P).1 = 1; rw [inv_mul_cancel]; rfl
    rw [hPP, Matrix.one_mulVec]
  have hU_form : ∃ c : ZMod p, c ≠ 0 ∧ conjSL U = transU c := by
    have h00 : (conjSL U).1 0 0 = 1 := by
      have e := congrFun hU_e0 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e
    have h10 : (conjSL U).1 1 0 = 0 := by
      have e := congrFun hU_e0 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e
    have h11 : (conjSL U).1 1 1 = 1 := by
      have hdet := sl2_det_eq (conjSL U)
      rw [h00, h10, mul_zero, sub_zero, one_mul] at hdet; exact hdet
    refine ⟨(conjSL U).1 0 1, ?_, ?_⟩
    · intro h01
      apply hUne
      have hc1 : conjSL U = 1 := by
        apply Subtype.ext; apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
      have h1 : P⁻¹.1 * U.1 * P.1 = 1 := congrArg Subtype.val hc1
      have hPP : P.1 * P⁻¹.1 = 1 := by change (P * P⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      apply Subtype.ext
      calc U.1 = (P.1 * P⁻¹.1) * U.1 * (P.1 * P⁻¹.1) := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
        _ = P.1 * (P⁻¹.1 * U.1 * P.1) * P⁻¹.1 := by simp [Matrix.mul_assoc]
        _ = P.1 * 1 * P⁻¹.1 := by rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hPP]
    · apply Subtype.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [transU, h00, h10, h11]
  have hU2_e1 : (conjSL U2).1.mulVec ![0, 1] = ![0, 1] := by
    have hPe1 : P.1.mulVec ![0, 1] = v1 := by
      ext k; fin_cases k <;> simp [P, Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (P⁻¹.1 * U2.1 * P.1).mulVec ![0, 1] = ![0, 1]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPe1, hU2v1, ← hPe1, Matrix.mulVec_mulVec]
    have hPP : P⁻¹.1 * P.1 = 1 := by change (P⁻¹ * P).1 = 1; rw [inv_mul_cancel]; rfl
    rw [hPP, Matrix.one_mulVec]
  have hU2_form : ∃ d : ZMod p, d ≠ 0 ∧ conjSL U2 = transL d := by
    have h01 : (conjSL U2).1 0 1 = 0 := by
      have e := congrFun hU2_e1 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e
    have h11 : (conjSL U2).1 1 1 = 1 := by
      have e := congrFun hU2_e1 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e
    have h00 : (conjSL U2).1 0 0 = 1 := by
      have hdet := sl2_det_eq (conjSL U2)
      rw [h01, h11, mul_one, zero_mul, sub_zero] at hdet; exact hdet
    refine ⟨(conjSL U2).1 1 0, ?_, ?_⟩
    · intro h10
      apply hU2ne
      have hc1 : conjSL U2 = 1 := by
        apply Subtype.ext; apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
      have h1 : P⁻¹.1 * U2.1 * P.1 = 1 := congrArg Subtype.val hc1
      have hPP : P.1 * P⁻¹.1 = 1 := by change (P * P⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      apply Subtype.ext
      calc U2.1 = (P.1 * P⁻¹.1) * U2.1 * (P.1 * P⁻¹.1) := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
        _ = P.1 * (P⁻¹.1 * U2.1 * P.1) * P⁻¹.1 := by simp [Matrix.mul_assoc]
        _ = P.1 * 1 * P⁻¹.1 := by rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hPP]
    · apply Subtype.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [transL, h00, h01, h11]
  rcases hU_form with ⟨c, hc0, hUc⟩
  rcases hU2_form with ⟨d, hd0, hU2d⟩
  have hH'U : ∀ t : ZMod p, transU t ∈ H' := by
    intro t
    have hmem : transU c ∈ H' := hUc ▸ Subgroup.mem_map_of_mem conjSL hUH
    have hpow := H'.pow_mem hmem (t * c⁻¹).val
    rw [transU_pow, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc0, mul_one] at hpow
    exact hpow
  have hH'L : ∀ t : ZMod p, transL t ∈ H' := by
    intro t
    have hmem : transL d ∈ H' := hU2d ▸ Subgroup.mem_map_of_mem conjSL hU2H
    have hpow := H'.pow_mem hmem (t * d⁻¹).val
    rw [transL_pow, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd0, mul_one] at hpow
    exact hpow
  have hH'top : H' = ⊤ := sl2_eq_top_of_transvections H' hH'U hH'L
  rw [eq_top_iff]
  intro X _
  have hX' : conjSL X ∈ H' := by rw [hH'top]; trivial
  rcases hX' with ⟨Y, hYH, hYX⟩
  have hYeq : Y = X := by
    have h1 := congrArg Subtype.val hYX
    change P⁻¹.1 * Y.1 * P.1 = P⁻¹.1 * X.1 * P.1 at h1
    have hPP : P.1 * P⁻¹.1 = 1 := by change (P * P⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
    apply Subtype.ext
    calc Y.1 = (P.1 * P⁻¹.1) * Y.1 * (P.1 * P⁻¹.1) := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
      _ = P.1 * (P⁻¹.1 * Y.1 * P.1) * P⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = P.1 * (P⁻¹.1 * X.1 * P.1) * P⁻¹.1 := by rw [h1]
      _ = (P.1 * P⁻¹.1) * X.1 * (P.1 * P⁻¹.1) := by simp [Matrix.mul_assoc]
      _ = X.1 := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
  rwa [← hYeq]

end CaseUnipotent

section QuadExtKlein

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Existence of a non-square in `ZMod p` for odd prime `p`. -/
private lemma exists_nonsquare_zmod (hp2 : p ≠ 2) :
    ∃ d : ZMod p, ∀ x : ZMod p, x ^ 2 ≠ d := by
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (fun x : ZMod p => x ^ 2) := hall
  have hinj : Function.Injective (fun x : ZMod p => x ^ 2) :=
    Finite.injective_iff_surjective.mpr hsurj
  have h1m1 : (1 : ZMod p) = -1 := hinj (by simp)
  have h2 : (2 : ZMod p) = 0 := by
    calc (2 : ZMod p) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [← h1m1]
      _ = 0 := by ring
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hp2' : p = 2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) Nat.prime_two).mp hdvd
  exact hp2 hp2'

/-- Lightweight quadratic extension `𝔽_{p^2} = 𝔽_p[√d]` for a non-square `d ∈ 𝔽_p`. -/
@[ext]
private structure QuadExt (p : ℕ) (d : ZMod p) : Type where
  re : ZMod p
  im : ZMod p
  deriving DecidableEq

namespace QuadExt

variable {d : ZMod p}

private def zero : QuadExt p d := ⟨0, 0⟩
private def one : QuadExt p d := ⟨1, 0⟩
private def add (x y : QuadExt p d) : QuadExt p d := ⟨x.re + y.re, x.im + y.im⟩
private def neg (x : QuadExt p d) : QuadExt p d := ⟨-x.re, -x.im⟩
private def sub (x y : QuadExt p d) : QuadExt p d := ⟨x.re - y.re, x.im - y.im⟩
private def mul (x y : QuadExt p d) : QuadExt p d :=
  ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩
private def norm (x : QuadExt p d) : ZMod p := x.re ^ 2 - d * x.im ^ 2
private def inv (x : QuadExt p d) : QuadExt p d :=
  ⟨x.re / norm x, -x.im / norm x⟩

private instance : Zero (QuadExt p d) := ⟨zero⟩
private instance : One (QuadExt p d) := ⟨one⟩
private instance : Add (QuadExt p d) := ⟨add⟩
private instance : Neg (QuadExt p d) := ⟨neg⟩
private instance : Sub (QuadExt p d) := ⟨sub⟩
private instance : Mul (QuadExt p d) := ⟨mul⟩
private instance : Inv (QuadExt p d) := ⟨inv⟩

@[simp] private lemma zero_re : (0 : QuadExt p d).re = 0 := rfl
@[simp] private lemma zero_im : (0 : QuadExt p d).im = 0 := rfl
@[simp] private lemma one_re : (1 : QuadExt p d).re = 1 := rfl
@[simp] private lemma one_im : (1 : QuadExt p d).im = 0 := rfl
@[simp] private lemma add_re (x y : QuadExt p d) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im (x y : QuadExt p d) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma neg_re (x : QuadExt p d) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : QuadExt p d) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : QuadExt p d) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : QuadExt p d) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : QuadExt p d) : (x * y).re = x.re * y.re + d * x.im * y.im := rfl
@[simp] private lemma mul_im (x y : QuadExt p d) : (x * y).im = x.re * y.im + x.im * y.re := rfl

private instance : CommRing (QuadExt p d) where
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
  natCast n := ⟨(n : ZMod p), 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ZMod p) = (n : ZMod p) + 1; push_cast; rfl
    · change (0 : ZMod p) = 0 + 0; simp
  intCast n := ⟨(n : ZMod p), 0⟩
  intCast_ofNat n := by ext <;> simp [Nat.cast]
  intCast_negSucc n := by
    ext
    · change ((Int.negSucc n : ℤ) : ZMod p) = -(((n + 1 : ℕ) : ZMod p))
      rw [Int.negSucc_eq]; push_cast; rfl
    · change (0 : ZMod p) = -(0 : ZMod p); simp
  mul_comm a b := by ext <;> simp <;> ring

private instance : Fintype (QuadExt p d) :=
  Fintype.ofEquiv (ZMod p × ZMod p)
    { toFun := fun ⟨a, b⟩ => ⟨a, b⟩
      invFun := fun ⟨a, b⟩ => ⟨a, b⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private lemma norm_ne_zero (hd : ∀ x : ZMod p, x ^ 2 ≠ d) {x : QuadExt p d} (hx : x ≠ 0) :
    norm x ≠ 0 := by
  intro h0
  unfold norm at h0
  by_cases him : x.im = 0
  · rw [him] at h0; simp at h0
    exact hx (by ext <;> simp [h0, him])
  · have hsq : (x.re / x.im) ^ 2 = d := by
      field_simp [him]
      linear_combination h0
    exact hd (x.re / x.im) hsq

@[instance_reducible]
private def toField (hd : ∀ x : ZMod p, x ^ 2 ≠ d) : Field (QuadExt p d) :=
  { (inferInstance : CommRing (QuadExt p d)) with
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuadExt.re h)⟩
    inv := inv
    mul_inv_cancel := fun a ha => by
      have hn := norm_ne_zero hd ha
      ext
      · change a.re * (a.re / norm a) + d * a.im * (-a.im / norm a) = 1
        unfold norm at hn ⊢
        field_simp [hn]; ring
      · change a.re * (-a.im / norm a) + a.im * (a.re / norm a) = 0
        field_simp [hn]; ring
    inv_zero := by ext <;> simp [inv, norm]
    qsmul := _
    nnqsmul := _ }

private def emb (d : ZMod p) : ZMod p →+* QuadExt p d :=
  { toFun := fun a => ⟨a, 0⟩
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => by ext <;> simp
    map_mul' := fun _ _ => by ext <;> simp }

/-- Every element of `ZMod p` has a square root in `QuadExt p d` (for odd prime `p` and non-square `d`). -/
private lemma exists_sqrt_in_quadExt (hp2 : p ≠ 2) {d : ZMod p}
    (hd : ∀ x : ZMod p, x ^ 2 ≠ d) (c : ZMod p) :
    ∃ s : QuadExt p d, s * s = emb d c := by
  by_cases hc : c = 0
  · exact ⟨0, by rw [hc]; ext <;> simp [emb]⟩
  · by_cases hsq : ∃ r : ZMod p, r ^ 2 = c
    · rcases hsq with ⟨r, rfl⟩
      refine ⟨⟨r, 0⟩, ?_⟩
      ext
      · change r * r + d * 0 * 0 = r ^ 2; ring
      · change r * 0 + 0 * r = 0; ring
    · have hd0 : d ≠ 0 := fun h => hd 0 (by simp [h])
      let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ :=
        { toFun := fun x => x ^ 2
          map_one' := one_pow 2
          map_mul' := fun x y => mul_pow x y 2 }
      have hker_card : Nat.card sqHom.ker = 2 := by
        have hker : (sqHom.ker : Set (ZMod p)ˣ) = {1, -1} := by
          ext x
          simp only [SetLike.mem_coe, MonoidHom.mem_ker, sqHom, MonoidHom.coe_mk, OneHom.coe_mk,
            Set.mem_insert_iff, Set.mem_singleton_iff, Units.ext_iff, Units.val_pow_eq_pow_val,
            Units.val_one, Units.val_neg]
          constructor
          · intro h
            have h0 : (x.1 - 1) * (x.1 + 1) = 0 := by linear_combination h
            rcases mul_eq_zero.mp h0 with h1 | hm1
            · left; exact sub_eq_zero.mp h1
            · right; exact eq_neg_of_add_eq_zero_left hm1
          · rintro (h | h)
            · simp [h]
            · simp [h]
        have h1ne : (1 : (ZMod p)ˣ) ≠ -1 := by
          intro h
          have hv : (1 : ZMod p) = -1 := congrArg Units.val h
          have h2 : (2 : ZMod p) = 0 := by linear_combination hv
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) Nat.prime_two).mp hdvd)
        rw [show Nat.card sqHom.ker = Set.ncard (sqHom.ker : Set (ZMod p)ˣ) from
          (Nat.card_coe_set_eq _).symm, hker, Set.ncard_pair h1ne]
      have hind : sqHom.range.index = 2 := by
        have h1 := Subgroup.card_mul_index sqHom.range
        have h2 : Nat.card sqHom.range * Nat.card sqHom.ker = Nat.card (ZMod p)ˣ := by
          have e := QuotientGroup.quotientKerEquivRange sqHom
          rw [← Nat.card_congr e.toEquiv]
          have hlag := Subgroup.card_mul_index sqHom.ker
          change Nat.card ((ZMod p)ˣ ⧸ sqHom.ker) * Nat.card sqHom.ker = Nat.card (ZMod p)ˣ
          rw [mul_comm]; exact hlag
        have hpos : 0 < Nat.card sqHom.range := Nat.card_pos
        have hmul : Nat.card sqHom.range * sqHom.range.index = Nat.card sqHom.range * 2 := by
          rw [h1, ← h2, hker_card]
        exact mul_left_cancel₀ (Nat.ne_of_gt hpos) hmul
      let cu : (ZMod p)ˣ := Units.mk0 c hc
      let du : (ZMod p)ˣ := Units.mk0 d hd0
      have hcu : cu ∉ sqHom.range := by
        rintro ⟨r, hr⟩
        exact hsq ⟨r.1, congrArg Units.val hr⟩
      have hdu : du ∉ sqHom.range := by
        rintro ⟨r, hr⟩
        exact hd r.1 (congrArg Units.val hr)
      have hqcard : Nat.card ((ZMod p)ˣ ⧸ sqHom.range) = 2 := hind
      have hmem : cu * du⁻¹ ∈ sqHom.range := by
        let q := QuotientGroup.mk' sqHom.range
        have hqcu : q cu ≠ 1 := fun h => hcu ((QuotientGroup.eq_one_iff cu).mp h)
        have hqdu : q du ≠ 1 := fun h => hdu ((QuotientGroup.eq_one_iff du).mp h)
        have : Fintype ((ZMod p)ˣ ⧸ sqHom.range) := Fintype.ofFinite _
        have hfc : Fintype.card ((ZMod p)ˣ ⧸ sqHom.range) = 2 := by
          simpa [Nat.card_eq_fintype_card] using hqcard
        have hqeq : q cu = q du := by
          by_contra hne
          have h3 : ({1, q cu, q du} : Finset ((ZMod p)ˣ ⧸ sqHom.range)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hne]
            · simp [Ne.symm hqcu, Ne.symm hqdu]
          have hle : ({1, q cu, q du} : Finset ((ZMod p)ˣ ⧸ sqHom.range)).card ≤
              Fintype.card ((ZMod p)ˣ ⧸ sqHom.range) := Finset.card_le_univ _
          omega
        have h1 : q (cu * du⁻¹) = 1 := by
          rw [map_mul, map_inv, hqeq, mul_inv_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h1
      rcases hmem with ⟨r, hr⟩
      have hrv : r.1 ^ 2 = c * d⁻¹ := congrArg Units.val hr
      refine ⟨⟨0, r.1⟩, ?_⟩
      ext
      · change 0 * 0 + d * r.1 * r.1 = c
        calc 0 * 0 + d * r.1 * r.1 = d * (r.1 ^ 2) := by ring
          _ = d * (c * d⁻¹) := by rw [hrv]
          _ = c := by field_simp [hd0]
      · change 0 * r.1 + r.1 * 0 = 0; ring

end QuadExt

section MobiusKlein

variable {K : Type*} [Field K] [DecidableEq K]

/-- Möbius action of `SL_2(K)` on `ℙ^1(K) = Option K` (`none = ∞`, `some z = [z : 1]`). -/
private def mobius (M : Matrix.SpecialLinearGroup (Fin 2) K) : Option K → Option K
  | none => if M.1 1 0 = 0 then none else some (M.1 0 0 / M.1 1 0)
  | some z =>
    if M.1 1 0 * z + M.1 1 1 = 0 then none
    else some ((M.1 0 0 * z + M.1 0 1) / (M.1 1 0 * z + M.1 1 1))

private lemma mobius_one (x : Option K) : mobius (1 : Matrix.SpecialLinearGroup (Fin 2) K) x = x := by
  cases x <;> simp [mobius]

private lemma mobius_neg (M : Matrix.SpecialLinearGroup (Fin 2) K) (x : Option K) :
    mobius (negSL2 M) x = mobius M x := by
  cases x with
  | none =>
    simp only [mobius, negSL2_val, Matrix.neg_apply, neg_eq_zero, neg_div_neg_eq]
  | some z =>
    simp only [mobius, negSL2_val, Matrix.neg_apply]
    have h1 : -M.1 1 0 * z + -M.1 1 1 = -(M.1 1 0 * z + M.1 1 1) := by ring
    have h2 : -M.1 0 0 * z + -M.1 0 1 = -(M.1 0 0 * z + M.1 0 1) := by ring
    simp only [h1, h2, neg_eq_zero, neg_div_neg_eq]

private lemma mobius_mul (M N : Matrix.SpecialLinearGroup (Fin 2) K) (x : Option K) :
    mobius (M * N) x = mobius M (mobius N x) := by
  have hM := sl2_det_eq M
  have hN := sl2_det_eq N
  cases x with
  | none =>
    simp only [mobius, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    by_cases hNc : N.1 1 0 = 0
    · simp only [hNc, ↓reduceIte, mul_zero, add_zero]
      have hNa : N.1 0 0 ≠ 0 := by
        intro h0; rw [h0, zero_mul, hNc, mul_zero, sub_self] at hN; exact zero_ne_one hN
      by_cases hMc : M.1 1 0 = 0
      · simp [hMc]
      · simp only [hMc, mul_eq_zero, hNa, or_self, ↓reduceIte]
        congr 1; field_simp [hNa, hMc]
    · simp only [hNc, ↓reduceIte]
      have hden : M.1 1 0 * (N.1 0 0 / N.1 1 0) + M.1 1 1 =
          (M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0) / N.1 1 0 := by
        field_simp [hNc]
      have hnum : M.1 0 0 * (N.1 0 0 / N.1 1 0) + M.1 0 1 =
          (M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0) / N.1 1 0 := by
        field_simp [hNc]
      simp only [hden, hnum, div_eq_zero_iff]
      by_cases hsum : M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0 = 0
      · simp [hsum]
      · simp only [hsum, hNc, or_self, ↓reduceIte]
        congr 1; field_simp [hNc, hsum]
  | some z =>
    simp only [mobius, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    set q := N.1 1 0 * z + N.1 1 1
    set r := N.1 0 0 * z + N.1 0 1
    have hnum_id : (M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0) * z +
        (M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1) = M.1 0 0 * r + M.1 0 1 * q := by
      simp only [q, r]; ring
    have hden_id : (M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0) * z +
        (M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1) = M.1 1 0 * r + M.1 1 1 * q := by
      simp only [q, r]; ring
    simp only [hnum_id, hden_id]
    by_cases hq : q = 0
    · simp only [hq, ↓reduceIte, mul_zero, add_zero]
      have hr : r ≠ 0 := by
        intro hr0
        have h1 : N.1 0 0 * q - N.1 1 0 * r = N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 := by
          simp only [q, r]; ring
        rw [hq, hr0, mul_zero, mul_zero, sub_self, hN] at h1
        exact zero_ne_one h1
      by_cases hMc : M.1 1 0 = 0
      · simp [hMc]
      · simp only [hMc, mul_eq_zero, hr, or_self, ↓reduceIte]
        congr 1; field_simp [hr, hMc]
    · simp only [hq, ↓reduceIte]
      have hd : M.1 1 0 * (r / q) + M.1 1 1 = (M.1 1 0 * r + M.1 1 1 * q) / q := by
        field_simp [hq]
      have hn : M.1 0 0 * (r / q) + M.1 0 1 = (M.1 0 0 * r + M.1 0 1 * q) / q := by
        field_simp [hq]
      simp only [hd, hn, div_eq_zero_iff]
      by_cases hsum : M.1 1 0 * r + M.1 1 1 * q = 0
      · simp [hsum]
      · simp only [hsum, hq, or_self, ↓reduceIte]
        congr 1; field_simp [hq, hsum]

/-- Any two matrices in `SL_2(K)` fixing the same two distinct points of `Option K` commute. -/
private lemma sl2_comm_of_fix_two (M N : Matrix.SpecialLinearGroup (Fin 2) K)
    {x1 x2 : Option K} (hne : x1 ≠ x2)
    (hM1 : mobius M x1 = x1) (hM2 : mobius M x2 = x2)
    (hN1 : mobius N x1 = x1) (hN2 : mobius N x2 = x2) :
    M * N = N * M := by
  have hdiag : ∀ X : Matrix.SpecialLinearGroup (Fin 2) K,
      mobius X none = none → mobius X (some 0) = some 0 →
      X.1 1 0 = 0 ∧ X.1 0 1 = 0 := by
    intro X h1 h2
    have hc : X.1 1 0 = 0 := by
      simp only [mobius] at h1
      by_cases hc0 : X.1 1 0 = 0
      · exact hc0
      · simp only [hc0, ↓reduceIte, reduceCtorEq] at h1
    have hd : X.1 1 1 ≠ 0 := by
      have hdet := sl2_det_eq X
      rw [hc, mul_zero, sub_zero] at hdet
      intro hd0; rw [hd0, mul_zero] at hdet; exact zero_ne_one hdet
    have hb : X.1 0 1 = 0 := by
      simp only [mobius, hc, zero_mul, zero_add, hd, ↓reduceIte, Option.some.injEq,
        div_eq_zero_iff, or_false] at h2
      simpa [mul_zero, zero_add] using h2
    exact ⟨hc, hb⟩
  suffices hP : ∃ P : Matrix.SpecialLinearGroup (Fin 2) K,
      mobius P none = x1 ∧ mobius P (some 0) = x2 by
    rcases hP with ⟨P, hP1, hP2⟩
    set M' := P⁻¹ * M * P
    set N' := P⁻¹ * N * P
    have hMP1 : mobius M' none = none := by
      simp only [M']; rw [mobius_mul, mobius_mul, hP1, hM1, ← hP1, ← mobius_mul, inv_mul_cancel, mobius_one]
    have hMP2 : mobius M' (some 0) = some 0 := by
      simp only [M']; rw [mobius_mul, mobius_mul, hP2, hM2, ← hP2, ← mobius_mul, inv_mul_cancel, mobius_one]
    have hNP1 : mobius N' none = none := by
      simp only [N']; rw [mobius_mul, mobius_mul, hP1, hN1, ← hP1, ← mobius_mul, inv_mul_cancel, mobius_one]
    have hNP2 : mobius N' (some 0) = some 0 := by
      simp only [N']; rw [mobius_mul, mobius_mul, hP2, hN2, ← hP2, ← mobius_mul, inv_mul_cancel, mobius_one]
    obtain ⟨hMc, hMb⟩ := hdiag M' hMP1 hMP2
    obtain ⟨hNc, hNb⟩ := hdiag N' hNP1 hNP2
    have hcommP : M' * N' = N' * M' := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      change (M'.1 * N'.1) i j = (N'.1 * M'.1) i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hMc, hMb, hNc, hNb] <;> ring
    have h1 : P⁻¹ * (M * N) * P = P⁻¹ * (N * M) * P := by
      simpa [M', N', mul_assoc] using hcommP
    have h2 := congrArg (fun X => P * X * P⁻¹) h1
    simpa [mul_assoc] using h2
  cases x1 with
  | none =>
    cases x2 with
    | none => exact absurd rfl hne
    | some z2 =>
      refine ⟨transU z2, ?_, ?_⟩
      · simp [mobius, transU]
      · simp [mobius, transU]
  | some z1 =>
    cases x2 with
    | none =>
      refine ⟨⟨!![z1, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, ?_, ?_⟩
      · simp [mobius]
      · simp [mobius]
    | some z2 =>
      have hz : z1 - z2 ≠ 0 := fun h => hne (by rw [sub_eq_zero.mp h])
      refine ⟨⟨!![z1 / (z1 - z2), z2; 1 / (z1 - z2), 1], by
        simp [Matrix.det_fin_two]; field_simp [hz]⟩, ?_, ?_⟩
      have h1 : (1 : K) / (z1 - z2) ≠ 0 := div_ne_zero one_ne_zero hz
      · change (if (1 : K) / (z1 - z2) = 0 then none
          else some ((z1 / (z1 - z2)) / (1 / (z1 - z2)))) = some z1
        simp only [h1, ↓reduceIte, Option.some.injEq]; field_simp [hz]
      · simp [mobius]

end MobiusKlein

/-- Pure arithmetic solver for Felix Klein's 3-orbit equation `o1 + o2 + o3 = N + 2`
with `5 ∣ N`, `N = o_i * n_i`, `n_i ≥ 2`, and `o_i ≠ 2`: forces every `n_i ∈ {2, 3, 5}`. -/
private lemma klein_three_orbits {N o1 o2 o3 n1 n2 n3 : ℕ}
    (h5 : 5 ∣ N) (hsum : o1 + o2 + o3 = N + 2)
    (hn1 : N = o1 * n1) (hn2 : N = o2 * n2) (hn3 : N = o3 * n3)
    (hg1 : 2 ≤ n1) (hg2 : 2 ≤ n2) (hg3 : 2 ≤ n3)
    (hc1 : o1 ≠ 2) (hc2 : o2 ≠ 2) (hc3 : o3 ≠ 2) :
    (n1 = 2 ∨ n1 = 3 ∨ n1 = 5) ∧ (n2 = 2 ∨ n2 = 3 ∨ n2 = 5) ∧ (n3 = 2 ∨ n3 = 3 ∨ n3 = 5) := by
  have hN5 : N % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp h5
  have hnot22 : ¬ (n1 = 2 ∧ n2 = 2) ∧ ¬ (n1 = 2 ∧ n3 = 2) ∧ ¬ (n2 = 2 ∧ n3 = 2) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; omega
    · rintro ⟨rfl, rfl⟩; omega
    · rintro ⟨rfl, rfl⟩; omega
  have hex2 : n1 = 2 ∨ n2 = 2 ∨ n3 = 2 := by
    by_contra hall3; push Not at hall3
    have h1 : o1 * 3 ≤ o1 * n1 := Nat.mul_le_mul_left o1 (by omega)
    have h2 : o2 * 3 ≤ o2 * n2 := Nat.mul_le_mul_left o2 (by omega)
    have h3 : o3 * 3 ≤ o3 * n3 := Nat.mul_le_mul_left o3 (by omega)
    omega
  have hpair : ∀ {a b c na nb nc : ℕ},
      a + b + c = N + 2 → N = a * na → N = b * nb → N = c * nc →
      na = 2 → 3 ≤ nb → 3 ≤ nc → nb ≤ 5 ∧ nc ≤ 5 := by
    intro a b c na nb nc hs ha hb hc hna hnb hnc
    subst hna
    have hbc : 2 * (b + c) = N + 4 := by omega
    have hmin3 : nb = 3 ∨ nc = 3 := by
      by_contra h4; push Not at h4
      have h1 : b * 4 ≤ b * nb := Nat.mul_le_mul_left b (by omega)
      have h2 : c * 4 ≤ c * nc := Nat.mul_le_mul_left c (by omega)
      omega
    rcases hmin3 with rfl | rfl
    · refine ⟨by omega, ?_⟩
      by_contra h6
      have h1 : c * 6 ≤ c * nc := Nat.mul_le_mul_left c (by omega)
      omega
    · refine ⟨?_, by omega⟩
      by_contra h6
      have h1 : b * 6 ≤ b * nb := Nat.mul_le_mul_left b (by omega)
      omega
  have hle5 : n1 ≤ 5 ∧ n2 ≤ 5 ∧ n3 ≤ 5 := by
    rcases hex2 with h1 | h2 | h3
    · obtain ⟨h2le, h3le⟩ := hpair hsum hn1 hn2 hn3 h1 (by omega) (by omega)
      exact ⟨by omega, h2le, h3le⟩
    · obtain ⟨h1le, h3le⟩ := hpair (by omega) hn2 hn1 hn3 h2 (by omega) (by omega)
      exact ⟨h1le, by omega, h3le⟩
    · obtain ⟨h1le, h2le⟩ := hpair (by omega) hn3 hn1 hn2 h3 (by omega) (by omega)
      exact ⟨h1le, h2le, by omega⟩
  have hne4 : ∀ {a b c na nb nc : ℕ},
      a + b + c = N + 2 → N = a * na → N = b * nb → N = c * nc →
      2 ≤ nb → nb ≤ 5 → 2 ≤ nc → nc ≤ 5 → na = 4 → False := by
    intro a b c na nb nc hs ha hb hc g2 l2 g3 l3 h4
    subst h4
    interval_cases nb <;> interval_cases nc <;> omega
  have h1ne4 : n1 ≠ 4 := hne4 hsum hn1 hn2 hn3 hg2 hle5.2.1 hg3 hle5.2.2
  have h2ne4 : n2 ≠ 4 := hne4 (by omega) hn2 hn1 hn3 hg1 hle5.1 hg3 hle5.2.2
  have h3ne4 : n3 ≠ 4 := hne4 (by omega) hn3 hn1 hn2 hg1 hle5.1 hg2 hle5.2.1
  omega

/-- Main theorem of `DicksonPSL2`: for prime `p ≡ 1 (mod 5)`, two non-commuting order-5 elements
`A, B ∈ SL_2(𝔽_p)` acting irreducibly on `𝔽_p^2` with `tr(A B⁻¹)` avoiding the `A_5`-trace locus
generate a subgroup whose commutator subgroup is all of `SL_2(𝔽_p)`. -/
theorem commutator_eq_top_of_order5_noncomm {p : ℕ} [Fact (Nat.Prime p)] (hp5 : p % 5 = 1)
    (A B : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    (hA5 : A ^ 5 = 1) (hB5 : B ^ 5 = 1)
    (hnoncomm : toPSL 2 (ZMod p) A * toPSL 2 (ZMod p) B ≠
      toPSL 2 (ZMod p) B * toPSL 2 (ZMod p) A)
    (hirr : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
      ¬ ((∃ c : ZMod p, A.1.mulVec v = c • v) ∧ (∃ c : ZMod p, B.1.mulVec v = c • v)))
    (htr : let t := (A * B⁻¹).1 0 0 + (A * B⁻¹).1 1 1
      t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧ t ^ 2 - t - 1 ≠ 0 ∧ t ^ 2 + t - 1 ≠ 0) :
    Subgroup.closure ({A, B} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))) = ⊤ ∧
    commutator (Subgroup.closure ({A, B} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)))) = ⊤ := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ge11 : 11 ≤ p := by
    by_contra hlt
    have h2 := hp_prime.two_le
    interval_cases p <;> first | omega | exact absurd hp_prime (by decide)
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdvd; omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdvd; omega
  set H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) := Subgroup.closure {A, B}
  have hAH : A ∈ H := Subgroup.subset_closure (by simp)
  have hBH : B ∈ H := Subgroup.subset_closure (by simp)
  by_cases hpH : p ∣ Nat.card H
  · have hHtop : H = ⊤ := sl2_eq_top_of_p_dvd_card hp2 A B hirr H hAH hBH hpH
    exact ⟨hHtop, sl2_commutator_eq_top_of_surj h2ne h3ne H (fun X => ⟨X, by rw [hHtop]; trivial, Or.inl rfl⟩)⟩
  · exfalso
    obtain ⟨d, hd⟩ := exists_nonsquare_zmod (p := p) hp2
    let : Field (QuadExt p d) := QuadExt.toField hd
    let embSL : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) →*
        Matrix.SpecialLinearGroup (Fin 2) (QuadExt p d) :=
      Matrix.SpecialLinearGroup.map (QuadExt.emb d)
    set G : Subgroup (PSL 2 (ZMod p)) := H.map (toPSL 2 (ZMod p))
    have : Fintype G := Fintype.ofFinite G
    have hG_dvd_H : Fintype.card G ∣ Nat.card H := by
      have : Fintype H := Fintype.ofFinite H
      have h1 : Nat.card G ∣ Nat.card H := by
        let f : H →* G := ((toPSL 2 (ZMod p)).comp H.subtype).codRestrict G (fun x => ⟨x.1, x.2, rfl⟩)
        have hf : Function.Surjective f := by
          rintro ⟨y, ⟨x, hxH, rfl⟩⟩
          exact ⟨⟨x, hxH⟩, Subtype.ext rfl⟩
        have e := QuotientGroup.quotientKerEquivOfSurjective f hf
        have hlag := Subgroup.card_mul_index f.ker
        change Nat.card f.ker * Nat.card (H ⧸ f.ker) = Nat.card H at hlag
        rw [Nat.card_congr e.toEquiv] at hlag
        exact ⟨Nat.card f.ker, by linarith [mul_comm (Nat.card f.ker) (Nat.card G)]⟩
      simpa [Nat.card_eq_fintype_card] using h1
    have hpG : ¬ (p ∣ Fintype.card G) := fun h => hpH (dvd_trans h hG_dvd_H)
    let actPSL : PSL 2 (ZMod p) → Option (QuadExt p d) → Option (QuadExt p d) := fun g x =>
      Quotient.liftOn' g (fun M => mobius (embSL M) x) (by
        intro M₁ M₂ hrel
        have heq : toPSL 2 (ZMod p) M₁ = toPSL 2 (ZMod p) M₂ := Quotient.sound' hrel
        rcases (sl2_toPSL_eq_iff M₁ M₂).mp heq with rfl | rfl
        · rfl
        · have hneg : embSL (negSL2 M₂) = negSL2 (embSL M₂) := by
            apply Subtype.ext; apply Matrix.ext; intro i j
            change QuadExt.emb d (-M₂.1 i j) = -(QuadExt.emb d (M₂.1 i j))
            exact map_neg (QuadExt.emb d) (M₂.1 i j)
          rw [hneg, mobius_neg])
    have hact_mk : ∀ M x, actPSL (toPSL 2 (ZMod p) M) x = mobius (embSL M) x := fun _ _ => rfl
    have hact_one : ∀ x, actPSL 1 x = x := fun x => by
      change actPSL (toPSL 2 (ZMod p) 1) x = x
      rw [hact_mk, map_one, mobius_one]
    have hact_mul : ∀ g₁ g₂ x, actPSL (g₁ * g₂) x = actPSL g₁ (actPSL g₂ x) := by
      intro g₁ g₂ x
      refine QuotientGroup.induction_on g₁ fun M₁ => ?_
      refine QuotientGroup.induction_on g₂ fun M₂ => ?_
      change actPSL (toPSL 2 (ZMod p) (M₁ * M₂)) x =
        actPSL (toPSL 2 (ZMod p) M₁) (actPSL (toPSL 2 (ZMod p) M₂) x)
      rw [hact_mk, hact_mk, hact_mk, map_mul, mobius_mul]
    let : MulAction G (Option (QuadExt p d)) :=
      { smul := fun g x => actPSL g.1 x
        one_smul := fun x => hact_one x
        mul_smul := fun g₁ g₂ x => hact_mul g₁.1 g₂.1 x }
    have hfix2 : ∀ g : G, g ≠ 1 →
        (Finset.univ.filter (fun x : Option (QuadExt p d) => g • x = x)).card = 2 := by
      intro g hgne
      rcases g.2 with ⟨M, _, hMg⟩
      have htr_ne : M.1 0 0 + M.1 1 1 ≠ 2 ∧ M.1 0 0 + M.1 1 1 ≠ -2 := by
        have hnot_unip : ∀ U : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
            toPSL 2 (ZMod p) U = g.1 → U.1 0 0 + U.1 1 1 = 2 → False := by
          intro U hUg hUtr
          have hUsq : (U.1 - 1) * (U.1 - 1) = 0 := by
            have hCH := sl2_cayley_hamilton U
            rw [hUtr] at hCH
            calc (U.1 - 1) * (U.1 - 1) = U.1 * U.1 - (2 : ZMod p) • U.1 + 1 := by
                  apply Matrix.ext; intro i j; simp [sub_mul, mul_sub, two_smul]; ring
              _ = 0 := by rw [hCH]; apply Matrix.ext; intro i j; simp
          have hUp : U ^ p = 1 := by
            apply Subtype.ext
            have hU1 : U.1 = 1 + (U.1 - 1) := by abel
            have hcomm : Commute (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) (U.1 - 1) := by
              simp [Commute, SemiconjBy]
            have hadd := mat_add_pow_prime (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) (U.1 - 1) hcomm
            have hN0 : (U.1 - 1) ^ p = 0 := by
              have hge2 : 2 ≤ p := hp_prime.two_le
              have h1 : (U.1 - 1) ^ (2 + (p - 2)) = 0 := by
                rw [pow_add, sq, hUsq, zero_mul]
              rwa [Nat.add_sub_of_le hge2] at h1
            change U.1 ^ p = 1
            rw [hU1, hadd, one_pow, hN0, add_zero]
          have hgp : g ^ p = 1 := by
            apply Subtype.ext; change g.1 ^ p = 1
            rw [← hUg, ← map_pow, hUp, map_one]
          have hordp : orderOf g = p := by
            have h1 := orderOf_dvd_of_pow_eq_one hgp
            rcases hp_prime.eq_one_or_self_of_dvd _ h1 with h | h
            · exact absurd (orderOf_eq_one_iff.mp h) hgne
            · exact h
          have hdvd : orderOf g ∣ Fintype.card G := orderOf_dvd_card
          rw [hordp] at hdvd
          exact hpG hdvd
        constructor
        · exact hnot_unip M hMg
        · intro htm2
          apply hnot_unip (negSL2 M)
          · rw [← hMg]; exact (sl2_toPSL_eq_iff (negSL2 M) M).mpr (Or.inr rfl)
          · change -(M.1 0 0) + -(M.1 1 1) = 2; linear_combination -htm2
      have hact_eq : ∀ x, g • x = mobius (embSL M) x := fun x => by
        change actPSL g.1 x = mobius (embSL M) x
        rw [← hMg]; rfl
      set a := M.1 0 0
      set b := M.1 0 1
      set c := M.1 1 0
      set d' := M.1 1 1
      have hdetM : a * d' - b * c = 1 := sl2_det_eq M
      have hembM : ∀ i j, (embSL M).1 i j = QuadExt.emb d (M.1 i j) := fun _ _ => rfl
      by_cases hc : c = 0
      · have had_ne : d' - a ≠ 0 := by
          intro h0
          have heq : a = d' := (sub_eq_zero.mp h0).symm
          rw [hc, mul_zero, sub_zero, heq] at hdetM
          have hsq : (d' - 1) * (d' + 1) = 0 := by linear_combination hdetM
          rcases mul_eq_zero.mp hsq with h1 | hm1
          · have : d' = 1 := sub_eq_zero.mp h1
            exact htr_ne.1 (by simp [a, d', heq, this]; ring)
          · have : d' = -1 := eq_neg_of_add_eq_zero_left hm1
            exact htr_ne.2 (by simp [a, d', heq, this]; ring)
        have hd'_ne : d' ≠ 0 := by
          intro h0; rw [h0, mul_zero, hc, mul_zero, sub_self] at hdetM; exact zero_ne_one hdetM
        set z0 : QuadExt p d := QuadExt.emb d (b / (d' - a))
        have hset : Finset.univ.filter (fun x : Option (QuadExt p d) => g • x = x) =
            {none, some z0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hact_eq]
          cases x with
          | none =>
            simp [mobius, hembM, show M.1 1 0 = 0 from hc]
          | some z =>
            have hd'e : QuadExt.emb d d' ≠ 0 := by
              intro h; exact hd'_ne (congrArg QuadExt.re h)
            have hade : QuadExt.emb d d' - QuadExt.emb d a ≠ 0 := by
              intro h; apply had_ne
              have := congrArg QuadExt.re h
              change d' - a = 0 at this
              exact this
            have hmob : mobius (embSL M) (some z) =
                some ((QuadExt.emb d a * z + QuadExt.emb d b) / QuadExt.emb d d') := by
              simp only [mobius, hembM, show M.1 1 0 = 0 from hc, map_zero, zero_mul, zero_add]
              change (if QuadExt.emb d d' = 0 then none
                else some ((QuadExt.emb d a * z + QuadExt.emb d b) / QuadExt.emb d d')) = _
              simp only [hd'e, ↓reduceIte]
            rw [hmob]
            simp only [Option.some.injEq, reduceCtorEq, false_or]
            constructor
            · intro hz
              have h1 : QuadExt.emb d a * z + QuadExt.emb d b = QuadExt.emb d d' * z := by
                field_simp [hd'e] at hz; linear_combination hz
              have h2 : (QuadExt.emb d d' - QuadExt.emb d a) * z = QuadExt.emb d b := by
                linear_combination -h1
              have h3 : (QuadExt.emb d d' - QuadExt.emb d a) * z0 = QuadExt.emb d b := by
                simp only [z0, ← map_sub, ← map_mul]
                congr 1; field_simp [had_ne]
              have h4 : (QuadExt.emb d d' - QuadExt.emb d a) * (z - z0) = 0 := by
                linear_combination h2 - h3
              exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hade)
            · rintro rfl
              have h3 : (QuadExt.emb d d' - QuadExt.emb d a) * z0 = QuadExt.emb d b := by
                simp only [z0, ← map_sub, ← map_mul]
                congr 1; field_simp [had_ne]
              field_simp [hd'e]; linear_combination -h3
        rw [hset, Finset.card_pair (by simp)]
      · set Δ : ZMod p := (a + d') ^ 2 - 4
        have hΔ0 : Δ ≠ 0 := by
          intro h0
          have hfac : (a + d' - 2) * (a + d' + 2) = 0 := by linear_combination h0
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact htr_ne.1 (sub_eq_zero.mp h1)
          · exact htr_ne.2 (eq_neg_of_add_eq_zero_left h2)
        obtain ⟨s, hs⟩ := QuadExt.exists_sqrt_in_quadExt hp2 hd Δ
        have hs0 : s ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hs
          exact hΔ0 (congrArg QuadExt.re hs.symm)
        have hce : QuadExt.emb d c ≠ 0 := fun h => hc (congrArg QuadExt.re h)
        have h2e : (2 : QuadExt p d) ≠ 0 := fun h => h2ne (congrArg QuadExt.re h)
        set z1 : QuadExt p d := (QuadExt.emb d (a - d') + s) / (2 * QuadExt.emb d c)
        set z2 : QuadExt p d := (QuadExt.emb d (a - d') - s) / (2 * QuadExt.emb d c)
        have hz12 : z1 ≠ z2 := by
          intro h
          have hdiff : z1 - z2 = 0 := sub_eq_zero.mpr h
          have hcalc : z1 - z2 = s / QuadExt.emb d c := by
            simp only [z1, z2]; field_simp [hce, h2e]; ring
          rw [hcalc, div_eq_zero_iff] at hdiff
          exact hdiff.elim hs0 hce
        have hquad : ∀ z : QuadExt p d,
            QuadExt.emb d c * z ^ 2 + QuadExt.emb d (d' - a) * z - QuadExt.emb d b = 0 ↔
            z = z1 ∨ z = z2 := by
          intro z
          have h4c : 4 * QuadExt.emb d c ≠ 0 := by
            have : (4 : QuadExt p d) = 2 * 2 := by ring
            rw [this]; exact mul_ne_zero (mul_ne_zero h2e h2e) hce
          have hid : 4 * QuadExt.emb d c *
              (QuadExt.emb d c * z ^ 2 + QuadExt.emb d (d' - a) * z - QuadExt.emb d b) =
              (2 * QuadExt.emb d c * z - QuadExt.emb d (a - d') - s) *
              (2 * QuadExt.emb d c * z - QuadExt.emb d (a - d') + s) := by
            have hΔ_id : s * s = QuadExt.emb d (a - d') ^ 2 + 4 * QuadExt.emb d b * QuadExt.emb d c := by
              rw [hs]
              have hZ : Δ = (a - d') ^ 2 + 4 * b * c := by
                simp only [Δ]; linear_combination 4 * hdetM
              rw [hZ]; simp [sq, map_add, map_mul, map_ofNat]
            have hneg_ad : QuadExt.emb d (d' - a) = -QuadExt.emb d (a - d') := by
              rw [← map_neg]; congr 1; ring
            rw [hneg_ad]; linear_combination hΔ_id
          constructor
          · intro h0
            have hprod : (2 * QuadExt.emb d c * z - QuadExt.emb d (a - d') - s) *
                (2 * QuadExt.emb d c * z - QuadExt.emb d (a - d') + s) = 0 := by
              rw [← hid, h0, mul_zero]
            rcases mul_eq_zero.mp hprod with h1 | h2
            · left; simp only [z1]; field_simp [hce, h2e]; linear_combination h1
            · right; simp only [z2]; field_simp [hce, h2e]; linear_combination h2
          · rintro (rfl | rfl)
            · apply mul_left_cancel₀ h4c; rw [mul_zero, hid]
              have : 2 * QuadExt.emb d c * z1 - QuadExt.emb d (a - d') - s = 0 := by
                simp only [z1]; field_simp [hce, h2e]; ring
              rw [this, zero_mul]
            · apply mul_left_cancel₀ h4c; rw [mul_zero, hid]
              have : 2 * QuadExt.emb d c * z2 - QuadExt.emb d (a - d') + s = 0 := by
                simp only [z2]; field_simp [hce, h2e]; ring
              rw [this, mul_zero]
        have hden_ne : ∀ z : QuadExt p d, (z = z1 ∨ z = z2) →
            QuadExt.emb d c * z + QuadExt.emb d d' ≠ 0 := by
          intro z hz h0
          have hq := (hquad z).mpr hz
          have hnum : QuadExt.emb d a * z + QuadExt.emb d b = 0 := by
            have : QuadExt.emb d c * z ^ 2 + QuadExt.emb d (d' - a) * z - QuadExt.emb d b =
                z * (QuadExt.emb d c * z + QuadExt.emb d d') -
                (QuadExt.emb d a * z + QuadExt.emb d b) := by
              rw [map_sub]; ring
            rw [this, h0, mul_zero, zero_sub, neg_eq_zero] at hq
            exact hq
          have h1 : QuadExt.emb d a * (QuadExt.emb d c * z + QuadExt.emb d d') -
              QuadExt.emb d c * (QuadExt.emb d a * z + QuadExt.emb d b) = 1 := by
            have : QuadExt.emb d a * QuadExt.emb d d' - QuadExt.emb d b * QuadExt.emb d c = 1 := by
              rw [← map_mul, ← map_mul, ← map_sub, hdetM, map_one]
            linear_combination this
          rw [h0, hnum, mul_zero, mul_zero, sub_self] at h1
          exact zero_ne_one h1
        have hset : Finset.univ.filter (fun x : Option (QuadExt p d) => g • x = x) =
            {some z1, some z2} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hact_eq]
          cases x with
          | none =>
            simp [mobius, hembM, show M.1 1 0 = c from rfl, hce]
          | some z =>
            simp only [mobius, hembM, show M.1 1 0 = c from rfl, show M.1 1 1 = d' from rfl,
              show M.1 0 0 = a from rfl, show M.1 0 1 = b from rfl]
            by_cases hden : QuadExt.emb d c * z + QuadExt.emb d d' = 0
            · simp only [hden, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]
              intro hz; exact hden_ne z hz hden
            · simp only [hden, ↓reduceIte, Option.some.injEq]
              rw [← hquad z]
              constructor
              · intro hz
                have h1 : QuadExt.emb d a * z + QuadExt.emb d b =
                    z * (QuadExt.emb d c * z + QuadExt.emb d d') := (div_eq_iff hden).mp hz
                rw [map_sub]; linear_combination -h1
              · intro hq
                rw [div_eq_iff hden]
                rw [map_sub] at hq; linear_combination -hq
        rw [hset, Finset.card_pair (fun h => hz12 (Option.some.inj h))]
    let : DecidableEq G := Classical.decEq G
    let : DecidablePred (fun x : Option (QuadExt p d) => ∃ g : G, g ≠ 1 ∧ g • x = x) :=
      Classical.decPred _
    set Pfix : Finset (Option (QuadExt p d)) :=
      Finset.univ.filter (fun x => ∃ g : G, g ≠ 1 ∧ g • x = x)
    have hdouble :
        2 * (Fintype.card G - 1) =
        ∑ x ∈ Pfix, ((Finset.univ.filter (fun g : G => g • x = x)).card - 1) := by
      have hLHS : 2 * (Fintype.card G - 1) =
          ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1),
            (Finset.univ.filter (fun x : Option (QuadExt p d) => g • x = x)).card := by
        have hsum : ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1),
            (Finset.univ.filter (fun x : Option (QuadExt p d) => g • x = x)).card =
            ∑ _g ∈ Finset.univ.filter (fun g : G => g ≠ 1), 2 :=
          Finset.sum_congr rfl (fun g hg => hfix2 g (Finset.mem_filter.mp hg).2)
        rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
        have hfc : (Finset.univ.filter (fun g : G => g ≠ 1)).card = Fintype.card G - 1 := by
          have h1 : Finset.univ.filter (fun g : G => g ≠ 1) = Finset.univ.erase 1 := by
            ext g; simp
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        rw [hfc]
      have hswap :
          ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1),
            (Finset.univ.filter (fun x : Option (QuadExt p d) => g • x = x)).card =
          ∑ x : Option (QuadExt p d),
            (Finset.univ.filter (fun g : G => g ≠ 1 ∧ g • x = x)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_filter]
        have hpush : ∀ g : G, (if g ≠ 1 then ∑ x : Option (QuadExt p d), if g • x = x then 1 else 0 else 0) =
            ∑ x : Option (QuadExt p d), if g ≠ 1 ∧ g • x = x then 1 else 0 := by
          intro g
          by_cases hg : g ≠ 1 <;> simp [hg]
        rw [Finset.sum_congr rfl (fun g _ => hpush g), Finset.sum_comm]
      have hRHS :
          ∑ x : Option (QuadExt p d),
            (Finset.univ.filter (fun g : G => g ≠ 1 ∧ g • x = x)).card =
          ∑ x ∈ Pfix, ((Finset.univ.filter (fun g : G => g • x = x)).card - 1) := by
        rw [← Finset.sum_subset (Finset.subset_univ Pfix)]
        · refine Finset.sum_congr rfl fun x _ => ?_
          have herase : Finset.univ.filter (fun g : G => g ≠ 1 ∧ g • x = x) =
              (Finset.univ.filter (fun g : G => g • x = x)).erase 1 := by
            ext g; simp
          rw [herase, Finset.card_erase_of_mem (by simp)]
        · intro x _ hx
          simp only [Pfix, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hx
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro g _; rintro ⟨hne, hfx⟩; exact hx g hne hfx
      rw [hLHS, hswap, hRHS]
    let orbFinset (x : Option (QuadExt p d)) : Finset (Option (QuadExt p d)) :=
      Finset.univ.image (fun g : G => g • x)
    have horb_mem : ∀ x, x ∈ orbFinset x := fun x =>
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩
    have horb_eq : ∀ x y, y ∈ orbFinset x → orbFinset y = orbFinset x := by
      intro x y hy
      rcases Finset.mem_image.mp hy with ⟨g0, _, rfl⟩
      ext z; simp only [orbFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨g * g0, mul_smul g g0 x⟩
      · rintro ⟨g, rfl⟩; exact ⟨g * g0⁻¹, by rw [mul_smul, inv_smul_smul]⟩
    have horb_Pfix : ∀ x ∈ Pfix, ∀ y ∈ orbFinset x, y ∈ Pfix := by
      intro x hx y hy
      rcases Finset.mem_image.mp hy with ⟨g0, _, rfl⟩
      rcases (Finset.mem_filter.mp hx).2 with ⟨g, hgne, hgx⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, g0 * g * g0⁻¹, ?_, ?_⟩
      · intro h1; apply hgne
        have := congrArg (fun u => g0⁻¹ * u * g0) h1; simpa [mul_assoc] using this
      · rw [mul_smul, mul_smul, inv_smul_smul, hgx]
    have horb_stab : ∀ x : Option (QuadExt p d),
        (orbFinset x).card * (Finset.univ.filter (fun g : G => g • x = x)).card = Fintype.card G := by
      intro x
      let stab : Subgroup G := MulAction.stabilizer G x
      have hsc : (Finset.univ.filter (fun g : G => g • x = x)).card = Nat.card stab := by
        have : Fintype stab := Fintype.ofFinite stab
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rfl
      have hoc : (orbFinset x).card = Nat.card (MulAction.orbit G x) := by
        have : Fintype (MulAction.orbit G x) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (orbFinset x)]
        refine Fintype.card_congr
          ({ toFun := fun y => ⟨y.1, by
              rcases Finset.mem_image.mp y.2 with ⟨g, _, hg⟩
              exact ⟨g, hg⟩⟩
             invFun := fun y => ⟨y.1, by
              rcases y.2 with ⟨g, hg⟩
              exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hg⟩⟩
             left_inv := fun ⟨_, _⟩ => rfl
             right_inv := fun ⟨_, _⟩ => rfl } : {y // y ∈ orbFinset x} ≃ MulAction.orbit G x)
      rw [hsc, hoc]
      have heq := MulAction.orbitEquivQuotientStabilizer G x
      rw [Nat.card_congr heq]
      have hlag := Subgroup.card_mul_index stab
      simpa [Nat.card_eq_fintype_card, mul_comm, Subgroup.index] using hlag
    set Orbs : Finset (Finset (Option (QuadExt p d))) := Pfix.image orbFinset
    have hPfix_bUnion : Orbs.biUnion id = Pfix := by
      ext y; simp only [Finset.mem_biUnion, id_eq, Orbs, Finset.mem_image]
      constructor
      · rintro ⟨O, ⟨x, hx, rfl⟩, hyO⟩; exact horb_Pfix x hx y hyO
      · intro hy; exact ⟨orbFinset y, ⟨y, hy, rfl⟩, horb_mem y⟩
    have hOrbs_disj : (Orbs : Set (Finset (Option (QuadExt p d)))).PairwiseDisjoint id := by
      intro O₁ hO₁ O₂ hO₂ hne
      rcases Finset.mem_image.mp hO₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hO₂ with ⟨x₂, _, rfl⟩
      change Disjoint (orbFinset x₁) (orbFinset x₂)
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact hne (by rw [← horb_eq x₁ y hy1, horb_eq x₂ y hy2])
    have hsum_orbs :
        ∑ x ∈ Pfix, ((Finset.univ.filter (fun g : G => g • x = x)).card - 1) =
        ∑ O ∈ Orbs, (Fintype.card G - O.card) := by
      rw [← hPfix_bUnion, Finset.sum_biUnion hOrbs_disj]
      refine Finset.sum_congr rfl fun O hO => ?_
      rcases Finset.mem_image.mp hO with ⟨x0, _, rfl⟩
      have hconst : ∀ y ∈ orbFinset x0,
          (Finset.univ.filter (fun g : G => g • y = y)).card - 1 =
          (Finset.univ.filter (fun g : G => g • x0 = x0)).card - 1 := by
        intro y hy
        have heq := horb_eq x0 y hy
        have h1 := horb_stab y
        have h2 := horb_stab x0
        rw [heq] at h1
        have hpos : 0 < (orbFinset x0).card := Finset.card_pos.mpr ⟨x0, horb_mem x0⟩
        have hc := mul_left_cancel₀ (Nat.ne_of_gt hpos) (h1.trans h2.symm)
        rw [hc]
      change ∑ y ∈ orbFinset x0, ((Finset.univ.filter (fun g : G => g • y = y)).card - 1) = _
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      rw [Nat.mul_sub_left_distrib, mul_one, horb_stab x0]
    set N := Fintype.card G
    have hA_in_G : toPSL 2 (ZMod p) A ∈ G := ⟨A, hAH, rfl⟩
    have hB_in_G : toPSL 2 (ZMod p) B ∈ G := ⟨B, hBH, rfl⟩
    let aG : G := ⟨toPSL 2 (ZMod p) A, hA_in_G⟩
    let bG : G := ⟨toPSL 2 (ZMod p) B, hB_in_G⟩
    have haG_ne : aG ≠ 1 := by
      intro h1; apply hnoncomm
      have : toPSL 2 (ZMod p) A = 1 := congrArg Subtype.val h1
      rw [this, one_mul, mul_one]
    have haG5 : aG ^ 5 = 1 := by
      apply Subtype.ext; change (toPSL 2 (ZMod p) A) ^ 5 = 1
      rw [← map_pow, hA5, map_one]
    have hbG5 : bG ^ 5 = 1 := by
      apply Subtype.ext; change (toPSL 2 (ZMod p) B) ^ 5 = 1
      rw [← map_pow, hB5, map_one]
    have h5dvdN : 5 ∣ N := by
      have hord : orderOf aG = 5 := by
        have h1 := orderOf_dvd_of_pow_eq_one haG5
        rcases Nat.prime_five.eq_one_or_self_of_dvd _ h1 with h | h
        · exact absurd (orderOf_eq_one_iff.mp h) haG_ne
        · exact h
      have hdvd : orderOf aG ∣ N := orderOf_dvd_card
      rwa [hord] at hdvd
    have hN_ge5 : 5 ≤ N := Nat.le_of_dvd Fintype.card_pos h5dvdN
    have hO_props : ∀ O ∈ Orbs, 0 < O.card ∧ O.card ∣ N ∧ 2 * O.card ≤ N := by
      intro O hO
      rcases Finset.mem_image.mp hO with ⟨x, hx, rfl⟩
      have hpos : 0 < (orbFinset x).card := Finset.card_pos.mpr ⟨x, horb_mem x⟩
      have hst := horb_stab x
      have hstab2 : 2 ≤ (Finset.univ.filter (fun g : G => g • x = x)).card := by
        rcases (Finset.mem_filter.mp hx).2 with ⟨g, hgne, hgx⟩
        have hsub : ({1, g} : Finset G) ⊆ Finset.univ.filter (fun h : G => h • x = x) := by
          intro h hh
          simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl <;> simp [hgx]
        calc 2 = ({1, g} : Finset G).card := (Finset.card_pair hgne.symm).symm
          _ ≤ _ := Finset.card_le_card hsub
      refine ⟨hpos, ⟨_, hst.symm⟩, ?_⟩
      calc 2 * (orbFinset x).card
          = (orbFinset x).card * 2 := mul_comm _ _
        _ ≤ (orbFinset x).card * (Finset.univ.filter (fun g : G => g • x = x)).card :=
            Nat.mul_le_mul_left _ hstab2
        _ = N := hst
    have hKlein : 2 * (N - 1) = ∑ O ∈ Orbs, (N - O.card) := by
      rw [hdouble, hsum_orbs]
    set r := Orbs.card
    have hsum_le : ∑ O ∈ Orbs, (N - O.card) ≤ r * (N - 1) := by
      calc ∑ O ∈ Orbs, (N - O.card) ≤ ∑ _O ∈ Orbs, (N - 1) := by
            refine Finset.sum_le_sum fun O hO => ?_
            have := (hO_props O hO).1; omega
        _ = r * (N - 1) := by simp [r]
    have hsum_ge : r * N ≤ 2 * ∑ O ∈ Orbs, (N - O.card) := by
      calc r * N = ∑ _O ∈ Orbs, N := by simp [r]
        _ ≤ ∑ O ∈ Orbs, (2 * (N - O.card)) := by
            refine Finset.sum_le_sum fun O hO => ?_
            have := (hO_props O hO).2.2; omega
        _ = 2 * ∑ O ∈ Orbs, (N - O.card) := (Finset.mul_sum _ _ _).symm
    have hr_bounds : r = 2 ∨ r = 3 := by
      have hge2 : 2 ≤ r := by
        by_contra hlt
        have hrle : r ≤ 1 := by omega
        have : 2 * (N - 1) ≤ 1 * (N - 1) := by
          calc 2 * (N - 1) = ∑ O ∈ Orbs, (N - O.card) := hKlein
            _ ≤ r * (N - 1) := hsum_le
            _ ≤ 1 * (N - 1) := Nat.mul_le_mul_right _ hrle
        omega
      have hle3 : r ≤ 3 := by
        by_contra hgt
        have hrge : 4 ≤ r := by omega
        have h1 : 4 * N ≤ 2 * (2 * (N - 1)) := by
          calc 4 * N ≤ r * N := Nat.mul_le_mul_right _ hrge
            _ ≤ 2 * ∑ O ∈ Orbs, (N - O.card) := hsum_ge
            _ = 2 * (2 * (N - 1)) := by rw [hKlein]
        omega
      omega
    have hfix_two_contra : ∀ x1 x2 : Option (QuadExt p d), x1 ≠ x2 →
        aG • x1 = x1 → aG • x2 = x2 → bG • x1 = x1 → bG • x2 = x2 → False := by
      intro x1 x2 hne ha1 ha2 hb1 hb2
      have hcomm := sl2_comm_of_fix_two (embSL A) (embSL B) hne ha1 ha2 hb1 hb2
      have hAB : A * B = B * A := by
        apply Subtype.ext; apply Matrix.ext; intro i j
        have hcomm' : embSL (A * B) = embSL (B * A) := by rw [map_mul, map_mul, hcomm]
        have e := congrFun (congrFun (congrArg Subtype.val hcomm') i) j
        exact congrArg QuadExt.re e
      exact hnoncomm (by rw [← map_mul, hAB, map_mul])
    rcases hr_bounds with hr2 | hr3
    · rcases Finset.card_eq_two.mp hr2 with ⟨O1, O2, hO12, hOrbs_eq⟩
      have hO1 : O1 ∈ Orbs := by rw [hOrbs_eq]; simp
      have hO2 : O2 ∈ Orbs := by rw [hOrbs_eq]; simp
      have hK2 : 2 * (N - 1) = (N - O1.card) + (N - O2.card) := by
        rw [hKlein, hOrbs_eq, Finset.sum_pair hO12]
      have hp1 := hO_props O1 hO1
      have hp2' := hO_props O2 hO2
      have hc1 : O1.card = 1 := by omega
      have hc2 : O2.card = 1 := by omega
      rcases Finset.card_eq_one.mp hc1 with ⟨x1, hx1eq⟩
      rcases Finset.card_eq_one.mp hc2 with ⟨x2, hx2eq⟩
      have hx12 : x1 ≠ x2 := fun h => hO12 (by rw [hx1eq, hx2eq, h])
      have hfixO : ∀ (O : Finset (Option (QuadExt p d))) (x : Option (QuadExt p d)),
          O ∈ Orbs → O = {x} → ∀ g : G, g • x = x := by
        intro O x hO hOx g
        rcases Finset.mem_image.mp hO with ⟨y, _, rfl⟩
        have hxmem : x ∈ orbFinset y := by rw [hOx]; simp
        have hgx : g • x ∈ orbFinset y := by
          rw [← horb_eq y x hxmem]; exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
        rw [hOx, Finset.mem_singleton] at hgx
        exact hgx
      exact hfix_two_contra x1 x2 hx12
        (hfixO O1 x1 hO1 hx1eq aG) (hfixO O2 x2 hO2 hx2eq aG)
        (hfixO O1 x1 hO1 hx1eq bG) (hfixO O2 x2 hO2 hx2eq bG)
    · rcases Finset.card_eq_three.mp hr3 with ⟨O1, O2, O3, h12, h13, h23, hOrbs_eq⟩
      have hO1 : O1 ∈ Orbs := by rw [hOrbs_eq]; simp
      have hO2 : O2 ∈ Orbs := by rw [hOrbs_eq]; simp
      have hO3 : O3 ∈ Orbs := by rw [hOrbs_eq]; simp
      have hK3 : 2 * (N - 1) = (N - O1.card) + (N - O2.card) + (N - O3.card) := by
        rw [hKlein, hOrbs_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
      have hp1 := hO_props O1 hO1
      have hp2' := hO_props O2 hO2
      have hp3' := hO_props O3 hO3
      have hsum3 : O1.card + O2.card + O3.card = N + 2 := by omega
      rcases hp1.2.1 with ⟨n1, hn1⟩
      rcases hp2'.2.1 with ⟨n2, hn2⟩
      rcases hp3'.2.1 with ⟨n3, hn3⟩
      have hn1_ge : 2 ≤ n1 := by nlinarith
      have hn2_ge : 2 ≤ n2 := by nlinarith
      have hn3_ge : 2 ≤ n3 := by nlinarith
      by_cases hcard2 : O1.card = 2 ∨ O2.card = 2 ∨ O3.card = 2
      · have h2contra : ∀ O ∈ Orbs, O.card = 2 → False := by
          intro O hO hOc
          rcases Finset.card_eq_two.mp hOc with ⟨x1, x2, hx12, hOeq⟩
          rcases Finset.mem_image.mp hO with ⟨y, _, rfl⟩
          have hpres : ∀ (g : G) (x : Option (QuadExt p d)), x ∈ orbFinset y → g • x ∈ orbFinset y := by
            intro g x hx
            rw [← horb_eq y x hx]
            exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
          have hsq_fix : ∀ g : G, g ^ 5 = 1 → g • x1 = x1 ∧ g • x2 = x2 := by
            intro g hg5
            have h1mem : x1 ∈ orbFinset y := by rw [hOeq]; simp
            have h2mem : x2 ∈ orbFinset y := by rw [hOeq]; simp
            have hgx1 : g • x1 = x1 ∨ g • x1 = x2 := by
              have := hpres g x1 h1mem; rw [hOeq, Finset.mem_insert, Finset.mem_singleton] at this
              exact this
            have hgx2 : g • x2 = x1 ∨ g • x2 = x2 := by
              have := hpres g x2 h2mem; rw [hOeq, Finset.mem_insert, Finset.mem_singleton] at this
              exact this
            have hne_img : g • x1 ≠ g • x2 := fun h => hx12 (by
              have := congrArg (fun z => g⁻¹ • z) h; simpa using this)
            rcases hgx1 with h11 | h12'
            · refine ⟨h11, hgx2.resolve_left (fun h21 => hne_img (h11.trans h21.symm))⟩
            · exfalso
              have h21 : g • x2 = x1 := hgx2.resolve_right (fun h22 => hne_img (h12'.trans h22.symm))
              have h2f : (g ^ 2) • x1 = x1 := by rw [sq, mul_smul, h12', h21]
              have h5f : (g ^ 5) • x1 = x2 := by
                have h5 : g ^ 5 = g * (g ^ 2) * (g ^ 2) := by group
                rw [h5, mul_smul, mul_smul, h2f, h2f, h12']
              rw [hg5, one_smul] at h5f
              exact hx12 h5f
          exact hfix_two_contra x1 x2 hx12
            (hsq_fix aG haG5).1 (hsq_fix aG haG5).2 (hsq_fix bG hbG5).1 (hsq_fix bG hbG5).2
        rcases hcard2 with h | h | h
        · exact h2contra O1 hO1 h
        · exact h2contra O2 hO2 h
        · exact h2contra O3 hO3 h
      · push Not at hcard2
        obtain ⟨hn1_235, hn2_235, hn3_235⟩ :=
          klein_three_orbits h5dvdN hsum3 hn1 hn2 hn3 hn1_ge hn2_ge hn3_ge
            hcard2.1 hcard2.2.1 hcard2.2.2
        have hstab_in_235 : ∀ x ∈ Pfix,
            (Finset.univ.filter (fun g : G => g • x = x)).card ∈ ({2, 3, 5} : Set ℕ) := by
          intro x hx
          have hO : orbFinset x ∈ Orbs := Finset.mem_image.mpr ⟨x, hx, rfl⟩
          rw [hOrbs_eq] at hO
          simp only [Finset.mem_insert, Finset.mem_singleton] at hO
          have hst := horb_stab x
          have hpos : 0 < (orbFinset x).card := Finset.card_pos.mpr ⟨x, horb_mem x⟩
          have hEq : ∀ O n, orbFinset x = O → N = O.card * n →
              (Finset.univ.filter (fun g : G => g • x = x)).card = n := by
            intro O n hOx hOn
            rw [hOx] at hst hpos
            exact mul_left_cancel₀ (Nat.ne_of_gt hpos) (hst.trans hOn)
          rcases hO with h | h | h
          · rw [hEq O1 n1 h hn1]; exact hn1_235
          · rw [hEq O2 n2 h hn2]; exact hn2_235
          · rw [hEq O3 n3 h hn3]; exact hn3_235
        set M0 := A * B⁻¹
        have hM0_in_H : M0 ∈ H := H.mul_mem hAH (H.inv_mem hBH)
        let g0 : G := ⟨toPSL 2 (ZMod p) M0, ⟨M0, hM0_in_H, rfl⟩⟩
        have hg0_ne : g0 ≠ 1 := by
          intro h1
          have hAB : toPSL 2 (ZMod p) A = toPSL 2 (ZMod p) B := by
            have h0 : toPSL 2 (ZMod p) M0 = 1 := congrArg Subtype.val h1
            rw [map_mul, map_inv] at h0
            exact eq_of_mul_inv_eq_one h0
          exact hnoncomm (by rw [hAB])
        have hM0_ns : M0.1 ≠ 1 ∧ M0.1 ≠ -1 := by
          constructor <;> intro h1 <;> apply hg0_ne <;> apply Subtype.ext
          · change toPSL 2 (ZMod p) M0 = 1
            have : M0 = 1 := Subtype.ext h1; rw [this, map_one]
          · change toPSL 2 (ZMod p) M0 = 1
            have : M0 = negSL2 1 := Subtype.ext h1
            rw [this]; exact (sl2_toPSL_eq_iff (negSL2 1) 1).mpr (Or.inr rfl)
        have hex_fix : ∃ x0 : Option (QuadExt p d), g0 • x0 = x0 := by
          have hpos : 0 < (Finset.univ.filter (fun x : Option (QuadExt p d) => g0 • x = x)).card := by
            rw [hfix2 g0 hg0_ne]; omega
          obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hpos
          exact ⟨x0, (Finset.mem_filter.mp hx0).2⟩
        rcases hex_fix with ⟨x0, hx0⟩
        have hx0P : x0 ∈ Pfix := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g0, hg0_ne, hx0⟩
        have hst235 := hstab_in_235 x0 hx0P
        let stab0 : Subgroup G := MulAction.stabilizer G x0
        have : Fintype stab0 := Fintype.ofFinite stab0
        have hst_card : Fintype.card stab0 =
            (Finset.univ.filter (fun g : G => g • x0 = x0)).card := by
          rw [Fintype.card_subtype]; rfl
        have hg0_pow : g0 ^ (Fintype.card stab0) = 1 := by
          have : (⟨g0, hx0⟩ : stab0) ^ Fintype.card stab0 = 1 := pow_card_eq_one
          exact congrArg Subtype.val this
        rw [hst_card] at hg0_pow
        have hM0_ord : (M0 ^ 2 = 1 ∨ M0 ^ 2 = negSL2 1) ∨ (M0 ^ 3 = 1 ∨ M0 ^ 3 = negSL2 1) ∨
            (M0 ^ 5 = 1 ∨ M0 ^ 5 = negSL2 1) := by
          have hconv : ∀ k : ℕ, g0 ^ k = 1 → M0 ^ k = 1 ∨ M0 ^ k = negSL2 1 := by
            intro k hk
            have h1 : toPSL 2 (ZMod p) (M0 ^ k) = toPSL 2 (ZMod p) 1 := by
              rw [map_pow, map_one]; exact congrArg Subtype.val hk
            exact (sl2_toPSL_eq_iff (M0 ^ k) 1).mp h1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hst235
          rcases hst235 with h2 | h3 | h5
          · left; exact hconv 2 (by rw [h2] at hg0_pow; exact hg0_pow)
          · right; left; exact hconv 3 (by rw [h3] at hg0_pow; exact hg0_pow)
          · right; right; exact hconv 5 (by rw [h5] at hg0_pow; exact hg0_pow)
        have htr_contra := sl2_trace_of_pow_pm_one M0 hM0_ns hM0_ord
        rcases htr_contra with h | h | h | h | h
        · exact htr.1 h
        · exact htr.2.1 h
        · exact htr.2.2.1 h
        · exact htr.2.2.2.1 h
        · exact htr.2.2.2.2 h

end QuadExtKlein

end Handlebody081.TQFT

end
