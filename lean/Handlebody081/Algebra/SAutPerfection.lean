/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Handlebody081.Defs.ExternalHypotheses
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Perfection of `SAut(F_g)` and Handlebody Groups (`g ≥ 3`)

Proves:
- Unconditional perfection of `SAut(F_g)` for all `g ≥ 3` (`sautFg_perfect`);
- Lemma 2.1 (`lem_2_1_perfection_proved`);
- Corollary 2.2 (`cor_2_2_soluble_reduction_proved`);
- Theorem 1.1 (`thm_1_1_perfection_proved`).
-/

@[expose] public section

namespace Handlebody081.Algebra

open Handlebody081

section SAutFgPerfection

/-- Explicit right Nielsen transvection `R_{ij}` on `FreeGroup (Fin g)`. -/
def mkRightTransvection {g : ℕ} (i j : Fin g) (hij : i ≠ j) : MulAut (FreeGroup (Fin g)) where
  toFun := FreeGroup.lift fun k => if k = i then FreeGroup.of i * FreeGroup.of j else FreeGroup.of k
  invFun := FreeGroup.lift fun k =>
    if k = i then FreeGroup.of i * (FreeGroup.of j)⁻¹ else FreeGroup.of k
  left_inv x := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of k =>
      by_cases hk : k = i
      · subst hk; simp [hij.symm]
      · simp [hk]
    | inv_of k ih =>
      simp only [map_inv] at ih ⊢
      rw [ih]
    | mul x y ihx ihy =>
      simp only [map_mul] at ihx ihy ⊢
      rw [ihx, ihy]
  right_inv x := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of k =>
      by_cases hk : k = i
      · subst hk; simp [hij.symm]
      · simp [hk]
    | inv_of k ih =>
      simp only [map_inv] at ih ⊢
      rw [ih]
    | mul x y ihx ihy =>
      simp only [map_mul] at ihx ihy ⊢
      rw [ihx, ihy]
  map_mul' _ _ := map_mul _ _ _

/-- Explicit left Nielsen transvection `L_{ij}` on `FreeGroup (Fin g)`. -/
def mkLeftTransvection {g : ℕ} (i j : Fin g) (hij : i ≠ j) : MulAut (FreeGroup (Fin g)) where
  toFun := FreeGroup.lift fun k => if k = i then FreeGroup.of j * FreeGroup.of i else FreeGroup.of k
  invFun := FreeGroup.lift fun k =>
    if k = i then (FreeGroup.of j)⁻¹ * FreeGroup.of i else FreeGroup.of k
  left_inv x := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of k =>
      by_cases hk : k = i
      · subst hk; simp [hij.symm]
      · simp [hk]
    | inv_of k ih =>
      simp only [map_inv] at ih ⊢
      rw [ih]
    | mul x y ihx ihy =>
      simp only [map_mul] at ihx ihy ⊢
      rw [ihx, ihy]
  right_inv x := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of k =>
      by_cases hk : k = i
      · subst hk; simp [hij.symm]
      · simp [hk]
    | inv_of k ih =>
      simp only [map_inv] at ih ⊢
      rw [ih]
    | mul x y ihx ihy =>
      simp only [map_mul] at ihx ihy ⊢
      rw [ihx, ihy]
  map_mul' _ _ := map_mul _ _ _

/-- Explicit double inversion `σ_i σ_j` on `FreeGroup (Fin g)`. -/
def mkDoubleInversion {g : ℕ} (i j : Fin g) : MulAut (FreeGroup (Fin g)) where
  toFun := FreeGroup.lift fun k => if k = i ∨ k = j then (FreeGroup.of k)⁻¹ else FreeGroup.of k
  invFun := FreeGroup.lift fun k => if k = i ∨ k = j then (FreeGroup.of k)⁻¹ else FreeGroup.of k
  left_inv x := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of k =>
      by_cases hk : k = i ∨ k = j
      · simp [hk]
      · simp [hk]
    | inv_of k ih =>
      simp only [map_inv] at ih ⊢
      rw [ih]
    | mul x y ihx ihy =>
      simp only [map_mul] at ihx ihy ⊢
      rw [ihx, ihy]
  right_inv x := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of k =>
      by_cases hk : k = i ∨ k = j
      · simp [hk]
      · simp [hk]
    | inv_of k ih =>
      simp only [map_inv] at ih ⊢
      rw [ih]
    | mul x y ihx ihy =>
      simp only [map_mul] at ihx ihy ⊢
      rw [ihx, ihy]
  map_mul' _ _ := map_mul _ _ _

lemma mkRightTransvection_spec {g : ℕ} (i j : Fin g) (hij : i ≠ j) :
    IsRightTransvection i j (mkRightTransvection i j hij) := by
  refine ⟨hij, ?_, ?_⟩
  · simp [mkRightTransvection]
  · intro k hk; simp [mkRightTransvection, hk]

lemma mkLeftTransvection_spec {g : ℕ} (i j : Fin g) (hij : i ≠ j) :
    IsLeftTransvection i j (mkLeftTransvection i j hij) := by
  refine ⟨hij, ?_, ?_⟩
  · simp [mkLeftTransvection]
  · intro k hk; simp [mkLeftTransvection, hk]

lemma mkDoubleInversion_spec {g : ℕ} (i j : Fin g) (hij : i ≠ j) :
    IsDoubleInversion i j (mkDoubleInversion i j) := by
  refine ⟨hij, ?_, ?_, ?_⟩
  · simp [mkDoubleInversion]
  · simp [mkDoubleInversion]
  · intro k hki hkj; simp [mkDoubleInversion, hki, hkj]

lemma mulAut_freeGroup_ext {g : ℕ} {f₁ f₂ : MulAut (FreeGroup (Fin g))}
    (h : ∀ k : Fin g, f₁ (FreeGroup.of k) = f₂ (FreeGroup.of k)) : f₁ = f₂ := by
  ext x
  induction x using FreeGroup.induction_on with
  | one => simp
  | of k => exact h k
  | inv_of k ih => simp [ih]
  | mul x y ihx ihy => simp [ihx, ihy]

lemma eq_mkRightTransvection {g : ℕ} {i j : Fin g} {f : MulAut (FreeGroup (Fin g))}
    (hf : IsRightTransvection i j f) : f = mkRightTransvection i j hf.1 := by
  apply mulAut_freeGroup_ext
  intro k
  by_cases hk : k = i
  · subst hk; simp [hf.2.1, mkRightTransvection]
  · simp [hf.2.2 k hk, mkRightTransvection, hk]

lemma eq_mkLeftTransvection {g : ℕ} {i j : Fin g} {f : MulAut (FreeGroup (Fin g))}
    (hf : IsLeftTransvection i j f) : f = mkLeftTransvection i j hf.1 := by
  apply mulAut_freeGroup_ext
  intro k
  by_cases hk : k = i
  · subst hk; simp [hf.2.1, mkLeftTransvection]
  · simp [hf.2.2 k hk, mkLeftTransvection, hk]

lemma eq_mkDoubleInversion {g : ℕ} {i j : Fin g} {f : MulAut (FreeGroup (Fin g))}
    (hf : IsDoubleInversion i j f) : f = mkDoubleInversion i j := by
  apply mulAut_freeGroup_ext
  intro k
  by_cases hki : k = i
  · subst hki; simp [hf.2.1, mkDoubleInversion]
  · by_cases hkj : k = j
    · subst hkj; simp [hf.2.2.1, mkDoubleInversion]
    · simp [hf.2.2.2 k hki hkj, mkDoubleInversion, hki, hkj]

lemma mkRightTransvection_mem_SAut {g : ℕ} (i j : Fin g) (hij : i ≠ j) :
    mkRightTransvection i j hij ∈ SAutFg g :=
  Subgroup.subset_closure (Or.inl ⟨i, j, mkRightTransvection_spec i j hij⟩)

lemma mkLeftTransvection_mem_SAut {g : ℕ} (i j : Fin g) (hij : i ≠ j) :
    mkLeftTransvection i j hij ∈ SAutFg g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨i, j, mkLeftTransvection_spec i j hij⟩))

lemma mkDoubleInversion_mem_SAut {g : ℕ} (i j : Fin g) (hij : i ≠ j) :
    mkDoubleInversion i j ∈ SAutFg g :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨i, j, mkDoubleInversion_spec i j hij⟩))

lemma exists_third_fin {g : ℕ} (hg : 3 ≤ g) (i j : Fin g) :
    ∃ k : Fin g, k ≠ i ∧ k ≠ j := by
  have hcard : 2 < Fintype.card (Fin g) := by simp; omega
  have hsub : ({i, j} : Finset (Fin g)).card ≤ 2 := Finset.card_le_two
  have hlt : ({i, j} : Finset (Fin g)).card < (Finset.univ : Finset (Fin g)).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

lemma rightTransvection_comm_identity {g : ℕ} {i j k : Fin g}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    mkRightTransvection i j hij =
      (mkRightTransvection k j hkj)⁻¹ * (mkRightTransvection i k hik)⁻¹ *
      mkRightTransvection k j hkj * mkRightTransvection i k hik := by
  apply mulAut_freeGroup_ext
  intro m
  simp only [MulAut.mul_apply]
  change (mkRightTransvection i j hij) (FreeGroup.of m) =
    (mkRightTransvection k j hkj).symm ((mkRightTransvection i k hik).symm
      ((mkRightTransvection k j hkj) ((mkRightTransvection i k hik) (FreeGroup.of m))))
  by_cases hmi : m = i
  · subst hmi
    simp [mkRightTransvection, hij.symm, hik, hik.symm, hkj.symm]
  · by_cases hmk : m = k
    · subst hmk
      simp [mkRightTransvection, hij.symm, hik.symm, hkj.symm]
    · simp [mkRightTransvection, hmi, hmk]

lemma leftTransvection_comm_identity {g : ℕ} {i j k : Fin g}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    mkLeftTransvection i j hij =
      (mkLeftTransvection k j hkj)⁻¹ * (mkLeftTransvection i k hik)⁻¹ *
      mkLeftTransvection k j hkj * mkLeftTransvection i k hik := by
  apply mulAut_freeGroup_ext
  intro m
  simp only [MulAut.mul_apply]
  change (mkLeftTransvection i j hij) (FreeGroup.of m) =
    (mkLeftTransvection k j hkj).symm ((mkLeftTransvection i k hik).symm
      ((mkLeftTransvection k j hkj) ((mkLeftTransvection i k hik) (FreeGroup.of m))))
  by_cases hmi : m = i
  · subst hmi
    simp [mkLeftTransvection, hij.symm, hik, hik.symm, hkj.symm]
  · by_cases hmk : m = k
    · subst hmk
      simp [mkLeftTransvection, hij.symm, hik.symm, hkj.symm]
    · simp [mkLeftTransvection, hmi, hmk]

lemma doubleInversion_sq_identity {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    let U := (mkLeftTransvection j i hij.symm)⁻¹ * mkRightTransvection i j hij *
      (mkRightTransvection j i hij.symm)⁻¹
    mkDoubleInversion i j = U * U := by
  intro U
  have hUi : U (FreeGroup.of i) = FreeGroup.of j := by
    simp only [U, MulAut.mul_apply]
    change (mkLeftTransvection j i hij.symm).symm
      ((mkRightTransvection i j hij) ((mkRightTransvection j i hij.symm).symm (FreeGroup.of i))) = _
    simp [mkLeftTransvection, mkRightTransvection, hij]
  have hUj : U (FreeGroup.of j) = (FreeGroup.of i)⁻¹ := by
    simp only [U, MulAut.mul_apply]
    change (mkLeftTransvection j i hij.symm).symm
      ((mkRightTransvection i j hij) ((mkRightTransvection j i hij.symm).symm (FreeGroup.of j))) = _
    simp [mkLeftTransvection, mkRightTransvection, hij, hij.symm]
  have hUm : ∀ m : Fin g, m ≠ i → m ≠ j → U (FreeGroup.of m) = FreeGroup.of m := by
    intro m hmi hmj
    simp only [U, MulAut.mul_apply]
    change (mkLeftTransvection j i hij.symm).symm
      ((mkRightTransvection i j hij) ((mkRightTransvection j i hij.symm).symm (FreeGroup.of m))) = _
    simp [mkLeftTransvection, mkRightTransvection, hmi, hmj]
  apply mulAut_freeGroup_ext
  intro m
  simp only [MulAut.mul_apply]
  by_cases hmi : m = i
  · subst hmi; rw [hUi, hUj]; simp [mkDoubleInversion]
  · by_cases hmj : m = j
    · subst hmj; rw [hUj, map_inv, hUi]; simp [mkDoubleInversion]
    · rw [hUm m hmi hmj, hUm m hmi hmj]; simp [mkDoubleInversion, hmi, hmj]

/-- Helper: `a * b * a⁻¹ * b⁻¹ ∈ commutator G` for any `a b : G`. -/
lemma comm_mem_commutator {G : Type*} [Group G] (a b : G) :
    a * b * a⁻¹ * b⁻¹ ∈ commutator G := by
  have h1 := Subgroup.commutator_mem_commutator (G := G) (H₁ := ⊤) (H₂ := ⊤)
    (Subgroup.mem_top a) (Subgroup.mem_top b)
  simpa [commutator, commutatorElement_def] using h1

/-- **Unconditional Perfection of `SAut(F_g)` (`Lemma 2.1(4)`):** for all `g ≥ 3`,
`commutator (SAutFg g) = ⊤`. -/
theorem sautFg_perfect (g : ℕ) (hg : 3 ≤ g) : commutator (SAutFg g) = ⊤ := by
  rw [eq_top_iff]
  intro ⟨x, hx⟩ _
  have hR : ∀ (i j : Fin g) (hij : i ≠ j),
      (⟨mkRightTransvection i j hij, mkRightTransvection_mem_SAut i j hij⟩ : SAutFg g) ∈
        commutator (SAutFg g) := by
    intro i j hij
    obtain ⟨k, hki, hkj⟩ := exists_third_fin hg i j
    let a : SAutFg g := ⟨(mkRightTransvection k j hkj)⁻¹,
      Subgroup.inv_mem _ (mkRightTransvection_mem_SAut k j hkj)⟩
    let b : SAutFg g := ⟨(mkRightTransvection i k hki.symm)⁻¹,
      Subgroup.inv_mem _ (mkRightTransvection_mem_SAut i k hki.symm)⟩
    have hmem := comm_mem_commutator a b
    have heq : (⟨mkRightTransvection i j hij, mkRightTransvection_mem_SAut i j hij⟩ : SAutFg g) =
        a * b * a⁻¹ * b⁻¹ := by
      apply Subtype.ext
      simpa [a, b, inv_inv] using rightTransvection_comm_identity hij hki.symm hkj
    rw [heq]; exact hmem
  have hL : ∀ (i j : Fin g) (hij : i ≠ j),
      (⟨mkLeftTransvection i j hij, mkLeftTransvection_mem_SAut i j hij⟩ : SAutFg g) ∈
        commutator (SAutFg g) := by
    intro i j hij
    obtain ⟨k, hki, hkj⟩ := exists_third_fin hg i j
    let a : SAutFg g := ⟨(mkLeftTransvection k j hkj)⁻¹,
      Subgroup.inv_mem _ (mkLeftTransvection_mem_SAut k j hkj)⟩
    let b : SAutFg g := ⟨(mkLeftTransvection i k hki.symm)⁻¹,
      Subgroup.inv_mem _ (mkLeftTransvection_mem_SAut i k hki.symm)⟩
    have hmem := comm_mem_commutator a b
    have heq : (⟨mkLeftTransvection i j hij, mkLeftTransvection_mem_SAut i j hij⟩ : SAutFg g) =
        a * b * a⁻¹ * b⁻¹ := by
      apply Subtype.ext
      simpa [a, b, inv_inv] using leftTransvection_comm_identity hij hki.symm hkj
    rw [heq]; exact hmem
  have hD : ∀ (i j : Fin g) (hij : i ≠ j),
      (⟨mkDoubleInversion i j, mkDoubleInversion_mem_SAut i j hij⟩ : SAutFg g) ∈
        commutator (SAutFg g) := by
    intro i j hij
    let u1 : SAutFg g := ⟨(mkLeftTransvection j i hij.symm)⁻¹,
      Subgroup.inv_mem _ (mkLeftTransvection_mem_SAut j i hij.symm)⟩
    let u2 : SAutFg g := ⟨mkRightTransvection i j hij, mkRightTransvection_mem_SAut i j hij⟩
    let u3 : SAutFg g := ⟨(mkRightTransvection j i hij.symm)⁻¹,
      Subgroup.inv_mem _ (mkRightTransvection_mem_SAut j i hij.symm)⟩
    have hu1 : u1 ∈ commutator (SAutFg g) := by
      have : u1 = (⟨mkLeftTransvection j i hij.symm,
          mkLeftTransvection_mem_SAut j i hij.symm⟩ : SAutFg g)⁻¹ := Subtype.ext rfl
      rw [this]; exact Subgroup.inv_mem _ (hL j i hij.symm)
    have hu2 : u2 ∈ commutator (SAutFg g) := hR i j hij
    have hu3 : u3 ∈ commutator (SAutFg g) := by
      have : u3 = (⟨mkRightTransvection j i hij.symm,
          mkRightTransvection_mem_SAut j i hij.symm⟩ : SAutFg g)⁻¹ := Subtype.ext rfl
      rw [this]; exact Subgroup.inv_mem _ (hR j i hij.symm)
    have hU : u1 * u2 * u3 ∈ commutator (SAutFg g) :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ hu1 hu2) hu3
    have heq : (⟨mkDoubleInversion i j, mkDoubleInversion_mem_SAut i j hij⟩ : SAutFg g) =
        (u1 * u2 * u3) * (u1 * u2 * u3) := by
      apply Subtype.ext
      simpa [u1, u2, u3] using doubleInversion_sq_identity hij
    rw [heq]; exact Subgroup.mul_mem _ hU hU
  have hsub : SAutFg g ≤ (commutator (SAutFg g)).map (SAutFg g).subtype := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    intro f hf
    rcases hf with ⟨i, j, hfR⟩ | ⟨i, j, hfL⟩ | ⟨i, j, hfD⟩
    · refine ⟨⟨f, Subgroup.subset_closure (Or.inl ⟨i, j, hfR⟩)⟩, ?_, rfl⟩
      have heq : (⟨f, Subgroup.subset_closure (Or.inl ⟨i, j, hfR⟩)⟩ : SAutFg g) =
          ⟨mkRightTransvection i j hfR.1, mkRightTransvection_mem_SAut i j hfR.1⟩ :=
        Subtype.ext (eq_mkRightTransvection hfR)
      rw [heq]; exact hR i j hfR.1
    · refine ⟨⟨f, Subgroup.subset_closure (Or.inr (Or.inl ⟨i, j, hfL⟩))⟩, ?_, rfl⟩
      have heq : (⟨f, Subgroup.subset_closure (Or.inr (Or.inl ⟨i, j, hfL⟩))⟩ : SAutFg g) =
          ⟨mkLeftTransvection i j hfL.1, mkLeftTransvection_mem_SAut i j hfL.1⟩ :=
        Subtype.ext (eq_mkLeftTransvection hfL)
      rw [heq]; exact hL i j hfL.1
    · refine ⟨⟨f, Subgroup.subset_closure (Or.inr (Or.inr ⟨i, j, hfD⟩))⟩, ?_, rfl⟩
      have heq : (⟨f, Subgroup.subset_closure (Or.inr (Or.inr ⟨i, j, hfD⟩))⟩ : SAutFg g) =
          ⟨mkDoubleInversion i j, mkDoubleInversion_mem_SAut i j hfD.1⟩ :=
        Subtype.ext (eq_mkDoubleInversion hfD)
      rw [heq]; exact hD i j hfD.1
  obtain ⟨y, hy, hyx⟩ := hsub hx
  have : y = ⟨x, hx⟩ := Subtype.ext hyx
  rwa [← this]

end SAutFgPerfection

section HandlebodyPerfection

/-- Direct clean lemma that `f '' commutator G ⊆ commutator H`. -/
lemma map_commutator_le {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (commutator G).map f ≤ commutator H := by
  rw [commutator, commutator, Subgroup.map_commutator]
  exact Subgroup.commutator_mono le_top le_top

lemma perfect_of_surj {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hG : commutator G = ⊤) :
    commutator H = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ commutator G := by rw [hG]; trivial
  exact map_commutator_le f ⟨x, hx, rfl⟩

/-- Any homomorphism from a perfect group into an abelian group is trivial. -/
lemma hom_eq_one_of_perfect_abelian {G A : Type*} [Group G] [Group A]
    (hG : commutator G = ⊤) (hA : IsAbelianGroup A) (f : G →* A) (x : G) :
    f x = 1 := by
  have hcomm : commutator A = ⊥ := by
    rw [eq_bot_iff, commutator, Subgroup.commutator_le]
    intro a _ b _
    simp [commutatorElement_def, hA a b]
  have hx : x ∈ commutator G := by rw [hG]; trivial
  have hfx : f x ∈ commutator A := map_commutator_le f ⟨x, hx, rfl⟩
  rw [hcomm] at hfx
  exact hfx

/-- A group that is both perfect and solvable is trivial. -/
lemma eq_one_of_perfect_solvable {G : Type*} [Group G]
    (hperf : commutator G = ⊤) (hsolv : Group.IsSolvable G) (x : G) : x = 1 := by
  have hder : ∀ n : ℕ, derivedSeries G n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [derivedSeries_succ, ih]
      exact hperf
  obtain ⟨n, hn⟩ := hsolv.solvable
  have htop : (⊤ : Subgroup G) = ⊥ := (hder n).symm.trans hn
  have hx : x ∈ (⊥ : Subgroup G) := by rw [← htop]; trivial
  exact hx

/-- Helper: `detPM : H.ModPM →* ZMod 2 × ZMod 2` recording `(det, orientation)`. -/
def detPMHom {g : ℕ} {b : Bool} (H : HandlebodyDatum g b) :
    H.ModPM →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun p := (H.detHom p.left, p.right)
  map_one' := by simp
  map_mul' a b := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, Prod.mk_mul_mk]
    congr 1
    have har : a.right = 1 ∨ a.right = Multiplicative.ofAdd (1 : ZMod 2) := by
      have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases h2 (Multiplicative.toAdd a.right) with h0 | h1
      · left; exact Multiplicative.toAdd.injective (by simpa using h0)
      · right; exact Multiplicative.toAdd.injective (by simpa using h1)
    rcases har with h0 | h1
    · rw [h0, map_one]; rfl
    · rw [h1, H.refl_preserves_det]

lemma detPMHom_eq_one_iff {g : ℕ} {b : Bool} (H : HandlebodyDatum g b) (p : H.ModPM) :
    detPMHom H p = 1 ↔ p.right = 1 ∧ p.left ∈ H.detHom.ker := by
  simp [detPMHom, Prod.ext_iff, MonoidHom.mem_ker, and_comm]

/-- **Lemma 2.1 proved** (`HandlebodyDatum g b`, `g ≥ 3`). -/
theorem lem_2_1_perfection_proved (g : ℕ) (hg : 3 ≤ g) (b : Bool) (H : HandlebodyDatum g b) :
    commutator (SAutFg g) = ⊤ ∧
    (let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩;
      H.twist (H.cutDisk i0) ∈ commutator H.K ∧
      H.Tw.subgroupOf H.detHom.ker =
        Subgroup.normalClosure ({H.twist (H.cutDisk i0)} : Set H.K) ∧
      H.Tw.subgroupOf H.detHom.ker ≤ commutator H.K) ∧
    commutator H.K = ⊤ ∧
    H.detHom.ker = commutator H.ModPlus ∧
    Nonempty ((H.ModPlus ⧸ H.detHom.ker) ≃* Multiplicative (ZMod 2)) := by
  have : H.Tw.Normal := H.Tw_normal
  have hSAut : commutator (SAutFg g) = ⊤ := sautFg_perfect g hg
  have hSQuot : commutator H.SQuot = ⊤ := perfect_of_surj H.fromSAut H.fromSAut_surj hSAut
  let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
  let D₀ : H.Disk := H.cutDisk i0
  have hT_comm : H.twist D₀ ∈ commutator H.K := by
    let π := Abelianization.of (G := H.K)
    have hconj : ∀ D : H.Disk, π (H.twist D) = π (H.twist D₀) := by
      intro D
      obtain ⟨k, hk⟩ := H.trans_disk D₀ D
      rw [← hk, map_mul, map_mul, map_inv, mul_comm (π k), mul_assoc, mul_inv_cancel, mul_one]
    obtain ⟨a, b', c, d, x, y, z, hlan, _⟩ := H.lantern
    have hq := congrArg π hlan
    simp only [map_mul, hconj] at hq
    have hq1 : π (H.twist D₀) = 1 := by
      have hmul : π (H.twist D₀) * (π (H.twist D₀) * π (H.twist D₀) * π (H.twist D₀)) =
          1 * (π (H.twist D₀) * π (H.twist D₀) * π (H.twist D₀)) := by
        rw [one_mul]
        calc π (H.twist D₀) * (π (H.twist D₀) * π (H.twist D₀) * π (H.twist D₀))
            = π (H.twist D₀) * π (H.twist D₀) * π (H.twist D₀) * π (H.twist D₀) := by
              simp [mul_assoc]
          _ = π (H.twist D₀) * π (H.twist D₀) * π (H.twist D₀) := hq
      exact mul_right_cancel hmul
    rw [← Abelianization.ker_of]
    exact hq1
  have hTw_eq : H.Tw.subgroupOf H.detHom.ker = Subgroup.normalClosure ({H.twist D₀} : Set H.K) := by
    apply le_antisymm (H.Tw_normalGen D₀)
    have : (H.Tw.subgroupOf H.detHom.ker).Normal := Subgroup.normal_subgroupOf
    apply Subgroup.normalClosure_le_normal
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact H.twist_mem_Tw D₀
  have hTw_le_comm : H.Tw.subgroupOf H.detHom.ker ≤ commutator H.K := by
    rw [hTw_eq]
    apply Subgroup.normalClosure_le_normal
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hT_comm
  have hK_perf : commutator H.K = ⊤ := by
    rw [eq_top_iff]
    intro k _
    let π := Abelianization.of (G := H.K)
    have hker : H.psiK.ker ≤ π.ker := by
      rw [H.psiK_ker, Abelianization.ker_of]
      exact hTw_le_comm
    let e := QuotientGroup.quotientKerEquivOfSurjective H.psiK H.psiK_surj
    let f : H.SQuot →* Abelianization H.K :=
      (QuotientGroup.lift H.psiK.ker π hker).comp e.symm.toMonoidHom
    have hf_eq : ∀ z : H.K, f (H.psiK z) = π z := by
      intro z
      simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have h1 : e.symm (H.psiK z) = QuotientGroup.mk z := by
        apply e.injective
        rw [e.apply_symm_apply]
        rfl
      rw [h1]
      rfl
    have hpi_zero : π k = 1 := by
      rw [← hf_eq k]
      exact hom_eq_one_of_perfect_abelian hSQuot (fun u v => mul_comm u v) f (H.psiK k)
    rw [← Abelianization.ker_of]
    exact hpi_zero
  have hK_eq_comm : H.detHom.ker = commutator H.ModPlus := by
    apply le_antisymm
    · intro x hx
      have hx' : (⟨x, hx⟩ : H.K) ∈ commutator H.K := by rw [hK_perf]; trivial
      exact map_commutator_le H.detHom.ker.subtype ⟨⟨x, hx⟩, hx', rfl⟩
    · rw [commutator, Subgroup.commutator_le]
      intro a _ b _
      simp [MonoidHom.mem_ker, commutatorElement_def]
  have hquot : Nonempty ((H.ModPlus ⧸ H.detHom.ker) ≃* Multiplicative (ZMod 2)) :=
    ⟨QuotientGroup.quotientKerEquivOfSurjective H.detHom H.detHom_surj⟩
  exact ⟨hSAut, ⟨hT_comm, hTw_eq, hTw_le_comm⟩, hK_perf, hK_eq_comm, hquot⟩

/-- Existence of a maximal proper normal subgroup in any nontrivial finite group. -/
lemma exists_maximal_proper_normal {N : Type*} [Group N] [Fintype N]
    (hN : ∃ x : N, x ≠ 1) :
    ∃ (M : Subgroup N) (_ : M.Normal), M ≠ ⊤ ∧
      ∀ K : Subgroup N, K.Normal → M ≤ K → K = M ∨ K = ⊤ := by
  classical
  let S : Finset (Subgroup N) :=
    Finset.univ.filter fun M : Subgroup N => M.Normal ∧ M ≠ ⊤
  have hbot : (⊥ : Subgroup N) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨inferInstance, ?_⟩
    intro htop
    obtain ⟨x, hx⟩ := hN
    have : x ∈ (⊥ : Subgroup N) := by rw [htop]; trivial
    exact hx this
  obtain ⟨M, hMS, hMmax⟩ := Finset.exists_max_image S (fun K => Nat.card K) ⟨⊥, hbot⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hMS
  refine ⟨M, hMS.1, hMS.2, ?_⟩
  intro K hKn hMK
  by_cases hKt : K = ⊤
  · exact Or.inr hKt
  · left
    have hKS : K ∈ S := by simp [S, hKn, hKt]
    have hle : Nat.card K ≤ Nat.card M := hMmax K hKS
    have hsub : (M : Set N) ⊆ (K : Set N) := hMK
    have hle' : Fintype.card K ≤ Fintype.card M := by simpa [Nat.card_eq_fintype_card] using hle
    have hset : (M : Set N) = (K : Set N) := Set.eq_of_subset_of_card_le hsub hle'
    exact SetLike.coe_injective hset.symm

/-- Shared reduction engine: given a homomorphism `fK : H.K →* Q` whose image `N = fK.range` is
nontrivial and perfect (in a finite group `Q`), extract a finite non-abelian simple quotient `S`
of `H.K` with `|S| ≤ |Q|`, and if `|S| = |Q|` then `Q ≃* S` and `ker ψ = ker fK`. -/
lemma simple_quotient_of_perfect_image {K Q : Type} [Group K] [Group Q] [Fintype Q]
    (hK_perf : commutator K = ⊤) (fK : K →* Q) (hN_nontriv : ∃ n : fK.range, n ≠ 1) :
    ∃ (S : Type) (_ : Group S) (_ : Fintype S) (_ : IsSimpleGroup S) (ψ : K →* S),
      ¬ IsAbelianGroup S ∧ Function.Surjective ψ ∧
      Fintype.card S ≤ Fintype.card Q ∧
      (Fintype.card S = Fintype.card Q →
        Nonempty (Q ≃* S) ∧ ∀ x : K, ψ x = 1 → fK x = 1) := by
  classical
  let N : Subgroup Q := fK.range
  have hN_perf : commutator N = ⊤ :=
    perfect_of_surj fK.rangeRestrict (MonoidHom.rangeRestrict_surjective _) hK_perf
  obtain ⟨M, hMn, hMne, hMmax⟩ := exists_maximal_proper_normal hN_nontriv
  let _ : M.Normal := hMn
  let S := N ⧸ M
  have : Nontrivial S := by
    obtain ⟨n, hn⟩ : ∃ n : N, n ∉ M := by
      by_contra h
      push Not at h
      apply hMne
      rw [eq_top_iff]
      intro n _; exact h n
    exact ⟨⟨QuotientGroup.mk n, 1, fun h => hn ((QuotientGroup.eq_one_iff n).mp h)⟩⟩
  have hS_simple : IsSimpleGroup S := by
    constructor
    intro L hLn
    let L' := L.comap (QuotientGroup.mk' M)
    have hL'n : L'.Normal := Subgroup.Normal.comap hLn (QuotientGroup.mk' M)
    have hML' : M ≤ L' := by
      intro m hm
      show QuotientGroup.mk' M m ∈ L
      have : QuotientGroup.mk' M m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
      rw [this]; exact L.one_mem
    rcases hMmax L' hL'n hML' with hEq | hTop
    · left
      rw [eq_bot_iff]
      intro s hs
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective s
      have hnL' : n ∈ L' := hs
      rw [hEq] at hnL'
      exact (QuotientGroup.eq_one_iff n).mpr hnL'
    · right
      rw [eq_top_iff]
      intro s _
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective s
      have : n ∈ L' := by rw [hTop]; trivial
      exact this
  let ψ : K →* S := (QuotientGroup.mk' M).comp fK.rangeRestrict
  have hψ_surj : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective M).comp (MonoidHom.rangeRestrict_surjective _)
  have hS_perf : commutator S = ⊤ := perfect_of_surj ψ hψ_surj hK_perf
  have hS_na : ¬ IsAbelianGroup S := by
    intro hSab
    obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne S
    have h1 : s₁ = 1 := hom_eq_one_of_perfect_abelian hS_perf hSab (MonoidHom.id S) s₁
    have h2 : s₂ = 1 := hom_eq_one_of_perfect_abelian hS_perf hSab (MonoidHom.id S) s₂
    exact hne (h1.trans h2.symm)
  have hmul : Fintype.card N = Fintype.card S * Fintype.card M := by
    have h0 := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h0
    exact h0
  have hcard_SN : Fintype.card S ≤ Fintype.card N := by
    have hMpos : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨1⟩
    have hle : Fintype.card S * 1 ≤ Fintype.card S * Fintype.card M :=
      Nat.mul_le_mul_left _ hMpos
    omega
  have hcard_NQ : Fintype.card N ≤ Fintype.card Q := by
    simpa using (Fintype.card_subtype_le (fun q : Q => q ∈ N))
  refine ⟨S, inferInstance, inferInstance, hS_simple, ψ, hS_na, hψ_surj,
    le_trans hcard_SN hcard_NQ, ?_⟩
  intro hcard_eq
  have hcard_NQ_eq : Fintype.card N = Fintype.card Q := by omega
  have hcard_SN_eq : Fintype.card S = Fintype.card N := by omega
  have hN_top : N = ⊤ := by
    rw [eq_top_iff]
    intro q _
    have hbij : Function.Bijective (Subtype.val : N → Q) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard_NQ_eq⟩
    obtain ⟨⟨n, hn⟩, hnq⟩ := hbij.2 q
    exact hnq ▸ hn
  have hM_bot : M = ⊥ := by
    have hSpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨1⟩
    have hM1 : Fintype.card M = 1 := by
      have : Fintype.card S * Fintype.card M = Fintype.card S * 1 := by
        rw [mul_one, ← hmul, hcard_SN_eq]
      exact Nat.eq_of_mul_eq_mul_left hSpos this
    rw [eq_bot_iff]
    intro m hm
    have : (⟨m, hm⟩ : M) = 1 := Fintype.card_le_one_iff.mp (le_of_eq hM1) ⟨m, hm⟩ 1
    exact congrArg Subtype.val this
  let eQN : Q ≃* N := Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hN_top.symm)
  let eNS : N ≃* S :=
    QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hM_bot.symm)
  refine ⟨⟨eQN.trans eNS⟩, ?_⟩
  intro x hψx
  have hmemM : fK.rangeRestrict x ∈ M := (QuotientGroup.eq_one_iff _).mp hψx
  rw [hM_bot] at hmemM
  exact congrArg Subtype.val hmemM

/-- Shared solvable-quotient kill for both `H.ModPlus` and `H.ModPM` (`g ≥ 3`). -/
lemma no_nonabelian_solvable_quotients {g : ℕ} (hg : 3 ≤ g) {b : Bool} (H : HandlebodyDatum g b)
    (Q : Type) [Group Q] [Fintype Q] [Group.IsSolvable Q] :
    (∀ φ : H.ModPlus →* Q, Function.Surjective φ → IsAbelianGroup Q) ∧
    (∀ φ : H.ModPM →* Q, Function.Surjective φ → IsAbelianGroup Q) := by
  have hlem := lem_2_1_perfection_proved g hg b H
  have hK_perf : commutator H.K = ⊤ := hlem.2.2.1
  have hK_eq_comm : H.detHom.ker = commutator H.ModPlus := hlem.2.2.2.1
  constructor
  · intro φ hsurj a b
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    let fK : H.K →* Q := φ.comp H.detHom.ker.subtype
    have hK_triv : ∀ k : H.K, fK k = 1 := by
      intro k
      have hN_perf : commutator fK.range = ⊤ :=
        perfect_of_surj fK.rangeRestrict (MonoidHom.rangeRestrict_surjective _) hK_perf
      have hN_solv : Group.IsSolvable fK.range := inferInstance
      exact congrArg Subtype.val (eq_one_of_perfect_solvable hN_perf hN_solv ⟨fK k, ⟨k, rfl⟩⟩)
    have hcomm : x * y * x⁻¹ * y⁻¹ ∈ H.detHom.ker := by
      rw [hK_eq_comm]; exact comm_mem_commutator x y
    have h0 : φ (x * y * x⁻¹ * y⁻¹) = 1 := hK_triv ⟨x * y * x⁻¹ * y⁻¹, hcomm⟩
    simp only [map_mul, map_inv] at h0
    calc φ x * φ y = (φ x * φ y * (φ x)⁻¹ * (φ y)⁻¹) * (φ y * φ x) := by group
      _ = 1 * (φ y * φ x) := by rw [h0]
      _ = φ y * φ x := one_mul _
  · intro φ hsurj a b
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    let incl : H.K →* H.ModPM := SemidirectProduct.inl.comp H.detHom.ker.subtype
    let fK : H.K →* Q := φ.comp incl
    have hK_triv : ∀ k : H.K, fK k = 1 := by
      intro k
      have hN_perf : commutator fK.range = ⊤ :=
        perfect_of_surj fK.rangeRestrict (MonoidHom.rangeRestrict_surjective _) hK_perf
      have hN_solv : Group.IsSolvable fK.range := inferInstance
      exact congrArg Subtype.val (eq_one_of_perfect_solvable hN_perf hN_solv ⟨fK k, ⟨k, rfl⟩⟩)
    have hcomm : detPMHom H (x * y * x⁻¹ * y⁻¹) = 1 := by
      simp only [map_mul, map_inv]
      apply Prod.ext <;> simp
    rw [detPMHom_eq_one_iff] at hcomm
    have hxy : x * y * x⁻¹ * y⁻¹ = incl ⟨(x * y * x⁻¹ * y⁻¹).left, hcomm.2⟩ := by
      ext
      · rfl
      · exact hcomm.1
    have h0 : φ (x * y * x⁻¹ * y⁻¹) = 1 := by rw [hxy]; exact hK_triv _
    simp only [map_mul, map_inv] at h0
    calc φ x * φ y = (φ x * φ y * (φ x)⁻¹ * (φ y)⁻¹) * (φ y * φ x) := by group
      _ = 1 * (φ y * φ x) := by rw [h0]
      _ = φ y * φ x := one_mul _

/-- **Corollary 2.2 proved.** -/
theorem cor_2_2_soluble_reduction_proved (g : ℕ) (hg : 3 ≤ g) (H : HandlebodyDatum g false) :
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
  have hlem := lem_2_1_perfection_proved g hg false H
  have hK_perf : commutator H.K = ⊤ := hlem.2.2.1
  have hK_eq_comm : H.detHom.ker = commutator H.ModPlus := hlem.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro Q _ _ hsolv
    have : Group.IsSolvable Q := hsolv
    exact no_nonabelian_solvable_quotients hg H Q
  · intro Q _ _ hQna φ hsurj
    let fK : H.K →* Q := φ.comp H.detHom.ker.subtype
    have hN_nontriv : ∃ n : fK.range, n ≠ 1 := by
      by_contra htriv
      push Not at htriv
      apply hQna
      intro a b
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj b
      have hcomm : x * y * x⁻¹ * y⁻¹ ∈ H.detHom.ker := by
        rw [hK_eq_comm]; exact comm_mem_commutator x y
      have h0 : φ (x * y * x⁻¹ * y⁻¹) = 1 :=
        congrArg Subtype.val (htriv ⟨fK ⟨x * y * x⁻¹ * y⁻¹, hcomm⟩, ⟨_, rfl⟩⟩)
      simp only [map_mul, map_inv] at h0
      calc φ x * φ y = (φ x * φ y * (φ x)⁻¹ * (φ y)⁻¹) * (φ y * φ x) := by group
        _ = 1 * (φ y * φ x) := by rw [h0]
        _ = φ y * φ x := one_mul _
    obtain ⟨S, _, _, hS, ψ, hSna, hψs, hcard, heq⟩ :=
      simple_quotient_of_perfect_image hK_perf fK hN_nontriv
    refine ⟨S, inferInstance, inferInstance, hS, ψ, hSna, hψs, hcard, ?_⟩
    intro hce
    obtain ⟨hiso, hker⟩ := heq hce
    exact ⟨hiso, fun x y _ hyx hψx => by simpa [fK, hyx] using hker x hψx⟩
  · intro Q _ _ hQna φ hsurj
    let incl : H.K →* H.ModPM := SemidirectProduct.inl.comp H.detHom.ker.subtype
    let fK : H.K →* Q := φ.comp incl
    have hN_nontriv : ∃ n : fK.range, n ≠ 1 := by
      by_contra htriv
      push Not at htriv
      apply hQna
      intro a b
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj b
      have hcomm : detPMHom H (x * y * x⁻¹ * y⁻¹) = 1 := by
        simp only [map_mul, map_inv]
        apply Prod.ext <;> simp
      rw [detPMHom_eq_one_iff] at hcomm
      have hxy : x * y * x⁻¹ * y⁻¹ = incl ⟨(x * y * x⁻¹ * y⁻¹).left, hcomm.2⟩ := by
        ext
        · rfl
        · exact hcomm.1
      have h0 : φ (x * y * x⁻¹ * y⁻¹) = 1 := by
        rw [hxy]
        exact congrArg Subtype.val (htriv ⟨fK ⟨(x * y * x⁻¹ * y⁻¹).left, hcomm.2⟩, ⟨_, rfl⟩⟩)
      simp only [map_mul, map_inv] at h0
      calc φ x * φ y = (φ x * φ y * (φ x)⁻¹ * (φ y)⁻¹) * (φ y * φ x) := by group
        _ = 1 * (φ y * φ x) := by rw [h0]
        _ = φ y * φ x := one_mul _
    obtain ⟨S, _, _, hS, ψ, hSna, hψs, hcard, heq⟩ :=
      simple_quotient_of_perfect_image hK_perf fK hN_nontriv
    refine ⟨S, inferInstance, inferInstance, hS, ψ, hSna, hψs, hcard, ?_⟩
    intro hce
    obtain ⟨hiso, hker⟩ := heq hce
    exact ⟨hiso, fun x y _ hyx hψx => by simpa [fK, incl, hyx] using hker x hψx⟩

/-- **Theorem 1.1 proved.** -/
theorem thm_1_1_perfection_proved (g : ℕ) (hg : 3 ≤ g) (b : Bool) (H : HandlebodyDatum g b) :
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
  have hlem := lem_2_1_perfection_proved g hg b H
  refine ⟨⟨hlem.2.1.2.1, hlem.2.1.2.2⟩, hlem.2.2.1, hlem.2.2.2.1, hlem.2.2.2.2, ?_⟩
  intro Q _ _ hsolv
  have : Group.IsSolvable Q := hsolv
  exact no_nonabelian_solvable_quotients hg H Q

end HandlebodyPerfection

end Handlebody081.Algebra

end
