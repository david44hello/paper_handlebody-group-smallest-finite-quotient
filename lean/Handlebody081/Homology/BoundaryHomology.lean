/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Handlebody081.Defs.ExternalHypotheses
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith

/-!
# Boundary-Homology Simple Quotients and `Out(F_2) ≅ GL_2(ℤ)` Obstructions

Proves Section 5 and Theorem 1.4 of the paper:
- `proof_lem_5_1_index2_ext`: Index-2 extension criterion for simple quotients.
- `proof_prop_5_2_char_cover`: Characteristic handlebody cover abelian-radical obstruction.
- `proof_prop_5_4_outf2`: Exact `(2,3)`-real simple-quotient obstruction for `GL_2(ℤ)`,
  unconditionally excluding `A_6` (via the explicit outer automorphism on the 6 synthematic
  totals of `K_6`) and `PSL_2(𝔽_7)` (via Cayley–Hamilton element orders, the 24-element
  `(2,3,4)`-coset bound, and `-1 ∉ (𝔽_7ˣ)^2`), plus any `Non23Generated` simple group.
- `proof_thm_1_4_hom`: Exact boundary-homology classification for `SL_g(ℤ)` and `GL_g(ℤ)` (`g ≥ 3`)
  with the congruence criterion `Odd g ∨ p = 2 ∨ 2^(v_2(g)+1) ∣ p - 1`.
-/

public section

namespace Handlebody081.Homology

open Handlebody081
open scoped commutatorElement

section Index2AndCharCover

/-- A finite non-abelian simple group has trivial center. -/
private lemma center_eq_bot_of_simple_nonabelian {Q : Type*} [Group Q] [IsSimpleGroup Q]
    (hQ : ¬ IsAbelianGroup Q) : Subgroup.center Q = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with hbot | htop
  · exact hbot
  · exfalso; apply hQ; intro x y
    have hx : x ∈ Subgroup.center Q := by rw [htop]; trivial
    exact (Subgroup.mem_center_iff.mp hx y).symm

/-- Partition cardinality of a finite set by a decidable predicate. -/
private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
    Finset.filter_union_filter_not_eq]

/-- **Lemma 5.1** (Index-2 extension criterion). -/
theorem proof_lem_5_1_index2_ext {G Q : Type} [Group G] [Group Q] [Fintype Q] [IsSimpleGroup Q]
    (hQ : ¬ IsAbelianGroup Q) (K : Subgroup G) (r : G)
    (hr : r ∉ K) (hr2 : r * r ∈ K) (hcov : ∀ x : G, x ∈ K ∨ x * r⁻¹ ∈ K)
    (hKnorm : ∀ k ∈ K, r * k * r⁻¹ ∈ K)
    (φ₀ : K →* Q) (hsurj : Function.Surjective φ₀) :
    (∃ φ : G →* Q, ∀ k : K, φ k.1 = φ₀ k) ↔
    (∃ u : Q, ∀ k : K, φ₀ ⟨r * k.1 * r⁻¹, hKnorm k.1 k.2⟩ = u * φ₀ k * u⁻¹) := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ r, fun k => ?_⟩
    rw [← hφ ⟨r * k.1 * r⁻¹, hKnorm k.1 k.2⟩, map_mul, map_mul, map_inv, hφ k]
  · rintro ⟨u, hu⟩
    have hZ : Subgroup.center Q = ⊥ := center_eq_bot_of_simple_nonabelian hQ
    -- Prove u * u = φ₀ ⟨r * r, hr2⟩ using Z(Q) = 1.
    have hu2 : u * u = φ₀ ⟨r * r, hr2⟩ := by
      have hcent : (φ₀ ⟨r * r, hr2⟩)⁻¹ * (u * u) ∈ Subgroup.center Q := by
        rw [Subgroup.mem_center_iff]
        intro q
        obtain ⟨k, rfl⟩ := hsurj q
        have h1 := hu ⟨r * k.1 * r⁻¹, hKnorm k.1 k.2⟩
        rw [hu k] at h1
        have h2 : (⟨r * (r * k.1 * r⁻¹) * r⁻¹, hKnorm _ (hKnorm k.1 k.2)⟩ : K) =
            ⟨r * r, hr2⟩ * k * (⟨r * r, hr2⟩ : K)⁻¹ := by
          apply Subtype.ext; change r * (r * k.1 * r⁻¹) * r⁻¹ = (r * r) * k.1 * (r * r)⁻¹
          group
        rw [h2, map_mul, map_mul, map_inv] at h1
        -- h1 : φ₀(r²) * φ₀(k) * φ₀(r²)⁻¹ = u * (u * φ₀(k) * u⁻¹) * u⁻¹
        have h3 : φ₀ ⟨r * r, hr2⟩ * φ₀ k * (φ₀ ⟨r * r, hr2⟩)⁻¹ =
            (u * u) * φ₀ k * (u * u)⁻¹ := by
          rw [h1]; group
        calc φ₀ k * ((φ₀ ⟨r * r, hr2⟩)⁻¹ * (u * u))
            = (φ₀ ⟨r * r, hr2⟩)⁻¹ * (φ₀ ⟨r * r, hr2⟩ * φ₀ k * (φ₀ ⟨r * r, hr2⟩)⁻¹) * (u * u) := by group
          _ = (φ₀ ⟨r * r, hr2⟩)⁻¹ * ((u * u) * φ₀ k * (u * u)⁻¹) * (u * u) := by rw [h3]
          _ = (φ₀ ⟨r * r, hr2⟩)⁻¹ * (u * u) * φ₀ k := by group
      rw [hZ, Subgroup.mem_bot] at hcent
      exact (eq_of_inv_mul_eq_one hcent).symm
    let : DecidablePred (· ∈ K) := Classical.decPred _
    have hr_not_inv : ∀ x : G, x ∉ K → x * r⁻¹ ∈ K := fun x hx => (hcov x).resolve_left hx
    have hK_r_not : ∀ k ∈ K, k * r ∉ K := fun k hk hkr =>
      hr (by have := K.mul_mem (K.inv_mem hk) hkr; simpa using this)
    have hr_conj_inv : ∀ k ∈ K, r⁻¹ * k * r ∈ K := fun k hk => by
      have h1 : r * k * r⁻¹ ∈ K := hKnorm k hk
      have h2 : (r * r)⁻¹ * (r * k * r⁻¹) * (r * r) ∈ K :=
        K.mul_mem (K.mul_mem (K.inv_mem hr2) h1) hr2
      have heq : (r * r)⁻¹ * (r * k * r⁻¹) * (r * r) = r⁻¹ * k * r := by group
      rwa [heq] at h2
    -- Define φ(x) := if x ∈ K then φ₀ x else φ₀ (x * r⁻¹) * u.
    let φfun : G → Q := fun x =>
      if h : x ∈ K then φ₀ ⟨x, h⟩ else φ₀ ⟨x * r⁻¹, hr_not_inv x h⟩ * u
    have hφ_on_K : ∀ k : K, φfun k.1 = φ₀ k := fun k => by simp only [φfun, k.2, ↓reduceDIte]
    have hφ_mul : ∀ x y : G, φfun (x * y) = φfun x * φfun y := by
      intro x y
      by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
      · have hxy : x * y ∈ K := K.mul_mem hx hy
        simp only [φfun, hx, hy, hxy, ↓reduceDIte]
        exact map_mul φ₀ ⟨x, hx⟩ ⟨y, hy⟩
      · have hxy : x * y ∉ K := fun h => hy (by
          have := K.mul_mem (K.inv_mem hx) h; simpa using this)
        simp only [φfun, hx, hy, hxy, ↓reduceDIte]
        have heq : (⟨x * y * r⁻¹, hr_not_inv (x * y) hxy⟩ : K) =
            ⟨x, hx⟩ * ⟨y * r⁻¹, hr_not_inv y hy⟩ := by
          apply Subtype.ext; change x * y * r⁻¹ = x * (y * r⁻¹); group
        rw [heq, map_mul, mul_assoc]
      · have hxy : x * y ∉ K := fun h => hx (by
          have := K.mul_mem h (K.inv_mem hy); simpa using this)
        simp only [φfun, hx, hy, hxy, ↓reduceDIte]
        have heq : (⟨x * y * r⁻¹, hr_not_inv (x * y) hxy⟩ : K) =
            ⟨x * r⁻¹, hr_not_inv x hx⟩ * ⟨r * y * r⁻¹, hKnorm y hy⟩ := by
          apply Subtype.ext; change x * y * r⁻¹ = (x * r⁻¹) * (r * y * r⁻¹); group
        rw [heq, map_mul, hu ⟨y, hy⟩]; group
      · have hx' : x * r⁻¹ ∈ K := hr_not_inv x hx
        have hy' : y * r⁻¹ ∈ K := hr_not_inv y hy
        have hxy : x * y ∈ K := by
          have h1 : (x * r⁻¹) * (r * (y * r⁻¹) * r⁻¹) * (r * r) ∈ K :=
            K.mul_mem (K.mul_mem hx' (hKnorm _ hy')) hr2
          have heq : (x * r⁻¹) * (r * (y * r⁻¹) * r⁻¹) * (r * r) = x * y := by group
          rwa [heq] at h1
        simp only [φfun, hx, hy, hxy, ↓reduceDIte]
        have heq : (⟨x * y, hxy⟩ : K) =
            ⟨x * r⁻¹, hx'⟩ * ⟨r * (y * r⁻¹) * r⁻¹, hKnorm _ hy'⟩ * ⟨r * r, hr2⟩ := by
          apply Subtype.ext; change x * y = (x * r⁻¹) * (r * (y * r⁻¹) * r⁻¹) * (r * r); group
        rw [heq, map_mul, map_mul, hu ⟨y * r⁻¹, hy'⟩, ← hu2]; group
    refine ⟨{ toFun := φfun, map_one' := by simp only [φfun, K.one_mem, ↓reduceDIte]; exact map_one φ₀, map_mul' := hφ_mul },
      hφ_on_K⟩

/-- **Proposition 5.2** (Characteristic handlebody covers yield no twist-nontrivial simple quotients). -/
theorem proof_prop_5_2_char_cover (P Q : Type) [Group P] [Group Q] [Fintype Q] [IsSimpleGroup Q]
    (hQ : ¬ IsAbelianGroup Q) (U D : Subgroup P) [U.Normal] [Finite D]
    (hUab : ∀ u ∈ U, ∀ v ∈ U, u * v = v * u)
    (_hUtf : ∀ u ∈ U, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1) :
    letI : (D.subgroupOf (Subgroup.normalizer (D : Set P))).Normal := D.normal_in_normalizer
    ∀ (G : Subgroup (Subgroup.normalizer (D : Set P) ⧸
        D.subgroupOf (Subgroup.normalizer (D : Set P))))
      (φ : G →* Q), Function.Surjective φ →
      ∀ (x : G) (u : Subgroup.normalizer (D : Set P)),
        u.1 ∈ U → QuotientGroup.mk u = x.1 → φ x = 1 := by
  let : (D.subgroupOf (Subgroup.normalizer (D : Set P))).Normal := D.normal_in_normalizer
  intro G φ hsurj x u huU hux
  let N := Subgroup.normalizer (D : Set P)
  let A : Subgroup G :=
    { carrier := { y : G | ∃ v : N, v.1 ∈ U ∧ QuotientGroup.mk v = y.1 }
      one_mem' := ⟨1, U.one_mem, rfl⟩
      mul_mem' := by
        rintro y₁ y₂ ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩
        refine ⟨v₁ * v₂, U.mul_mem hv₁ hv₂, ?_⟩
        rw [QuotientGroup.mk_mul, h₁, h₂]; rfl
      inv_mem' := by
        rintro y ⟨v, hv, hy⟩
        refine ⟨v⁻¹, U.inv_mem hv, ?_⟩
        rw [QuotientGroup.mk_inv, hy]; rfl }
  have hAnorm : A.Normal := by
    constructor
    rintro a ⟨v, hvU, hva⟩ g
    obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective g.1
    refine ⟨n * v * n⁻¹, ?_, ?_⟩
    · exact Subgroup.Normal.conj_mem inferInstance v.1 hvU n.1
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hn, hva]; rfl
  have hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro a ⟨v₁, hv₁, ha⟩ b ⟨v₂, hv₂, hb⟩
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [← ha, ← hb, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1; apply Subtype.ext; exact hUab v₁.1 hv₁ v₂.1 hv₂
  have hmap_norm : (A.map φ).Normal := by
    constructor
    rintro _ ⟨a, ha, rfl⟩ q
    obtain ⟨g, rfl⟩ := hsurj q
    exact ⟨g * a * g⁻¹, hAnorm.conj_mem a ha g, by simp⟩
  let : (A.map φ).Normal := hmap_norm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (A.map φ) with hbot | htop
  · have hxA : x ∈ A := ⟨u, huU, hux⟩
    have hfx : φ x ∈ A.map φ := Subgroup.mem_map_of_mem φ hxA
    rw [hbot, Subgroup.mem_bot] at hfx
    exact hfx
  · exfalso; apply hQ; intro q₁ q₂
    have hq₁ : q₁ ∈ A.map φ := by rw [htop]; trivial
    have hq₂ : q₂ ∈ A.map φ := by rw [htop]; trivial
    rcases hq₁ with ⟨a₁, ha₁, rfl⟩
    rcases hq₂ with ⟨a₂, ha₂, rfl⟩
    rw [← map_mul, ← map_mul, hAab a₁ ha₁ a₂ ha₂]

end Index2AndCharCover

section OutF2Obstruction

/-- Generator `S = !![0, -1; 1, 0] ∈ GL_2(ℤ)`. -/
private def gl2Z_S : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], !![0, 1; -1, 0],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide,
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide⟩

/-- Generator `U = !![0, -1; 1, 1] ∈ GL_2(ℤ)`. -/
private def gl2Z_U : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 1], !![1, 1; -1, 0],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide,
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide⟩

/-- Generator `J = !![0, 1; 1, 0] ∈ GL_2(ℤ)`. -/
private def gl2Z_J : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide,
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide⟩

/-- Shear `T = S⁻¹ * U = !![1, 1; 0, 1] ∈ GL_2(ℤ)`. -/
private def gl2Z_T : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide,
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide⟩

/-- Central element `-I_2 ∈ GL_2(ℤ)`. -/
private def gl2Z_negI : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨-1, -1, by simp, by simp⟩

private lemma gl2Z_S_sq : gl2Z_S * gl2Z_S = gl2Z_negI := by
  apply Units.ext; apply Matrix.ext; intro i j
  change (gl2Z_S.1 * gl2Z_S.1) i j = (-1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  fin_cases i <;> fin_cases j <;> decide

private lemma gl2Z_U_cube : gl2Z_U * gl2Z_U * gl2Z_U = gl2Z_negI := by
  apply Units.ext; apply Matrix.ext; intro i j
  change (gl2Z_U.1 * gl2Z_U.1 * gl2Z_U.1) i j = (-1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  fin_cases i <;> fin_cases j <;> decide

private lemma gl2Z_J_sq : gl2Z_J * gl2Z_J = 1 := by
  apply Units.ext; apply Matrix.ext; intro i j
  change (gl2Z_J.1 * gl2Z_J.1) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  fin_cases i <;> fin_cases j <;> decide

private lemma gl2Z_J_conj_S : gl2Z_J * gl2Z_S * gl2Z_J = gl2Z_negI * gl2Z_S := by
  apply Units.ext; apply Matrix.ext; intro i j
  change (gl2Z_J.1 * gl2Z_S.1 * gl2Z_J.1) i j = ((-1 : Matrix (Fin 2) (Fin 2) ℤ) * gl2Z_S.1) i j
  fin_cases i <;> fin_cases j <;> decide

private lemma gl2Z_J_conj_U : gl2Z_J * gl2Z_U * gl2Z_J = gl2Z_U⁻¹ := by
  apply Units.ext; apply Matrix.ext; intro i j
  change (gl2Z_J.1 * gl2Z_U.1 * gl2Z_J.1) i j = gl2Z_U⁻¹.1 i j
  fin_cases i <;> fin_cases j <;> decide

private lemma gl2Z_T_eq : gl2Z_T = gl2Z_S⁻¹ * gl2Z_U := by
  apply Units.ext; apply Matrix.ext; intro i j
  change gl2Z_T.1 i j = (gl2Z_S⁻¹.1 * gl2Z_U.1) i j
  fin_cases i <;> fin_cases j <;> decide

private lemma gl2Z_negI_center :
    gl2Z_negI ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℤ) := by
  rw [Subgroup.mem_center_iff]
  intro M; apply Units.ext; apply Matrix.ext; intro i j
  change (M.1 * (-1 : Matrix (Fin 2) (Fin 2) ℤ)) i j = ((-1 : Matrix (Fin 2) (Fin 2) ℤ) * M.1) i j
  simp

private lemma gl2Z_T_zpow (k : ℤ) : (gl2Z_T ^ k).1 = !![1, k; 0, 1] := by
  have hnat : ∀ n : ℕ, (gl2Z_T ^ n).1 = !![1, (n : ℤ); 0, 1] := by
    intro n; induction n with
    | zero =>
      rw [pow_zero]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ]; apply Matrix.ext; intro i j
      change ((gl2Z_T ^ n).1 * gl2Z_T.1) i j = _
      rw [ih]; fin_cases i <;> fin_cases j <;>
        simp [gl2Z_T, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have hinv : (gl2Z_T ^ (n + 1))⁻¹.1 = !![1, -((n + 1 : ℕ) : ℤ); 0, 1] := by
      have h1 : (!![1, -((n + 1 : ℕ) : ℤ); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (gl2Z_T ^ (n + 1)).1 = 1 := by
        rw [hnat (n + 1)]
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hri : (gl2Z_T ^ (n + 1)).1 * (gl2Z_T ^ (n + 1))⁻¹.1 = 1 :=
        congrArg Units.val (mul_inv_cancel _)
      calc (gl2Z_T ^ (n + 1))⁻¹.1
          = ((!![1, -((n + 1 : ℕ) : ℤ); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (gl2Z_T ^ (n + 1)).1) *
            (gl2Z_T ^ (n + 1))⁻¹.1 := by rw [h1, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, hri, Matrix.mul_one]
    rw [hinv, Int.negSucc_eq]; push_cast; rfl

/-- Euclidean algorithm: every matrix `M ∈ GL_2(ℤ)` with `det M = 1` lies in `⟨S, U⟩`. -/
private lemma sl2Z_mem_closure_SU (M : Matrix.GeneralLinearGroup (Fin 2) ℤ) (hdet : M.1.det = 1) :
    M ∈ Subgroup.closure ({gl2Z_S, gl2Z_U} : Set (Matrix.GeneralLinearGroup (Fin 2) ℤ)) := by
  set H := Subgroup.closure ({gl2Z_S, gl2Z_U} : Set (Matrix.GeneralLinearGroup (Fin 2) ℤ))
  have hS : gl2Z_S ∈ H := Subgroup.subset_closure (by simp)
  have hU : gl2Z_U ∈ H := Subgroup.subset_closure (by simp)
  have hT : gl2Z_T ∈ H := by rw [gl2Z_T_eq]; exact H.mul_mem (H.inv_mem hS) hU
  have hnegI : gl2Z_negI ∈ H := by rw [← gl2Z_S_sq]; exact H.mul_mem hS hS
  -- Strong induction on (M.1 1 0).natAbs!
  suffices h : ∀ n : ℕ, ∀ M : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      M.1.det = 1 → (M.1 1 0).natAbs = n → M ∈ H by
    exact h (M.1 1 0).natAbs M hdet rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hMdet hMabs
    by_cases hc : M.1 1 0 = 0
    · have hdet' : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact hMdet
      rw [hc, mul_zero, sub_zero] at hdet'
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet' with ⟨h00, h11⟩ | ⟨h00, h11⟩
      · have hMeq : M = gl2Z_T ^ (M.1 0 1) := by
          apply Units.ext; rw [gl2Z_T_zpow]
          apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, hc]
        rw [hMeq]; exact H.zpow_mem hT _
      · have hMeq : M = gl2Z_negI * gl2Z_T ^ (-M.1 0 1) := by
          apply Units.ext; change M.1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) * (gl2Z_T ^ (-M.1 0 1)).1
          rw [gl2Z_T_zpow]
          apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
            simp [h00, h11, hc, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hMeq]; exact H.mul_mem hnegI (H.zpow_mem hT _)
    · -- Divide M 0 0 by M 1 0 using Euclidean division: a = q * c + r, r.natAbs < c.natAbs!
      set a := M.1 0 0
      set c := M.1 1 0
      set q := a / c
      set M' := gl2Z_S * (gl2Z_T ^ (-q) * M)
      have hM'det : M'.1.det = 1 := by
        change (gl2Z_S.1 * ((gl2Z_T ^ (-q)).1 * M.1)).det = 1
        rw [Matrix.det_mul, Matrix.det_mul, gl2Z_T_zpow, hMdet]
        simp [gl2Z_S, Matrix.det_fin_two]
      have hM'c : M'.1 1 0 = a % c := by
        change (gl2Z_S.1 * ((gl2Z_T ^ (-q)).1 * M.1)) 1 0 = a % c
        rw [gl2Z_T_zpow]
        simp [gl2Z_S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, a, c, q]
        have hdiv := Int.mul_ediv_add_emod a c
        linarith
      have hlt : (M'.1 1 0).natAbs < n := by
        rw [hM'c, ← hMabs]
        zify
        rw [abs_of_nonneg (Int.emod_nonneg a hc)]
        exact Int.emod_lt_abs a hc
      have hM'H : M' ∈ H := ih (M'.1 1 0).natAbs hlt M' hM'det rfl
      have hMrec : M = gl2Z_T ^ q * (gl2Z_S⁻¹ * M') := by
        simp only [M']; group
      rw [hMrec]
      exact H.mul_mem (H.zpow_mem hT q) (H.mul_mem (H.inv_mem hS) hM'H)

/-- General `(2,3)`-real quotient lemma for any group `Q` with `Z(Q) = ⊥` and `[Q, Q] = ⊤`. -/
private lemma gl2Z_quotient_23_real {Q : Type*} [Group Q]
    (hZ : Subgroup.center Q = ⊥) (hperf : commutator Q = ⊤)
    (φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* Q) (hsurj : Function.Surjective φ) :
    ∃ x y u : Q,
      x ^ 2 = 1 ∧ y ^ 3 = 1 ∧
      Subgroup.closure ({x, y} : Set Q) = ⊤ ∧
      u * (x * y) * u⁻¹ = (x * y)⁻¹ := by
  have hnegI_1 : φ gl2Z_negI = 1 := by
    have hcent : φ gl2Z_negI ∈ Subgroup.center Q := by
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨M, rfl⟩ := hsurj q
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp gl2Z_negI_center M]
    rw [hZ, Subgroup.mem_bot] at hcent; exact hcent
  set x := φ gl2Z_S
  set y := φ gl2Z_U
  set r := φ gl2Z_J
  have hx2 : x ^ 2 = 1 := by rw [sq, ← map_mul, gl2Z_S_sq, hnegI_1]
  have hy3 : y ^ 3 = 1 := by
    rw [pow_succ, sq, ← map_mul, ← map_mul, gl2Z_U_cube, hnegI_1]
  have hr2 : r * r = 1 := by rw [← map_mul, gl2Z_J_sq, map_one]
  have hrinv : r⁻¹ = r := inv_eq_of_mul_eq_one_right hr2
  have hrx : r * x * r⁻¹ = x := by
    rw [hrinv, ← map_mul, ← map_mul, gl2Z_J_conj_S, map_mul, hnegI_1, one_mul]
  have hry : r * y * r⁻¹ = y⁻¹ := by
    rw [hrinv, ← map_mul, ← map_mul, gl2Z_J_conj_U, map_inv]
  have hcl_top : Subgroup.closure ({x, y} : Set Q) = ⊤ := by
    set K := Subgroup.closure ({x, y} : Set Q)
    have hK_sl : ∀ M : Matrix.GeneralLinearGroup (Fin 2) ℤ, M.1.det = 1 → φ M ∈ K := by
      intro M hdet
      have hM := sl2Z_mem_closure_SU M hdet
      have hle : Subgroup.closure ({gl2Z_S, gl2Z_U} : Set (Matrix.GeneralLinearGroup (Fin 2) ℤ)) ≤
          K.comap φ := by
        rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact Subgroup.subset_closure (by simp [x])
        · exact Subgroup.subset_closure (by simp [y])
      exact hle hM
    -- Every q ∈ Q lies in K or K * r; thus K is normal of index ≤ 2, hence contains commutator Q = ⊤!
    have hK_cov : ∀ q : Q, q ∈ K ∨ q * r ∈ K := by
      intro q
      obtain ⟨M, rfl⟩ := hsurj q
      have hunit : IsUnit M.1.det := by
        refine ⟨⟨M.1.det, M⁻¹.1.det, ?_, ?_⟩, rfl⟩
        · rw [← Matrix.det_mul]; change (M * M⁻¹).1.det = 1; rw [mul_inv_cancel]; exact Matrix.det_one
        · rw [← Matrix.det_mul]; change (M⁻¹ * M).1.det = 1; rw [inv_mul_cancel]; exact Matrix.det_one
      rcases Int.isUnit_iff.mp hunit with hd1 | hdm1
      · left; exact hK_sl M hd1
      · right
        rw [← map_mul]
        apply hK_sl (M * gl2Z_J)
        change (M.1 * gl2Z_J.1).det = 1
        rw [Matrix.det_mul, hdm1]
        have : gl2Z_J.1.det = -1 := by simp [gl2Z_J, Matrix.det_fin_two]
        rw [this]; ring
    have hK_norm : K.Normal := by
      constructor
      intro k hk q
      rcases hK_cov q with hqK | hqrK
      · exact K.mul_mem (K.mul_mem hqK hk) (K.inv_mem hqK)
      · have hconj_r : ∀ a ∈ K, r * a * r⁻¹ ∈ K := by
          intro a ha
          have hle : K ≤ K.comap (MulAut.conj r).toMonoidHom := by
            rw [Subgroup.closure_le]
            rintro g (rfl | rfl)
            · change r * x * r⁻¹ ∈ K; rw [hrx]; exact Subgroup.subset_closure (by simp [x])
            · change r * y * r⁻¹ ∈ K; rw [hry]; exact K.inv_mem (Subgroup.subset_closure (by simp [y]))
          exact hle ha
        have hqeq : q = (q * r) * r := by rw [mul_assoc, hr2, mul_one]
        have h1 : q * k * q⁻¹ = (q * r) * (r * k * r⁻¹) * (q * r)⁻¹ := by
          calc q * k * q⁻¹ = ((q * r) * r) * k * ((q * r) * r)⁻¹ := by rw [← hqeq]
            _ = (q * r) * r * k * (r⁻¹ * (q * r)⁻¹) := by rw [mul_inv_rev]
            _ = (q * r) * (r * k * r⁻¹) * (q * r)⁻¹ := by group
        rw [h1]
        exact K.mul_mem (K.mul_mem hqrK (hconj_r k hk)) (K.inv_mem hqrK)
    -- Quotient Q ⧸ K has at most 2 elements (hence abelian), so commutator Q ≤ K!
    let : K.Normal := hK_norm
    have hcomm_le : commutator Q ≤ K := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      have hqab : QuotientGroup.mk (s := K) (a * b) = QuotientGroup.mk (s := K) (b * a) := by
        have hq : ∀ c : Q, QuotientGroup.mk (s := K) c = 1 ∨
            QuotientGroup.mk (s := K) c = QuotientGroup.mk (s := K) r := by
          intro c
          rcases hK_cov c with hc | hcr
          · left; exact (QuotientGroup.eq_one_iff c).mpr hc
          · right
            have h1 : QuotientGroup.mk (s := K) (c * r) = 1 := (QuotientGroup.eq_one_iff _).mpr hcr
            rw [QuotientGroup.mk_mul] at h1
            have h2 := congrArg (· * QuotientGroup.mk (s := K) r) h1
            rw [mul_assoc, ← QuotientGroup.mk_mul, hr2, QuotientGroup.mk_one, mul_one, one_mul] at h2
            exact h2
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
        rcases hq a with ha | ha <;> rcases hq b with hb | hb <;> rw [ha, hb] <;> simp
      rw [QuotientGroup.eq] at hqab
      have hinv : (a * b)⁻¹ * (b * a) ∈ K := hqab
      have hconj := hK_norm.conj_mem _ (K.inv_mem hinv) (a * b)
      have hcalc : (a * b) * ((a * b)⁻¹ * (b * a))⁻¹ * (a * b)⁻¹ = ⁅a, b⁆ := by
        rw [commutatorElement_def]; group
      rwa [hcalc] at hconj
    rw [hperf] at hcomm_le
    exact top_le_iff.mp hcomm_le
  refine ⟨x, y, x * r, hx2, hy3, hcl_top, ?_⟩
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hx2)
  calc (x * r) * (x * y) * (x * r)⁻¹
      = x * (r * x * r⁻¹) * (r * y * r⁻¹) * x⁻¹ := by group
    _ = x * x * y⁻¹ * x⁻¹ := by rw [hrx, hry]
    _ = y⁻¹ * x⁻¹ := by rw [← sq, hx2, one_mul]
    _ = (x * y)⁻¹ := by rw [mul_inv_rev]

-- =============================================================================
-- Part 2 of Prop 5.4: A_6 is not (2, 3)-generated (via explicit outer aut of S_6)
-- =============================================================================

/-- Helper: if `x, y : Perm (Fin 6)` have `x ∈ A_6`, `x^2 = 1`, and `y` fixes ≥ 3 points,
then `⟨x, y⟩` is intransitive on `Fin 6` (cannot generate `A_6`). -/
private lemma a6_not_gen_of_many_fixed (x y : alternatingGroup (Fin 6))
    (hx2 : x ^ 2 = 1)
    (hyfix : 3 ≤ (Finset.univ.filter (fun i : Fin 6 => y.1 i = i)).card) :
    Subgroup.closure ({x, y} : Set (alternatingGroup (Fin 6))) ≠ ⊤ := by
  -- Show x has ≥ 2 fixed points (in A_6, an involution fixes 2 or 6 points!).
  have hxfix : 2 ≤ (Finset.univ.filter (fun i : Fin 6 => x.1 i = i)).card := by
    have hinv : ∀ i : Fin 6, x.1 (x.1 i) = i := by
      intro i
      have h2 : x.1 * x.1 = 1 := by
        have := congrArg Subtype.val hx2; simpa [sq] using this
      exact congrFun (congrArg DFunLike.coe h2) i
    -- If x fixed 0 points, x would be a product of 3 disjoint transpositions (sign = -1 ∉ A_6)!
    -- If x fixed 1 point, the remaining 5 points cannot be paired into 2-cycles (5 is odd)!
    set F := Finset.univ.filter (fun i : Fin 6 => x.1 i = i)
    set M := Finset.univ.filter (fun i : Fin 6 => x.1 i ≠ i)
    have hFM : F.card + M.card = 6 := by
      have := card_filter_add_not (Finset.univ : Finset (Fin 6)) (fun i => x.1 i = i)
      simpa [F, M] using this
    have hMeven : Even M.card := by
      have hsum : (∑ i ∈ M, if i < x.1 i then (2 : ℕ) else 0) = M.card := by
        have hM1 : M = (M.filter (fun i => i < x.1 i)) ∪ (M.filter (fun i => ¬ i < x.1 i)) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h : i < x.1 i <;> simp [h]
        have hdisj : Disjoint (M.filter (fun i => i < x.1 i)) (M.filter (fun i => ¬ i < x.1 i)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
        have hbij : (M.filter (fun i => i < x.1 i)).card = (M.filter (fun i => ¬ i < x.1 i)).card := by
          refine Finset.card_bij (fun i _ => x.1 i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, M, Finset.mem_univ, true_and] at hi ⊢
            refine ⟨fun h => hi.1 (by rw [← h, hinv]), ?_⟩
            rw [hinv]; omega
          · intro i _ j _ hij; exact x.1.injective hij
          · intro j hj
            simp only [Finset.mem_filter, M, Finset.mem_univ, true_and] at hj ⊢
            refine ⟨x.1 j, ⟨fun h => hj.1 (by rw [hinv] at h; exact h.symm), ?_⟩, hinv j⟩
            rw [hinv]
            have hne : x.1 j ≠ j := hj.1
            have hle : ¬ j < x.1 j := hj.2
            omega
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
        calc (M.filter (fun i => i < x.1 i)).card * 2
            = (M.filter (fun i => i < x.1 i)).card + (M.filter (fun i => ¬ i < x.1 i)).card := by omega
          _ = M.card := by rw [← Finset.card_union_of_disjoint hdisj, ← hM1]
      exact ⟨(M.filter (fun i => i < x.1 i)).card, by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul] at hsum
        omega⟩
    -- If F.card = 0, then M = univ (size 6), so x is a product of 3 disjoint swaps -> sign = -1!
    by_contra hlt
    have hF0 : F.card = 0 := by rcases hMeven with ⟨k, hk⟩; omega
    have hno_fix : ∀ i : Fin 6, x.1 i ≠ i := by
      intro i hi
      have : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have : 0 < F.card := Finset.card_pos.mpr ⟨i, this⟩
      omega
    -- Explicitly factor x = swap 0 (x 0) * swap a (x a) * swap b (x b) -> sign x = -1!
    set i1 := x.1 0
    have hi1 : i1 ≠ 0 := hno_fix 0
    have hex_a : ∃ a : Fin 6, a ≠ 0 ∧ a ≠ i1 := by
      by_contra h; push Not at h
      have hsub : (Finset.univ : Finset (Fin 6)) ⊆ {0, i1} := by
        intro z _; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hz : z = 0
        · exact Or.inl hz
        · exact Or.inr (h z hz)
      have := Finset.card_le_card hsub
      have hle2 : ({0, i1} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
      simp at this; omega
    rcases hex_a with ⟨a, ha0, hai1⟩
    set b := x.1 a
    have hba : b ≠ a := hno_fix a
    have hb0 : b ≠ 0 := fun h => hai1 (by have := congrArg x.1 h; rwa [hinv] at this)
    have hbi1 : b ≠ i1 := fun h => ha0 (x.1.injective h)
    have hex_c : ∃ c : Fin 6, c ≠ 0 ∧ c ≠ i1 ∧ c ≠ a ∧ c ≠ b := by
      by_contra h; push Not at h
      have hsub : (Finset.univ : Finset (Fin 6)) ⊆ {0, i1, a, b} := by
        intro z _; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : z = 0; · exact Or.inl h1
        by_cases h2 : z = i1; · exact Or.inr (Or.inl h2)
        by_cases h3 : z = a; · exact Or.inr (Or.inr (Or.inl h3))
        exact Or.inr (Or.inr (Or.inr (h z h1 h2 h3)))
      have hc1 := Finset.card_le_card hsub
      have hc2 : ({0, i1, a, b} : Finset (Fin 6)).card ≤ 4 := by
        calc ({0, i1, a, b} : Finset (Fin 6)).card ≤ ({i1, a, b} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({a, b} : Finset (Fin 6)).card + 1 + 1 := by linarith [Finset.card_insert_le i1 {a, b}]
          _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := a) (b := b)]
          _ = 4 := rfl
      simp at hc1; omega
    rcases hex_c with ⟨c, hc0, hci1, hca, hcb⟩
    set d := x.1 c
    have hdc : d ≠ c := hno_fix c
    have hd0 : d ≠ 0 := fun h => hci1 (by have := congrArg x.1 h; rwa [hinv] at this)
    have hdi1 : d ≠ i1 := fun h => hc0 (x.1.injective h)
    have hda : d ≠ a := fun h => hcb (by have := congrArg x.1 h; rwa [hinv] at this)
    have hdb : d ≠ b := fun h => hca (x.1.injective h)
    have hx_eq : x.1 = Equiv.swap 0 i1 * Equiv.swap a b * Equiv.swap c d := by
      have hall : ∀ z : Fin 6, z = 0 ∨ z = i1 ∨ z = a ∨ z = b ∨ z = c ∨ z = d := by
        intro z
        by_contra hnot; push Not at hnot
        have hsub : ({0, i1, a, b, c, d} : Finset (Fin 6)) ⊆ Finset.univ.erase z := by
          intro w hw; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm (by tauto)
        have hcard6 : ({0, i1, a, b, c, d} : Finset (Fin 6)).card = 6 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
            simp [Ne.symm hi1, Ne.symm ha0, Ne.symm hb0, Ne.symm hc0, Ne.symm hd0,
              Ne.symm hai1, Ne.symm hbi1, Ne.symm hci1, Ne.symm hdi1,
              Ne.symm hba, Ne.symm hca, Ne.symm hda, Ne.symm hcb, Ne.symm hdb, Ne.symm hdc]
        have hle := Finset.card_le_card hsub
        rw [hcard6, Finset.card_erase_of_mem (Finset.mem_univ z)] at hle
        simp at hle
      ext z
      rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hinv, ha0, hai1,
          hb0, hbi1, hc0, hci1, hca, hcb, hd0, hdi1, hda, hdb,
          Ne.symm ha0, Ne.symm hai1, Ne.symm hb0, Ne.symm hbi1,
          Ne.symm hc0, Ne.symm hci1, Ne.symm hca, Ne.symm hcb, Ne.symm hd0,
          Ne.symm hdi1, Ne.symm hda, Ne.symm hdb, i1, b, d]
    have hsign : Equiv.Perm.sign x.1 = -1 := by
      rw [hx_eq, map_mul, map_mul, Equiv.Perm.sign_swap hi1.symm, Equiv.Perm.sign_swap hba.symm,
        Equiv.Perm.sign_swap hdc.symm]
      rfl
    have hxA6 : Equiv.Perm.sign x.1 = 1 := x.2
    rw [hsign] at hxA6
    exact absurd hxA6 (by decide)
  -- Now x has ≥ 4 orbits (each of size ≤ 2), while y moves ≤ 3 points!
  -- Hence there is an x-orbit {i, x i} completely fixed pointwise by y!
  set My := Finset.univ.filter (fun i : Fin 6 => y.1 i ≠ i)
  have hMy_le : My.card ≤ 3 := by
    have h := card_filter_add_not (Finset.univ : Finset (Fin 6)) (fun i => y.1 i = i)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hMy : My = Finset.univ.filter (fun i : Fin 6 => ¬ y.1 i = i) := rfl
    rw [hMy]
    omega
  have hinv_x : ∀ i : Fin 6, x.1 (x.1 i) = i := by
    intro i; have h2 : x.1 * x.1 = 1 := by have := congrArg Subtype.val hx2; simpa [sq] using this
    exact congrFun (congrArg DFunLike.coe h2) i
  -- Orbits of x: {i, x i}. Number of distinct x-orbits is ≥ 4!
  let orbX (i : Fin 6) : Finset (Fin 6) := {i, x.1 i}
  set OrbsX : Finset (Finset (Fin 6)) := Finset.univ.image orbX
  have hOrbsX_ge4 : 4 ≤ OrbsX.card := by
    have hFx : Finset.univ.filter (fun i : Fin 6 => x.1 i = i) ⊆ Finset.univ := Finset.subset_univ _
    -- Sum of |O| over O ∈ OrbsX is 6, and fixed points contribute size-1 orbits!
    have hU : OrbsX.biUnion id = Finset.univ := by
      ext i; simp [OrbsX, orbX]
    have hdisj : (OrbsX : Set (Finset (Fin 6))).PairwiseDisjoint id := by
      intro O₁ hO₁ O₂ hO₂ hne
      rcases Finset.mem_image.mp hO₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hO₂ with ⟨i₂, _, rfl⟩
      change Disjoint (orbX i₁) (orbX i₂)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [orbX, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      apply hne; ext w; simp only [orbX, Finset.mem_insert, Finset.mem_singleton]
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · rw [h]
      · rw [h, hinv_x]; exact or_comm
      · rw [← h, hinv_x]; exact or_comm
      · rw [x.1.injective h]
    have hsum6 : ∑ O ∈ OrbsX, O.card = 6 := by
      have hc : (OrbsX.biUnion id).card = ∑ O ∈ OrbsX, O.card := Finset.card_biUnion hdisj
      rw [← hc, hU]; rfl
    have hFsub : (Finset.univ.filter (fun i : Fin 6 => x.1 i = i)).image orbX ⊆
        OrbsX.filter (fun O => O.card = 1) := by
      intro O hO
      rcases Finset.mem_image.mp hO with ⟨i, hi, rfl⟩
      have hxi : x.1 i = i := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
      simp [orbX, hxi]
    have hF1 : 2 ≤ (OrbsX.filter (fun O => O.card = 1)).card := by
      have hinj : Set.InjOn orbX (Finset.univ.filter (fun i : Fin 6 => x.1 i = i) : Set (Fin 6)) := by
        intro i hi j hj hij
        have hxi : x.1 i = i := (Finset.mem_filter.mp hi).2
        have hxj : x.1 j = j := (Finset.mem_filter.mp hj).2
        have : ({i} : Finset (Fin 6)) = {j} := by simpa [orbX, hxi, hxj] using hij
        exact Finset.singleton_injective this
      calc 2 ≤ (Finset.univ.filter (fun i : Fin 6 => x.1 i = i)).card := hxfix
        _ = ((Finset.univ.filter (fun i : Fin 6 => x.1 i = i)).image orbX).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (OrbsX.filter (fun O => O.card = 1)).card := Finset.card_le_card hFsub
    have hle2 : ∀ O ∈ OrbsX, O.card ≤ 2 := by
      intro O hO; rcases Finset.mem_image.mp hO with ⟨i, _, rfl⟩; exact Finset.card_le_two
    have hsum_le : ∑ O ∈ OrbsX, O.card ≤
        (OrbsX.filter (fun O => O.card = 1)).card + 2 * (OrbsX.filter (fun O => ¬ O.card = 1)).card := by
      rw [← Finset.sum_filter_add_sum_filter_not OrbsX (fun O => O.card = 1)]
      have h1 : ∑ O ∈ OrbsX.filter (fun O => O.card = 1), O.card =
          (OrbsX.filter (fun O => O.card = 1)).card := by
        rw [Finset.sum_congr rfl (fun O hO => (Finset.mem_filter.mp hO).2), Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ O ∈ OrbsX.filter (fun O => ¬ O.card = 1), O.card ≤
          2 * (OrbsX.filter (fun O => ¬ O.card = 1)).card := by
        calc ∑ O ∈ OrbsX.filter (fun O => ¬ O.card = 1), O.card
            ≤ ∑ _O ∈ OrbsX.filter (fun O => ¬ O.card = 1), 2 :=
              Finset.sum_le_sum (fun O hO => hle2 O (Finset.mem_filter.mp hO).1)
          _ = 2 * (OrbsX.filter (fun O => ¬ O.card = 1)).card := by simp [mul_comm]
      omega
    have htot := card_filter_add_not OrbsX (fun O => O.card = 1)
    omega
  -- Since |OrbsX| ≥ 4 > 3 ≥ |My|, some O ∈ OrbsX is disjoint from My!
  have hex_O : ∃ O ∈ OrbsX, Disjoint O My := by
    by_contra hall; push Not at hall
    have hsub : OrbsX ⊆ My.image orbX := by
      intro O hO
      have hnotdisj := hall O hO
      rw [Finset.not_disjoint_iff] at hnotdisj
      rcases hnotdisj with ⟨z, hzO, hzMy⟩
      rcases Finset.mem_image.mp hO with ⟨i, _, rfl⟩
      have heq : orbX z = orbX i := by
        simp only [orbX, Finset.mem_insert, Finset.mem_singleton] at hzO
        ext w; simp only [orbX, Finset.mem_insert, Finset.mem_singleton]
        rcases hzO with rfl | rfl
        · rfl
        · rw [hinv_x]; exact or_comm
      exact Finset.mem_image.mpr ⟨z, hzMy, heq⟩
    have hle := Finset.card_le_card hsub
    have him := Finset.card_image_le (s := My) (f := orbX)
    omega
  rcases hex_O with ⟨O, hO, hOdisj⟩
  rcases Finset.mem_image.mp hO with ⟨i0, _, rfl⟩
  -- Every g ∈ closure {x, y} preserves orbX i0!
  have hpres : ∀ g ∈ Subgroup.closure ({x, y} : Set (alternatingGroup (Fin 6))),
      ∀ z ∈ orbX i0, g.1 z ∈ orbX i0 := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ => ∀ z ∈ orbX i0, g.1 z ∈ orbX i0)
      ?_ ?_ ?_ ?_ hg
    · rintro g (rfl | rfl) z hz
      · simp only [orbX, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (hinv_x i0)
      · have hnotMy : z ∉ My := Finset.disjoint_left.mp hOdisj hz
        simp only [My, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotMy
        rwa [hnotMy]
    · intro z hz; exact hz
    · intro a b _ _ ha hb z hz; exact ha _ (hb z hz)
    · intro a _ ha z hz
      -- Finite permutation preserving finite set orbX i0 also preserves it under a⁻¹!
      have himg : (orbX i0).image a.1 = orbX i0 := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ a.1.injective])
        intro w hw; rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩; exact ha u hu
      have hz' : z ∈ (orbX i0).image a.1 := by rw [himg]; exact hz
      rcases Finset.mem_image.mp hz' with ⟨u, hu, huz⟩
      have : a.1⁻¹ z = u := by rw [← huz]; exact a.1.symm_apply_apply u
      simpa [this] using hu
  intro htop
  -- Pick j0 ∉ orbX i0 and k0 ∉ {i0, j0}; the 3-cycle (i0 j0 k0) ∈ A_6 maps i0 ↦ j0 ∉ orbX i0!
  have hex_j : ∃ j0 : Fin 6, j0 ∉ orbX i0 := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show Finset.univ ⊆ orbX i0 from fun z _ => hall z)
    have hle2 : (orbX i0).card ≤ 2 := Finset.card_le_two
    simp at hle; omega
  rcases hex_j with ⟨j0, hj0⟩
  have hij : i0 ≠ j0 := fun h => hj0 (by rw [← h]; simp [orbX])
  have hex_k : ∃ k0 : Fin 6, k0 ≠ i0 ∧ k0 ≠ j0 := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin 6)) ⊆ {i0, j0} := by
      intro z _; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : z = i0
      · exact Or.inl h
      · exact Or.inr (hall z h)
    have hle := Finset.card_le_card hsub
    have hle2 : ({i0, j0} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
    simp at hle; omega
  rcases hex_k with ⟨k0, hki, hkj⟩
  let cyc : alternatingGroup (Fin 6) :=
    ⟨Equiv.swap i0 j0 * Equiv.swap j0 k0, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hij,
        Equiv.Perm.sign_swap hkj.symm]; rfl⟩
  have hcyc_mem : cyc ∈ Subgroup.closure ({x, y} : Set (alternatingGroup (Fin 6))) := by
    rw [htop]; trivial
  have hmove := hpres cyc hcyc_mem i0 (by simp [orbX])
  have hval : cyc.1 i0 = j0 := by
    simp [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hki.symm]
  rw [hval] at hmove
  exact hj0 hmove

/-- Helper: one matching on `Fin 6` encoded as a 6-tuple function `Fin 6 → Fin 6`. -/
private def mkF6 (v0 v1 v2 v3 v4 v5 : Fin 6) : Fin 6 → Fin 6
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5

/-- The six explicit synthematic totals (`1`-factorizations) of `K_6`. -/
private def total6 : Fin 6 → List (Fin 6 → Fin 6)
  | 0 => [mkF6 1 0 3 2 5 4, mkF6 2 4 0 5 1 3, mkF6 3 5 4 0 2 1, mkF6 4 3 5 1 0 2, mkF6 5 2 1 4 3 0]
  | 1 => [mkF6 1 0 3 2 5 4, mkF6 2 5 0 4 3 1, mkF6 3 4 5 0 1 2, mkF6 4 2 1 5 0 3, mkF6 5 3 4 1 2 0]
  | 2 => [mkF6 1 0 4 5 2 3, mkF6 2 3 0 1 5 4, mkF6 3 4 5 0 1 2, mkF6 4 5 3 2 0 1, mkF6 5 2 1 4 3 0]
  | 3 => [mkF6 1 0 4 5 2 3, mkF6 2 5 0 4 3 1, mkF6 3 2 1 0 5 4, mkF6 4 3 5 1 0 2, mkF6 5 4 3 2 1 0]
  | 4 => [mkF6 1 0 5 4 3 2, mkF6 2 3 0 1 5 4, mkF6 3 5 4 0 2 1, mkF6 4 2 1 5 0 3, mkF6 5 4 3 2 1 0]
  | 5 => [mkF6 1 0 5 4 3 2, mkF6 2 4 0 5 1 3, mkF6 3 2 1 0 5 4, mkF6 4 5 3 2 0 1, mkF6 5 3 4 1 2 0]

private def eqF6 (f g : Fin 6 → Fin 6) : Bool :=
  (f 0 == g 0) && (f 1 == g 1) && (f 2 == g 2) && (f 3 == g 3) && (f 4 == g 4) && (f 5 == g 5)

private lemma eqF6_iff (f g : Fin 6 → Fin 6) : eqF6 f g = true ↔ f = g := by
  simp only [eqF6, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; funext i; fin_cases i <;> simp [h]
  · intro h; subst h; simp

private def conjF6 (σ : Equiv.Perm (Fin 6)) (f : Fin 6 → Fin 6) : Fin 6 → Fin 6 :=
  fun i => σ (f (σ⁻¹ i))

private def mapsTotal (σ : Equiv.Perm (Fin 6)) (k j : Fin 6) : Prop :=
  ∀ f : Fin 6 → Fin 6, f ∈ total6 k ↔ conjF6 σ f ∈ total6 j

private lemma total6_distinct : ∀ k j : Fin 6, k ≠ j → ¬ (∀ f, f ∈ total6 k ↔ f ∈ total6 j) := by
  intro k j hne h
  have hdec : ∀ a b : Fin 6, a ≠ b →
      (total6 a).all (fun f => (total6 b).any (fun g => eqF6 f g)) = false := by decide
  have hf := hdec k j hne
  have ht : (total6 k).all (fun f => (total6 j).any (fun g => eqF6 f g)) = true := by
    rw [List.all_eq_true]
    intro f hfmem
    rw [List.any_eq_true]
    exact ⟨f, (h f).mp hfmem, (eqF6_iff f f).mpr rfl⟩
  rw [ht] at hf; exact absurd hf (by decide)

/-- Every transposition `swap a b` permutes the 6 synthematic totals. -/
private lemma swap_mapsTotal (a b k : Fin 6) :
    ∃ j : Fin 6, mapsTotal (Equiv.swap a b) k j := by
  have hcheck : ∀ a b k : Fin 6,
      (List.finRange 6).any (fun j =>
        (total6 k).all (fun f =>
          (total6 j).any (fun g => eqF6 (fun i => Equiv.swap a b (f (Equiv.swap a b i))) g))) = true := by
    decide
  have h1 := hcheck a b k
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨j, _, hj⟩
  refine ⟨j, fun f => ?_⟩
  have hfwd : ∀ f ∈ total6 k, conjF6 (Equiv.swap a b) f ∈ total6 j := by
    intro f hf
    rw [List.all_eq_true] at hj
    have h2 := hj f hf
    rw [List.any_eq_true] at h2
    rcases h2 with ⟨g, hg, hfg⟩
    have heq : conjF6 (Equiv.swap a b) f = g := by
      rw [← (eqF6_iff _ _).mp hfg]; rfl
    rwa [heq]
  constructor
  · exact hfwd f
  · intro hcf
    -- Since swap is an involution and total6 k, total6 j both have 5 distinct elements, bijective!
    have hnodup : ∀ r : Fin 6, (total6 r).Nodup := by
      intro r; fin_cases r <;> decide
    have hlen : ∀ r : Fin 6, (total6 r).length = 5 := by
      intro r; fin_cases r <;> rfl
    have hinj : Function.Injective (conjF6 (Equiv.swap a b)) := by
      intro f₁ f₂ heq
      funext i
      have e := congrFun heq (Equiv.swap a b i)
      simp only [conjF6, Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_self] at e
      exact (Equiv.swap a b).injective e
    have hsub : ((total6 k).map (conjF6 (Equiv.swap a b))).toFinset ⊆ (total6 j).toFinset := by
      intro g hg
      rw [List.mem_toFinset, List.mem_map] at hg
      rcases hg with ⟨u, hu, rfl⟩
      exact List.mem_toFinset.mpr (hfwd u hu)
    have heq_fs : ((total6 k).map (conjF6 (Equiv.swap a b))).toFinset = (total6 j).toFinset := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [List.toFinset_card_of_nodup ((hnodup k).map hinj), List.length_map, hlen k,
        List.toFinset_card_of_nodup (hnodup j), hlen j]
    have hmem : conjF6 (Equiv.swap a b) f ∈ ((total6 k).map (conjF6 (Equiv.swap a b))).toFinset := by
      rw [heq_fs]; exact List.mem_toFinset.mpr hcf
    rw [List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨u, hu, huf⟩
    rwa [← hinj huf]

/-- Every permutation `σ ∈ S_6` permutes the 6 synthematic totals, defining `outerS6 : S_6 →* S_6`. -/
private lemma perm_mapsTotal (σ : Equiv.Perm (Fin 6)) (k : Fin 6) :
    ∃! j : Fin 6, mapsTotal σ k j := by
  have hex : ∀ σ : Equiv.Perm (Fin 6), ∀ k : Fin 6, ∃ j : Fin 6, mapsTotal σ k j := by
    intro σ
    refine Equiv.Perm.swap_induction_on σ ?_ ?_
    · intro k; exact ⟨k, fun f => by
        have : conjF6 1 f = f := by funext i; rfl
        rw [this]⟩
    · intro τ a b _ ih k
      obtain ⟨j₁, hj₁⟩ := ih k
      obtain ⟨j₂, hj₂⟩ := swap_mapsTotal a b j₁
      refine ⟨j₂, fun f => ?_⟩
      have hcomp : conjF6 (Equiv.swap a b * τ) f = conjF6 (Equiv.swap a b) (conjF6 τ f) := by
        funext i; simp [conjF6, Equiv.Perm.mul_apply, mul_inv_rev]
      rw [hcomp, ← hj₂, ← hj₁]
  obtain ⟨j, hj⟩ := hex σ k
  refine ⟨j, hj, fun j' hj' => ?_⟩
  by_contra hne
  apply total6_distinct j j' (Ne.symm hne)
  intro g
  have hinv : conjF6 σ (conjF6 σ⁻¹ g) = g := by
    funext i; simp [conjF6]
  have h1 := hj (conjF6 σ⁻¹ g)
  have h2 := hj' (conjF6 σ⁻¹ g)
  rw [hinv] at h1 h2
  exact h1.symm.trans h2

/-- Explicit outer automorphism `outerS6 : S_6 →* S_6` via conjugation on the 6 synthematic totals. -/
private noncomputable def outerS6 : Equiv.Perm (Fin 6) →* Equiv.Perm (Fin 6) where
  toFun σ :=
    { toFun := fun k => Classical.choose (perm_mapsTotal σ k)
      invFun := fun k => Classical.choose (perm_mapsTotal σ⁻¹ k)
      left_inv := fun k => by
        set j := Classical.choose (perm_mapsTotal σ k)
        have hj : mapsTotal σ k j := (Classical.choose_spec (perm_mapsTotal σ k)).1
        have hback : mapsTotal σ⁻¹ j k := fun f => by
          have h1 := hj (conjF6 σ⁻¹ f)
          have h2 : conjF6 σ (conjF6 σ⁻¹ f) = f := by funext i; simp [conjF6]
          rw [h2] at h1; exact h1.symm
        exact ((Classical.choose_spec (perm_mapsTotal σ⁻¹ j)).2 k hback).symm
      right_inv := fun k => by
        set j := Classical.choose (perm_mapsTotal σ⁻¹ k)
        have hj : mapsTotal σ⁻¹ k j := (Classical.choose_spec (perm_mapsTotal σ⁻¹ k)).1
        have hfwd : mapsTotal σ j k := fun f => by
          have h1 := hj (conjF6 σ f)
          have h2 : conjF6 σ⁻¹ (conjF6 σ f) = f := by funext i; simp [conjF6]
          rw [h2] at h1; exact h1.symm
        exact ((Classical.choose_spec (perm_mapsTotal σ j)).2 k hfwd).symm }
  map_one' := by
    apply Equiv.ext; intro k
    have h1 : mapsTotal 1 k k := fun f => by
      have : conjF6 1 f = f := by funext i; rfl
      rw [this]
    exact ((Classical.choose_spec (perm_mapsTotal 1 k)).2 k h1).symm
  map_mul' σ τ := by
    apply Equiv.ext; intro k
    set j₁ := Classical.choose (perm_mapsTotal τ k)
    set j₂ := Classical.choose (perm_mapsTotal σ j₁)
    have hj₁ : mapsTotal τ k j₁ := (Classical.choose_spec (perm_mapsTotal τ k)).1
    have hj₂ : mapsTotal σ j₁ j₂ := (Classical.choose_spec (perm_mapsTotal σ j₁)).1
    have hmul : mapsTotal (σ * τ) k j₂ := fun f => by
      have hcomp : conjF6 (σ * τ) f = conjF6 σ (conjF6 τ f) := by
        funext i; simp [conjF6, Equiv.Perm.mul_apply, mul_inv_rev]
      rw [hcomp, ← hj₂, ← hj₁]
    exact ((Classical.choose_spec (perm_mapsTotal (σ * τ) k)).2 j₂ hmul).symm

private lemma outerS6_apply_eq (σ : Equiv.Perm (Fin 6)) (k j : Fin 6) (h : mapsTotal σ k j) :
    outerS6 σ k = j :=
  ((Classical.choose_spec (perm_mapsTotal σ k)).2 j h).symm

/-- `outerS6` maps `A_6` into `A_6` (preserves sign) and is injective on `A_6`. -/
private lemma outerS6_preserves_A6 (x : alternatingGroup (Fin 6)) :
    outerS6 x.1 ∈ alternatingGroup (Fin 6) := by
  -- Every swap maps to a product of 3 disjoint transpositions (sign = -1); hence sign(outerS6 σ) = sign σ!
  have hsign : ∀ σ : Equiv.Perm (Fin 6), Equiv.Perm.sign (outerS6 σ) = Equiv.Perm.sign σ := by
    -- Check on a single swap `(0 1)`: every swap is conjugate to `(0 1)`, so all swaps have same sign!
    have h01 : Equiv.Perm.sign (outerS6 (Equiv.swap (0 : Fin 6) 1)) = -1 := by
      -- Check outerS6 (swap 0 1) explicitly on 0..5:
      have hm : ∀ k : Fin 6, ∃ j : Fin 6, mapsTotal (Equiv.swap 0 1) k j := swap_mapsTotal 0 1
      have htab : outerS6 (Equiv.swap (0 : Fin 6) 1) =
          Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 := by
        have hstep : ∀ k j : Fin 6,
            (total6 k).all (fun f =>
              (total6 j).any (fun g => eqF6 (fun i => Equiv.swap 0 1 (f (Equiv.swap 0 1 i))) g)) = true →
            outerS6 (Equiv.swap 0 1) k = j := by
          intro k j hchk
          -- By uniqueness of swap_mapsTotal, j must equal outerS6 (swap 0 1) k!
          set j0 := outerS6 (Equiv.swap 0 1) k
          have hj0 : mapsTotal (Equiv.swap 0 1) k j0 :=
            (Classical.choose_spec (perm_mapsTotal (Equiv.swap 0 1) k)).1
          by_contra hne
          apply total6_distinct j0 j hne
          intro g
          have hsub : ∀ u ∈ total6 j0, u ∈ total6 j := by
            intro u hu
            have hf : conjF6 (Equiv.swap 0 1) u ∈ total6 k := by
              have hinv : conjF6 (Equiv.swap 0 1) (conjF6 (Equiv.swap 0 1) u) = u := by
                funext i; simp [conjF6]
              exact (hj0 _).mpr (by rwa [hinv])
            rw [List.all_eq_true] at hchk
            have h2 := hchk _ hf
            rw [List.any_eq_true] at h2
            rcases h2 with ⟨w, hw, hweq⟩
            have heq : u = w := by
              have h3 := (eqF6_iff _ _).mp hweq
              have hinv : (fun i => Equiv.swap 0 1 (conjF6 (Equiv.swap 0 1) u (Equiv.swap 0 1 i))) = u := by
                funext i; simp [conjF6]
              rw [hinv] at h3; exact h3
            rwa [heq]
          have hnodup : ∀ r : Fin 6, (total6 r).Nodup := by intro r; fin_cases r <;> decide
          have hlen : ∀ r : Fin 6, (total6 r).length = 5 := by intro r; fin_cases r <;> rfl
          have heq_fs : (total6 j0).toFinset = (total6 j).toFinset := by
            refine Finset.eq_of_subset_of_card_le
              (fun u hu => List.mem_toFinset.mpr (hsub u (List.mem_toFinset.mp hu))) ?_
            rw [List.toFinset_card_of_nodup (hnodup j0), List.toFinset_card_of_nodup (hnodup j),
              hlen j0, hlen j]
          rw [← List.mem_toFinset, ← List.mem_toFinset, heq_fs]
        set p0 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
        apply Equiv.ext; intro k; fin_cases k
        · change outerS6 (Equiv.swap 0 1) 0 = p0 0
          rw [hstep 0 1 (by decide)]; decide
        · change outerS6 (Equiv.swap 0 1) 1 = p0 1
          rw [hstep 1 0 (by decide)]; decide
        · change outerS6 (Equiv.swap 0 1) 2 = p0 2
          rw [hstep 2 3 (by decide)]; decide
        · change outerS6 (Equiv.swap 0 1) 3 = p0 3
          rw [hstep 3 2 (by decide)]; decide
        · change outerS6 (Equiv.swap 0 1) 4 = p0 4
          rw [hstep 4 5 (by decide)]; decide
        · change outerS6 (Equiv.swap 0 1) 5 = p0 5
          rw [hstep 5 4 (by decide)]; decide
      rw [htab, map_mul, map_mul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)]
      rfl
    intro σ
    refine Equiv.Perm.swap_induction_on σ (by simp) ?_
    intro τ a b hab ih
    rw [map_mul, map_mul, map_mul, ih]
    -- Every swap (a b) is conjugate to (0 1) in S_6!
    have hconj_swap : ∃ π : Equiv.Perm (Fin 6), Equiv.swap a b = π * Equiv.swap 0 1 * π⁻¹ := by
      have hex : ∃ π : Equiv.Perm (Fin 6), π 0 = a ∧ π 1 = b := by
        let π1 := Equiv.swap (0 : Fin 6) a
        let b' := π1⁻¹ b
        have hb'0 : b' ≠ 0 := fun h => hab.symm (by
          have := congrArg π1 h; simpa [b', π1] using this)
        let π2 := Equiv.swap (1 : Fin 6) b'
        refine ⟨π1 * π2, ?_, ?_⟩
        · simp [Equiv.Perm.mul_apply, π2, π1, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 6) ≠ 1) hb'0.symm]
        · simp [Equiv.Perm.mul_apply, π2, b']
      rcases hex with ⟨π, hπ0, hπ1⟩
      refine ⟨π, ?_⟩
      apply Equiv.ext; intro i
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      by_cases hi : i = a
      · subst hi; simp only [↓reduceIte]; rw [← hπ0, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.swap_apply_left, hπ1]
      · by_cases hi2 : i = b
        · subst hi2; simp only [hi, ↓reduceIte]; rw [← hπ1, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
            Equiv.swap_apply_right, hπ0]
        · simp only [hi, hi2, ↓reduceIte]
          have h1 : π⁻¹ i ≠ 0 := fun h => hi (by rw [← hπ0, ← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
          have h2 : π⁻¹ i ≠ 1 := fun h => hi2 (by rw [← hπ1, ← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rcases hconj_swap with ⟨π, hπ⟩
    congr 1
    simp only [hπ, map_mul, map_inv, h01, Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1)]
    have h1 : Equiv.Perm.sign (outerS6 π) * (-1) * (Equiv.Perm.sign (outerS6 π))⁻¹ = -1 := by
      rw [mul_comm _ (-1), mul_assoc, mul_inv_cancel, mul_one]
    have h2 : Equiv.Perm.sign π * (-1) * (Equiv.Perm.sign π)⁻¹ = -1 := by
      rw [mul_comm _ (-1), mul_assoc, mul_inv_cancel, mul_one]
    rw [h1, h2]
  rw [Equiv.Perm.mem_alternatingGroup, hsign x.1]
  exact x.2

/-- `A_6` admits no `(2, 3)`-generating pair. -/
private lemma a6_not_23_generated (x y : alternatingGroup (Fin 6))
    (hx2 : x ^ 2 = 1) (hy3 : y ^ 3 = 1) :
    Subgroup.closure ({x, y} : Set (alternatingGroup (Fin 6))) ≠ ⊤ := by
  by_cases hyfix : 3 ≤ (Finset.univ.filter (fun i : Fin 6 => y.1 i = i)).card
  · exact a6_not_gen_of_many_fixed x y hx2 hyfix
  · -- Otherwise y has order 3 and fixes < 3 points, so y fixes 0 points (a double 3-cycle)!
    have hy0 : ∀ i : Fin 6, y.1 i ≠ i := by
      have h3 : ∀ i : Fin 6, y.1 (y.1 (y.1 i)) = i := by
        intro i
        have h : y.1 * y.1 * y.1 = 1 := by
          have := congrArg Subtype.val hy3; simpa [pow_succ, sq] using this
        exact congrFun (congrArg DFunLike.coe h) i
      set F := Finset.univ.filter (fun i : Fin 6 => y.1 i = i)
      set M := Finset.univ.filter (fun i : Fin 6 => y.1 i ≠ i)
      have hFM : F.card + M.card = 6 := by
        have := card_filter_add_not (Finset.univ : Finset (Fin 6)) (fun i => y.1 i = i)
        simpa [F, M] using this
      have h3M : 3 ∣ M.card := by
        let orbY (i : Fin 6) : Finset (Fin 6) := {i, y.1 i, y.1 (y.1 i)}
        have h3size : ∀ i ∈ M, (orbY i).card = 3 := by
          intro i hi
          have hne : y.1 i ≠ i := (Finset.mem_filter.mp hi).2
          have hne2 : y.1 (y.1 i) ≠ i := fun h => hne (by
            have := congrArg y.1 h; rw [h3] at this; exact this.symm)
          have hne3 : y.1 (y.1 i) ≠ y.1 i := fun h => hne (y.1.injective h)
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne3.symm]
          · simp [hne.symm, hne2.symm]
        set OrbsY := M.image orbY
        have hU : OrbsY.biUnion id = M := by
          ext i; simp only [Finset.mem_biUnion, id_eq, OrbsY, Finset.mem_image]
          constructor
          · rintro ⟨O, ⟨j, hj, rfl⟩, hiO⟩
            simp only [orbY, Finset.mem_insert, Finset.mem_singleton] at hiO
            have hjne : y.1 j ≠ j := (Finset.mem_filter.mp hj).2
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hiO with rfl | rfl | rfl
            · exact hjne
            · intro h; exact hjne (y.1.injective h)
            · intro h; rw [h3] at h; exact hjne ((congrArg y.1 h).trans (h3 j))
          · intro hi; exact ⟨orbY i, ⟨i, hi, rfl⟩, by simp [orbY]⟩
        have hdisj : (OrbsY : Set (Finset (Fin 6))).PairwiseDisjoint id := by
          intro O₁ hO₁ O₂ hO₂ hne
          rcases Finset.mem_image.mp hO₁ with ⟨i₁, _, rfl⟩
          rcases Finset.mem_image.mp hO₂ with ⟨i₂, _, rfl⟩
          change Disjoint (orbY i₁) (orbY i₂)
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [orbY, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          have hcyc : ∀ a : Fin 6, orbY (y.1 a) = orbY a := fun a => by
            ext w; simp only [orbY, Finset.mem_insert, Finset.mem_singleton, h3]; tauto
          have h1 : orbY z = orbY i₁ := by
            rcases hz1 with rfl | rfl | rfl
            · rfl
            · exact hcyc i₁
            · rw [hcyc, hcyc]
          have h2 : orbY z = orbY i₂ := by
            rcases hz2 with rfl | rfl | rfl
            · rfl
            · exact hcyc i₂
            · rw [hcyc, hcyc]
          exact hne (h1.symm.trans h2)
        have hsum : M.card = ∑ O ∈ OrbsY, O.card := by
          have hc := Finset.card_biUnion hdisj; rwa [hU] at hc
        have h3eq : ∑ O ∈ OrbsY, O.card = ∑ _O ∈ OrbsY, 3 :=
          Finset.sum_congr rfl fun O hO => by
            rcases Finset.mem_image.mp hO with ⟨i, hi, rfl⟩; exact h3size i hi
        rw [hsum, h3eq, Finset.sum_const, smul_eq_mul, mul_comm]
        exact dvd_mul_right 3 _
      have hF0 : F.card = 0 := by rcases h3M with ⟨k, hk⟩; omega
      intro i hi
      have : 0 < F.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      omega
    -- Conjugate y to y0 = (0 1 2)(3 4 5) in S_6!
    set y0 : Equiv.Perm (Fin 6) :=
      Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 3 4 * Equiv.swap 4 5)
    have hconj_y0 : ∃ π : Equiv.Perm (Fin 6), y.1 = π * y0 * π⁻¹ := by
      have h3 : ∀ i : Fin 6, y.1 (y.1 (y.1 i)) = i := by
        intro i; have h : y.1 * y.1 * y.1 = 1 := by
          have := congrArg Subtype.val hy3; simpa [pow_succ, sq] using this
        exact congrFun (congrArg DFunLike.coe h) i
      set a1 := y.1 0
      set a2 := y.1 a1
      have ha10 : a1 ≠ 0 := hy0 0
      have ha20 : a2 ≠ 0 := fun h => ha10 (by
        have := congrArg y.1 h; rw [h3] at this; exact this.symm)
      have ha21 : a2 ≠ a1 := fun h => ha10 (y.1.injective h)
      have hex_b : ∃ b0 : Fin 6, b0 ≠ 0 ∧ b0 ≠ a1 ∧ b0 ≠ a2 := by
        by_contra h; push Not at h
        have hsub : (Finset.univ : Finset (Fin 6)) ⊆ {0, a1, a2} := by
          intro z _; simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : z = 0; · exact Or.inl h1
          by_cases h2 : z = a1; · exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr (h z h1 h2))
        have hle := Finset.card_le_card hsub
        have hle3 : ({0, a1, a2} : Finset (Fin 6)).card ≤ 3 := by
          calc ({0, a1, a2} : Finset (Fin 6)).card ≤ ({a1, a2} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := by linarith [Finset.card_le_two (a := a1) (b := a2)]
            _ = 3 := rfl
        simp at hle; omega
      rcases hex_b with ⟨b0, hb00, hb01, hb02⟩
      set b1 := y.1 b0
      set b2 := y.1 b1
      have hb1b0 : b1 ≠ b0 := hy0 b0
      have hb2b0 : b2 ≠ b0 := fun h => hb1b0 (by
        have := congrArg y.1 h; rw [h3] at this; exact this.symm)
      have hb2b1 : b2 ≠ b1 := fun h => hb1b0 (y.1.injective h)
      have hb1_ne : b1 ≠ 0 ∧ b1 ≠ a1 ∧ b1 ≠ a2 :=
        ⟨fun h => hb02 (y.1.injective (by change b1 = y.1 a2; rw [h]; exact (h3 0).symm)),
         fun h => hb00 (y.1.injective h),
         fun h => hb01 (y.1.injective h)⟩
      have hb2_ne : b2 ≠ 0 ∧ b2 ≠ a1 ∧ b2 ≠ a2 :=
        ⟨fun h => hb1_ne.2.2 (y.1.injective (by change b2 = y.1 a2; rw [h]; exact (h3 0).symm)),
         fun h => hb1_ne.1 (y.1.injective h),
         fun h => hb1_ne.2.1 (y.1.injective h)⟩
      let f : Fin 6 → Fin 6 := mkF6 0 a1 a2 b0 b1 b2
      have hfinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f, mkF6] at hij ⊢ <;>
          exact absurd hij (by tauto)
      let π : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      have hy0_vals : y0 0 = 1 ∧ y0 1 = 2 ∧ y0 2 = 0 ∧ y0 3 = 4 ∧ y0 4 = 5 ∧ y0 5 = 3 := by decide
      refine ⟨π, ?_⟩
      apply Equiv.ext; intro z
      obtain ⟨k, rfl⟩ := π.surjective z
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      fin_cases k <;> simp [π, f, mkF6, hy0_vals, a1, a2, b1, b2, h3]
    rcases hconj_y0 with ⟨π, hπ⟩
    -- Check that outerS6 y0 fixes {1, 2, 5} (at least 3 fixed points)!
    have hy0_fix : 3 ≤ (Finset.univ.filter (fun i : Fin 6 => outerS6 y0 i = i)).card := by
      have hstep : ∀ k : Fin 6,
          (total6 k).all (fun f =>
            (total6 k).any (fun g => eqF6 (fun i => y0 (f (y0⁻¹ i))) g)) = true →
          outerS6 y0 k = k := by
        intro k hchk
        set j0 := outerS6 y0 k
        have hj0 : mapsTotal y0 k j0 := (Classical.choose_spec (perm_mapsTotal y0 k)).1
        by_contra hne
        apply total6_distinct j0 k hne
        intro g
        have hsub : ∀ u ∈ total6 j0, u ∈ total6 k := by
          intro u hu
          have hf : conjF6 y0⁻¹ u ∈ total6 k := by
            have hinv : conjF6 y0 (conjF6 y0⁻¹ u) = u := by funext i; simp [conjF6]
            exact (hj0 _).mpr (by rwa [hinv])
          rw [List.all_eq_true] at hchk
          have h2 := hchk _ hf
          rw [List.any_eq_true] at h2
          rcases h2 with ⟨w, hw, hweq⟩
          have heq : u = w := by
            have h3 := (eqF6_iff _ _).mp hweq
            have hinv : (fun i => y0 (conjF6 y0⁻¹ u (y0⁻¹ i))) = u := by funext i; simp [conjF6]
            rw [hinv] at h3; exact h3
          rwa [heq]
        have hnodup : ∀ r : Fin 6, (total6 r).Nodup := by intro r; fin_cases r <;> decide
        have hlen : ∀ r : Fin 6, (total6 r).length = 5 := by intro r; fin_cases r <;> rfl
        have heq_fs : (total6 j0).toFinset = (total6 k).toFinset := by
          refine Finset.eq_of_subset_of_card_le
            (fun u hu => List.mem_toFinset.mpr (hsub u (List.mem_toFinset.mp hu))) ?_
          rw [List.toFinset_card_of_nodup (hnodup j0), List.toFinset_card_of_nodup (hnodup k),
            hlen j0, hlen k]
        rw [← List.mem_toFinset, ← List.mem_toFinset, heq_fs]
      have hf1 : outerS6 y0 1 = 1 := hstep 1 (by decide)
      have hf2 : outerS6 y0 2 = 2 := hstep 2 (by decide)
      have hf5 : outerS6 y0 5 = 5 := hstep 5 (by decide)
      have hsub : ({1, 2, 5} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun i : Fin 6 => outerS6 y0 i = i) := by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [hf1, hf2, hf5]
      calc 3 = ({1, 2, 5} : Finset (Fin 6)).card := by decide
        _ ≤ _ := Finset.card_le_card hsub
    -- Restrict outerS6 to A_6 →* A_6: it is injective (hence surjective on finite A_6)!
    let outerA6 : alternatingGroup (Fin 6) →* alternatingGroup (Fin 6) :=
      { toFun := fun g => ⟨outerS6 g.1, outerS6_preserves_A6 g⟩
        map_one' := Subtype.ext (map_one outerS6)
        map_mul' := fun a b => Subtype.ext (map_mul outerS6 a.1 b.1) }
    have houterA6_surj : Function.Surjective outerA6 := by
      have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
      have hinj : Function.Injective outerA6 := by
        rw [injective_iff_map_eq_one]
        intro g hg
        have hker : g ∈ outerA6.ker := hg
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal outerA6.ker with hbot | htop
        · rw [hbot, Subgroup.mem_bot] at hker; exact hker
        · exfalso
          -- Show outerS6 y0 ≠ 1 (y0 ∈ A_6)!
          have hy0A6 : y0 ∈ alternatingGroup (Fin 6) := by
            rw [Equiv.Perm.mem_alternatingGroup]
            simp only [y0, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1),
              Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 2),
              Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 4),
              Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)]; rfl
          have h1 : outerA6 ⟨y0, hy0A6⟩ = 1 := by
            have : (⟨y0, hy0A6⟩ : alternatingGroup (Fin 6)) ∈ outerA6.ker := by rw [htop]; trivial
            exact this
          have h0 : outerS6 y0 0 = 0 := congrFun (congrArg DFunLike.coe (congrArg Subtype.val h1)) 0
          -- Yet y0 maps T0 to T4 ≠ T0!
          have hm04 : (total6 0).all (fun f =>
              (total6 4).any (fun g => eqF6 (fun i => y0 (f (y0⁻¹ i))) g)) = true := by decide
          have hj0 : mapsTotal y0 0 0 := by
            have := (Classical.choose_spec (perm_mapsTotal y0 0)).1
            change mapsTotal y0 0 (outerS6 y0 0) at this
            rwa [h0] at this
          apply total6_distinct 0 4 (by decide)
          intro g
          have hsub : ∀ u ∈ total6 0, u ∈ total6 4 := by
            intro u hu
            have hf : conjF6 y0⁻¹ u ∈ total6 0 := by
              have hinv : conjF6 y0 (conjF6 y0⁻¹ u) = u := by funext i; simp [conjF6]
              exact (hj0 _).mpr (by rwa [hinv])
            rw [List.all_eq_true] at hm04
            have h2 := hm04 _ hf
            rw [List.any_eq_true] at h2
            rcases h2 with ⟨w, hw, hweq⟩
            have heq : u = w := by
              have h3 := (eqF6_iff _ _).mp hweq
              have hinv : (fun i => y0 (conjF6 y0⁻¹ u (y0⁻¹ i))) = u := by funext i; simp [conjF6]
              rw [hinv] at h3; exact h3
            rwa [heq]
          have hnodup : ∀ r : Fin 6, (total6 r).Nodup := by intro r; fin_cases r <;> decide
          have hlen : ∀ r : Fin 6, (total6 r).length = 5 := by intro r; fin_cases r <;> rfl
          have heq_fs : (total6 0).toFinset = (total6 4).toFinset := by
            refine Finset.eq_of_subset_of_card_le
              (fun u hu => List.mem_toFinset.mpr (hsub u (List.mem_toFinset.mp hu))) ?_
            rw [List.toFinset_card_of_nodup (hnodup 0), List.toFinset_card_of_nodup (hnodup 4),
              hlen 0, hlen 4]
          rw [← List.mem_toFinset, ← List.mem_toFinset, heq_fs]
      exact Finite.injective_iff_surjective.mp hinj
    -- Apply a6_not_gen_of_many_fixed to (outerA6 x, outerA6 y)!
    have hout_yfix : 3 ≤ (Finset.univ.filter (fun i : Fin 6 => (outerA6 y).1 i = i)).card := by
      have hconj : (outerA6 y).1 = outerS6 π * outerS6 y0 * (outerS6 π)⁻¹ := by
        change outerS6 y.1 = _; rw [hπ, map_mul, map_mul, map_inv]
      rw [hconj]
      have hcard_eq : (Finset.univ.filter (fun i : Fin 6 =>
          (outerS6 π * outerS6 y0 * (outerS6 π)⁻¹) i = i)).card =
          (Finset.univ.filter (fun i : Fin 6 => outerS6 y0 i = i)).card := by
        refine Finset.card_bij (fun i _ => (outerS6 π)⁻¹ i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          apply (outerS6 π).injective
          simpa [Equiv.Perm.mul_apply] using hi
        · intro i _ j _ hij; exact (outerS6 π)⁻¹.injective hij
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          refine ⟨outerS6 π j, ?_, Equiv.symm_apply_apply (outerS6 π) j⟩
          simp [Equiv.Perm.mul_apply, hj]
      rw [hcard_eq]; exact hy0_fix
    intro htop
    have hmap : (Subgroup.closure ({x, y} : Set (alternatingGroup (Fin 6)))).map outerA6 =
        Subgroup.closure ({outerA6 x, outerA6 y} : Set (alternatingGroup (Fin 6))) := by
      rw [MonoidHom.map_closure, Set.image_pair]
    have hout_top : Subgroup.closure ({outerA6 x, outerA6 y} : Set (alternatingGroup (Fin 6))) = ⊤ := by
      rw [← hmap, htop, eq_top_iff]
      intro z _
      obtain ⟨w, rfl⟩ := houterA6_surj z
      exact ⟨w, trivial, rfl⟩
    exact a6_not_gen_of_many_fixed (outerA6 x) (outerA6 y)
      (by rw [← map_pow, hx2, map_one]) hout_yfix hout_top

-- =============================================================================
-- Part 3 of Prop 5.4: PSL_2(𝔽_7) is not a quotient of GL_2(ℤ)
-- =============================================================================

/-- Size bound for `(2, 3, m)`-generated groups with `m ≤ 4`: `|closure {x, y}| ≤ 24`. -/
private lemma card_closure_23_le_24 {G : Type*} [Group G] [Fintype G]
    (x y : G) (hx2 : x ^ 2 = 1) (hy3 : y ^ 3 = 1)
    (hm : x * y = 1 ∨ (x * y) ^ 2 = 1 ∨ (x * y) ^ 3 = 1 ∨ (x * y) ^ 4 = 1) :
    Nat.card (Subgroup.closure ({x, y} : Set G)) ≤ 24 := by
  let : DecidableEq G := Classical.decEq G
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hx2)
  have hxx : x * x = 1 := by simpa [sq] using hx2
  have hyyy : y * y * y = 1 := by simpa [pow_succ, sq] using hy3
  have hyinv : y⁻¹ = y * y := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hyyy)
  -- Helper: if S : Finset G contains 1 and is closed under right mul by x and y, then closure {x, y} ⊆ S!
  have hbound : ∀ S : Finset G, (1 : G) ∈ S →
      (∀ s ∈ S, s * x ∈ S) → (∀ s ∈ S, s * y ∈ S) → S.card ≤ 24 →
      Nat.card (Subgroup.closure ({x, y} : Set G)) ≤ 24 := by
    intro S h1 hSx hSy hScard
    have hSy2 : ∀ s ∈ S, s * (y * y) ∈ S := fun s hs => by
      rw [← mul_assoc]; exact hSy _ (hSy s hs)
    have hcl_sub : ∀ g ∈ Subgroup.closure ({x, y} : Set G), g ∈ S := by
      intro g hg
      have hall : ∀ g ∈ Subgroup.closure ({x, y} : Set G), ∀ s ∈ S, s * g ∈ S := by
        intro g hg
        refine Subgroup.closure_induction (p := fun g _ => ∀ s ∈ S, s * g ∈ S)
          ?_ ?_ ?_ ?_ hg
        · rintro g (rfl | rfl) s hs
          · exact hSx s hs
          · exact hSy s hs
        · intro s hs; simpa using hs
        · intro a b _ _ ha hb s hs; rw [← mul_assoc]; exact hb _ (ha s hs)
        · -- Since x, y have finite order, every element a has finite order so a⁻¹ = a^(k-1).
          intro a ha ih s hs
          have hfin : ∃ k : ℕ, 0 < k ∧ a ^ k = 1 := by
            refine ⟨orderOf a, orderOf_pos a, pow_orderOf_eq_one a⟩
          rcases hfin with ⟨k, hkpos, hak⟩
          have hinv_eq : a⁻¹ = a ^ (k - 1) := by
            apply inv_eq_of_mul_eq_one_right
            rw [← pow_succ', Nat.sub_add_cancel hkpos]; exact hak
          rw [hinv_eq]
          clear hinv_eq hak hkpos
          induction (k - 1) generalizing s with
          | zero => simpa using hs
          | succ m ihm => rw [pow_succ, ← mul_assoc]; exact ih _ (ihm s hs)
      simpa using hall g hg 1 h1
    have : Fintype (Subgroup.closure ({x, y} : Set G)) := Fintype.ofFinite _
    let : DecidablePred (· ∈ Subgroup.closure ({x, y} : Set G)) := Classical.decPred _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact le_trans (Finset.card_le_card (fun g hg => hcl_sub g (Finset.mem_filter.mp hg).2)) hScard
  rcases hm with h1 | h2 | h3 | h4
  · -- m = 1: x = y⁻¹ => x = y = 1
    have hxy : y = x := by rw [← hxinv]; exact eq_inv_of_mul_eq_one_right h1
    have hx1 : x = 1 := by
      have : x * x * x = 1 := by rw [← hxy]; exact hyyy
      rw [hxx, one_mul] at this; exact this
    have hy1 : y = 1 := by rw [hxy, hx1]
    exact hbound {1} (by simp) (by simp [hx1]) (by simp [hy1]) (by simp)
  · -- m = 2: x*y*x*y = 1 => y*x = x*y²
    have hxy2 : x * y * x * y = 1 := by simpa [sq, mul_assoc] using h2
    have hyx : y * x = x * (y * y) := by
      calc y * x = (x * x) * y * x * (y * (y * y)) := by rw [hxx, one_mul, ← mul_assoc y, hyyy, mul_one]
        _ = x * (x * y * x * y) * (y * y) := by group
        _ = x * (y * y) := by rw [hxy2, mul_one]
    have hy2x : (y * y) * x = x * y := by
      calc (y * y) * x = y * (y * x) := by group
        _ = y * (x * (y * y)) := by rw [hyx]
        _ = (y * x) * (y * y) := by group
        _ = x * (y * y) * (y * y) := by rw [hyx]
        _ = x * (y * y * y) * y := by group
        _ = x * y := by rw [hyyy, mul_one]
    let S : Finset G := {1, y, y * y, x, x * y, x * (y * y)}
    refine hbound S (by simp [S]) ?_ ?_ ?_
    · intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp [hyx]
      · simp [hy2x]
      · simp [hxx]
      · right; right; left; calc x * y * x = x * (y * x) := by group
          _ = x * (x * (y * y)) := by rw [hyx]
          _ = y * y := by rw [← mul_assoc, hxx, one_mul]
      · right; left; calc x * (y * y) * x = x * ((y * y) * x) := by group
          _ = x * (x * y) := by rw [hy2x]
          _ = y := by rw [← mul_assoc, hxx, one_mul]
    · intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp [hyyy]
      · simp
      · right; right; right; right; right; group
      · right; right; right; left; calc x * (y * y) * y = x * (y * y * y) := by group
          _ = x := by rw [hyyy, mul_one]
    · calc S.card ≤ 6 := by
            simp only [S]
            exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
                (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
                  (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)))))))
        _ ≤ 24 := by omega
  · -- m = 3: A_4 (size ≤ 12): N = {1, x, y*x*y², y²*x*y}, S = N * {1, y, y²}
    have hxy3 : x * y * x * y * x * y = 1 := by simpa [pow_succ, sq, mul_assoc] using h3
    set a := x
    set b := y * x * (y * y)
    set c := (y * y) * x * y
    have hax : a * x = 1 := hxx
    have hbx : b * x = c := by
      have hinv3 : (y * y) * x * (y * y) * x * (y * y) * x = 1 := by
        have h1 : (x * y)⁻¹ = (y * y) * x := by rw [mul_inv_rev, hyinv, hxinv]
        have h2 : ((x * y)⁻¹) ^ 3 = 1 := by rw [inv_pow, h3, inv_one]
        rw [h1] at h2; simpa [pow_succ, sq, mul_assoc] using h2
      have hcc : c * c = 1 := by
        calc c * c = (y * y) * x * (y * y * y) * x * y := by simp only [c]; group
          _ = (y * y) * (x * x) * y := by rw [hyyy, mul_one]; group
          _ = y * y * y := by rw [hxx, mul_one]
          _ = 1 := hyyy
      have hcbx : c * (b * x) = 1 := by
        calc c * (b * x) = (y * y) * x * (y * y) * x * (y * y) * x := by simp only [b, c, mul_assoc]
          _ = 1 := hinv3
      calc b * x = (c * c) * (b * x) := by rw [hcc, one_mul]
        _ = c * (c * (b * x)) := by group
        _ = c := by rw [hcbx, mul_one]
    have hcx : c * x = b := by
      calc c * x = (b * x) * x := by rw [hbx]
        _ = b * (x * x) := by group
        _ = b := by rw [hxx, mul_one]
    let N : Finset G := {1, a, b, c}
    let R : Finset G := {1, y, y * y}
    let S : Finset G := (N ×ˢ R).image (fun p => p.1 * p.2)
    have hN_mul_x : ∀ n ∈ N, n * x ∈ N := by
      intro n hn; simp only [N, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
      rcases hn with rfl | rfl | rfl | rfl
      · right; left; simp [a]
      · left; exact hax
      · right; right; right; exact hbx
      · right; right; left; exact hcx
    have hN_conj_y : ∀ n ∈ N, y * n * (y * y) ∈ N := by
      intro n hn; simp only [N, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
      rcases hn with rfl | rfl | rfl | rfl
      · left; simpa [mul_assoc] using hyyy
      · right; right; left; rfl
      · right; right; right
        calc y * (y * x * (y * y)) * (y * y) = (y * y) * x * (y * y * y) * y := by group
          _ = c := by rw [hyyy, mul_one]
      · right; left
        calc y * ((y * y) * x * y) * (y * y) = (y * y * y) * x * (y * y * y) := by group
          _ = a := by rw [hyyy, one_mul, mul_one]
    have hN_conj_y2 : ∀ n ∈ N, (y * y) * n * y ∈ N := by
      intro n hn
      have h1 := hN_conj_y _ (hN_conj_y n hn)
      have heq : y * (y * n * (y * y)) * (y * y) = (y * y) * n * y := by
        calc y * (y * n * (y * y)) * (y * y) = (y * y) * n * (y * y * y) * y := by group
          _ = (y * y) * n * y := by rw [hyyy, mul_one]
      rwa [heq] at h1
    have hS_mem : ∀ n ∈ N, ∀ r ∈ R, n * r ∈ S := fun n hn r hr =>
      Finset.mem_image.mpr ⟨(n, r), Finset.mem_product.mpr ⟨hn, hr⟩, rfl⟩
    refine hbound S (by simpa using hS_mem 1 (by simp [N]) 1 (by simp [R])) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨n, rr⟩, hnr, rfl⟩
      rcases Finset.mem_product.mp hnr with ⟨hn, hrr⟩
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hrr
      rcases hrr with hrr | hrr | hrr <;> rw [hrr]
      · simpa using hS_mem (n * x) (hN_mul_x n hn) 1 (by simp [R])
      · have hN_mul_b : ∀ m ∈ N, m * b ∈ N := by
          intro m hm; have h1 := hN_conj_y _ (hN_mul_x _ (hN_conj_y2 m hm))
          have heq : y * ((y * y) * m * y * x) * (y * y) = m * b := by
            calc y * ((y * y) * m * y * x) * (y * y) = (y * y * y) * m * (y * x * (y * y)) := by group
              _ = m * b := by rw [hyyy, one_mul]
          rwa [heq] at h1
        have heq : n * y * x = (n * b) * y := by
          calc n * y * x = n * y * x * (y * y * y) := by rw [hyyy, mul_one]
            _ = (n * b) * y := by simp [b]; group
        rw [heq]; exact hS_mem _ (hN_mul_b n hn) y (by simp [R])
      · have hN_mul_c : ∀ m ∈ N, m * c ∈ N := by
          intro m hm; have h1 := hN_conj_y2 _ (hN_mul_x _ (hN_conj_y m hm))
          have heq : (y * y) * (y * m * (y * y) * x) * y = m * c := by
            calc (y * y) * (y * m * (y * y) * x) * y = (y * y * y) * m * ((y * y) * x * y) := by group
              _ = m * c := by rw [hyyy, one_mul]
          rwa [heq] at h1
        have heq : n * (y * y) * x = (n * c) * (y * y) := by
          calc n * (y * y) * x = n * (y * y) * x * (y * y * y) := by rw [hyyy, mul_one]
            _ = (n * c) * (y * y) := by simp [c]; group
        rw [heq]; exact hS_mem _ (hN_mul_c n hn) (y * y) (by simp [R])
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨n, rr⟩, hnr, rfl⟩
      rcases Finset.mem_product.mp hnr with ⟨hn, hrr⟩
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hrr
      rcases hrr with hrr | hrr | hrr <;> rw [hrr]
      · simpa using hS_mem n hn y (by simp [R])
      · rw [mul_assoc]; exact hS_mem n hn (y * y) (by simp [R])
      · have heq : n * (y * y) * y = n * 1 := by
          calc n * (y * y) * y = n * (y * y * y) := by group
            _ = n * 1 := by rw [hyyy]
        rw [heq]; exact hS_mem n hn 1 (by simp [R])
    · calc S.card ≤ (N ×ˢ R).card := Finset.card_image_le
        _ = N.card * R.card := Finset.card_product N R
        _ ≤ 4 * 3 := Nat.mul_le_mul
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two))))
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two))
        _ ≤ 24 := by omega
  · -- m = 4: S_4 (size ≤ 24): H = {1, y, y², t, t*y, t*y²}, R = {1, x, x*y, x*y²}!
    have hxy4 : x * y * x * y * x * y * x * y = 1 := by
      simpa [pow_succ, sq, mul_assoc] using h4
    set t : G := x * y * x * (y * y) * x
    have ht2 : t * t = 1 := by
      calc t * t = x * y * x * (y * y) * (x * x) * y * x * (y * y) * x := by simp [t]; group
        _ = x * y * x * (y * y * y) * x * (y * y) * x := by rw [hxx, mul_one]; group
        _ = x * y * (x * x) * (y * y) * x := by rw [hyyy, mul_one]; group
        _ = x * (y * y * y) * x := by rw [hxx, mul_one]; group
        _ = 1 := by rw [hyyy, mul_one, hxx]
    have hty : y * t = t * (y * y) := by
      -- Prove t * y * t = y * y!
      have htyt : t * y * t = y * y := by
        have hmid : x * y * x * y * x = (y * y) * x * (y * y) := by
          calc x * y * x * y * x = (y * y * y) * (x * y * x * y * x) := by rw [hyyy, one_mul]
            _ = (y * y) * (y * x * y * x * y * x) := by group
            _ = (y * y) * x * (y * y) := by
              have hinv : y * x * y * x * y * x = x * (y * y) := by
                calc y * x * y * x * y * x
                    = (x * x) * (y * x * y * x * y * x) * (y * y * y) := by rw [hxx, one_mul, hyyy, mul_one]
                  _ = x * (x * y * x * y * x * y * x * y) * (y * y) := by group
                  _ = x * (y * y) := by rw [hxy4, mul_one]
              rw [hinv]; group
        have htail : x * y * x * y * x * y * x = y * y := by
          calc x * y * x * y * x * y * x = (x * y * x * y * x * y * x * y) * (y * y) := by
                have : (x * y * x * y * x * y * x) * (y * (y * y)) = _ := rfl
                calc x * y * x * y * x * y * x = (x * y * x * y * x * y * x) * (y * y * y) := by rw [hyyy, mul_one]
                  _ = _ := by group
            _ = y * y := by rw [hxy4, one_mul]
        calc t * y * t = x * y * x * (y * y) * (x * y * x * y * x) * (y * y) * x := by simp [t]; group
          _ = x * y * x * (y * y) * ((y * y) * x * (y * y)) * (y * y) * x := by rw [hmid]
          _ = x * y * x * (y * y * y) * y * x * (y * y * y) * y * x := by group
          _ = x * y * x * y * x * y * x := by rw [hyyy, mul_one, mul_one]
          _ = y * y := htail
      calc y * t = (t * t) * y * t := by rw [ht2, one_mul]
        _ = t * (t * y * t) := by group
        _ = t * (y * y) := by rw [htyt]
    have hty2 : (y * y) * t = t * y := by
      calc (y * y) * t = y * (y * t) := by group
        _ = y * (t * (y * y)) := by rw [hty]
        _ = (y * t) * (y * y) := by group
        _ = t * (y * y) * (y * y) := by rw [hty]
        _ = t * (y * y * y) * y := by group
        _ = t * y := by rw [hyyy, mul_one]
    have hxy_x : (x * y) * x = t * (x * y) := Eq.symm (by
      calc t * (x * y) = x * y * x * (y * y) * (x * x) * y := by simp [t]; group
        _ = x * y * x * (y * y * y) := by rw [hxx, mul_one]; group
        _ = (x * y) * x := by rw [hyyy, mul_one])
    have hxy2_x : (x * (y * y)) * x = (t * (y * y)) * (x * (y * y)) := by
      have hmid : (y * y) * x * (y * y) * x * (y * y) = x * y * x := by
        have h4inv : (y * y) * x * (y * y) * x * (y * y) * x * (y * y) * x = 1 := by
          have h1 : (x * y)⁻¹ = (y * y) * x := by rw [mul_inv_rev, hyinv, hxinv]
          have h2 : ((x * y)⁻¹) ^ 4 = 1 := by rw [inv_pow, h4, inv_one]
          rw [h1] at h2; simpa [pow_succ, sq, mul_assoc] using h2
        calc (y * y) * x * (y * y) * x * (y * y)
            = ((y * y) * x * (y * y) * x * (y * y) * x * (y * y) * x) * (x * y * x) := by
                have : (x * (y * y) * x) * (x * y * x) = 1 := by
                  calc (x * (y * y) * x) * (x * y * x) = x * (y * y) * (x * x) * y * x := by group
                    _ = x * (y * y * y) * x := by rw [hxx, mul_one]; group
                    _ = 1 := by rw [hyyy, mul_one, hxx]
                calc (y * y) * x * (y * y) * x * (y * y)
                    = ((y * y) * x * (y * y) * x * (y * y)) * ((x * (y * y) * x) * (x * y * x)) := by
                        rw [this, mul_one]
                  _ = _ := by group
          _ = x * y * x := by rw [h4inv, one_mul]
      exact Eq.symm (by
        calc (t * (y * y)) * (x * (y * y))
            = x * y * x * ((y * y) * x * (y * y) * x * (y * y)) := by simp [t]; group
          _ = x * y * x * (x * y * x) := by rw [hmid]
          _ = x * y * (x * x) * y * x := by group
          _ = (x * (y * y)) * x := by rw [hxx, mul_one]; group)
    let H : Finset G := {1, y, y * y, t, t * y, t * (y * y)}
    let R : Finset G := {1, x, x * y, x * (y * y)}
    let S : Finset G := (H ×ˢ R).image (fun p => p.1 * p.2)
    have hH_mul_y : ∀ h ∈ H, h * y ∈ H := by
      intro h hh; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp [hyyy]
      · simp
      · right; right; right; right; right; group
      · right; right; right; left
        calc t * (y * y) * y = t * (y * y * y) := by group
          _ = t := by rw [hyyy, mul_one]
    have hH_mul_t : ∀ h ∈ H, h * t ∈ H := by
      intro h hh; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp [hty]
      · simp [hty2]
      · simp [ht2]
      · right; right; left
        calc t * y * t = t * (y * t) := by group
          _ = t * (t * (y * y)) := by rw [hty]
          _ = y * y := by rw [← mul_assoc, ht2, one_mul]
      · right; left
        calc t * (y * y) * t = t * ((y * y) * t) := by group
          _ = t * (t * y) := by rw [hty2]
          _ = y := by rw [← mul_assoc, ht2, one_mul]
    have hS_mem : ∀ h ∈ H, ∀ r ∈ R, h * r ∈ S := fun h hh r hr =>
      Finset.mem_image.mpr ⟨(h, r), Finset.mem_product.mpr ⟨hh, hr⟩, rfl⟩
    refine hbound S (by simpa using hS_mem 1 (by simp [H]) 1 (by simp [R])) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨h, rr⟩, hhr, rfl⟩
      rcases Finset.mem_product.mp hhr with ⟨hh, hrr⟩
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hrr
      rcases hrr with hrr | hrr | hrr | hrr <;> rw [hrr]
      · simpa using hS_mem h hh x (by simp [R])
      · rw [mul_assoc, hxx]; exact hS_mem h hh 1 (by simp [R])
      · rw [mul_assoc, hxy_x, ← mul_assoc]; exact hS_mem (h * t) (hH_mul_t h hh) (x * y) (by simp [R])
      · have heq : (h, x * (y * y)).1 * (x * (y * y)) * x = (h * t * (y * y)) * (x * (y * y)) := by
          dsimp only; rw [mul_assoc, hxy2_x]; group
        rw [heq]
        exact hS_mem (h * t * (y * y)) (by
          rw [← mul_assoc]; exact hH_mul_y _ (hH_mul_y _ (hH_mul_t h hh))) (x * (y * y)) (by simp [R])
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨h, rr⟩, hhr, rfl⟩
      rcases Finset.mem_product.mp hhr with ⟨hh, hrr⟩
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hrr
      rcases hrr with hrr | hrr | hrr | hrr <;> rw [hrr]
      · simpa using hS_mem (h * y) (hH_mul_y h hh) 1 (by simp [R])
      · rw [mul_assoc]; exact hS_mem h hh (x * y) (by simp [R])
      · rw [mul_assoc, mul_assoc]; exact hS_mem h hh (x * (y * y)) (by simp [R])
      · have heq : h * (x * (y * y)) * y = h * x := by
          calc h * (x * (y * y)) * y = h * x * (y * y * y) := by group
            _ = h * x := by rw [hyyy, mul_one]
        rw [heq]; exact hS_mem h hh x (by simp [R])
    · calc S.card ≤ (H ×ˢ R).card := Finset.card_image_le
        _ = H.card * R.card := Finset.card_product H R
        _ ≤ 6 * 4 := Nat.mul_le_mul
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
                (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
                  (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two))))))))
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two))))
        _ = 24 := rfl

private lemma zmod7_two_ne_zero : (2 : ZMod 7) ≠ 0 := by decide
private lemma zmod7_2_mul_4 : (2 : ZMod 7) * 4 = 1 := by decide
private lemma zmod7_4_mul_2 : (4 : ZMod 7) * 2 = 1 := by decide
private lemma zmod7_3_mul_5 : (3 : ZMod 7) * 5 = 1 := by decide
private lemma zmod7_seven : (7 : ZMod 7) = 0 := by decide
private lemma zmod7_cases (x : ZMod 7) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
  revert x; decide
private lemma zmod7_arith_extra :
    (3 : ZMod 7) * 3 = 2 ∧ (2 : ZMod 7) * 3 = 6 ∧
    (4 : ZMod 7) * 4 = 2 ∧ (4 : ZMod 7) + 4 = 1 ∧ (2 : ZMod 7) * 4 = 1 ∧
    (6 : ZMod 7) * 6 = 1 ∧ -(6 : ZMod 7) = 1 ∧ -(5 : ZMod 7) = 2 ∧
    (2 : ZMod 7) ≠ -(2 : ZMod 7) := by decide
private lemma zmod7_no_sq_neg1 : ∀ a : ZMod 7, a ^ 2 ≠ -1 := by decide

private lemma zmod7_28_inj (k₁ k₂ : Fin 4) (b₁ b₂ : ZMod 7)
    (M : Fin 4 → ZMod 7 → Matrix (Fin 2) (Fin 2) (ZMod 7))
    (hM : M = fun k b => match k with
      | 0 => !![1, b; 0, 1]
      | 1 => !![2, b; 0, 4]
      | 2 => !![3, b; 0, 5]
      | 3 => !![0, 1; -1, b])
    (h : M k₁ b₁ = M k₂ b₂ ∨ M k₁ b₁ = -M k₂ b₂) :
    k₁ = k₂ ∧ b₁ = b₂ := by
  subst hM
  fin_cases k₁ <;> fin_cases k₂ <;> rcases h with h | h
  all_goals
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp only [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h10 h11
    first
    | exact ⟨rfl, h01⟩
    | exact ⟨rfl, h11⟩
    | (exfalso; revert h00; decide)
    | (exfalso; revert h10; decide)

/-- Center of `SL_2(𝔽_7)` is `{±I}`. -/
private lemma sl2_7_mem_center_iff (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) :
    M ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) ↔ M.1 = 1 ∨ M.1 = -1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let U7 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let L7 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  constructor
  · intro hM
    rw [Subgroup.mem_center_iff] at hM
    have hU : !![1, 1; 0, 1] * M.1 = M.1 * !![1, 1; 0, 1] := congrArg Subtype.val (hM U7)
    have hL : !![1, 0; 1, 1] * M.1 = M.1 * !![1, 0; 1, 1] := congrArg Subtype.val (hM L7)
    have hc : M.1 1 0 = 0 := by
      have e := congrFun (congrFun hU 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at e; exact e
    have hb : M.1 0 1 = 0 := by
      have e := congrFun (congrFun hL 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at e; exact e
    have had : M.1 0 0 = M.1 1 1 := by
      have e := congrFun (congrFun hU 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at e; linear_combination e.symm
    have hd : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact M.2
    rw [hb, hc, had, mul_zero, sub_zero] at hd
    have hsq : (M.1 1 1 - 1) * (M.1 1 1 + 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp hsq with h1 | hm1
    · left; have hv : M.1 1 1 = 1 := sub_eq_zero.mp h1
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [had, hb, hc, hv]
    · right; have hv : M.1 1 1 = -1 := eq_neg_of_add_eq_zero_left hm1
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [had, hb, hc, hv]
  · rintro (h | h)
    · rw [Subgroup.mem_center_iff]; intro g; apply Subtype.ext; change g.1 * M.1 = M.1 * g.1
      rw [h]; simp
    · rw [Subgroup.mem_center_iff]; intro g; apply Subtype.ext; change g.1 * M.1 = M.1 * g.1
      rw [h]; simp

/-- `Z(PSL_2(𝔽_7)) = ⊥`, `[PSL_2(𝔽_7), PSL_2(𝔽_7)] = ⊤`, and `24 < |PSL_2(𝔽_7)|`. -/
private lemma psl2_7_structural :
    Subgroup.center (PSL 2 (ZMod 7)) = ⊥ ∧
    commutator (PSL 2 (ZMod 7)) = ⊤ ∧
    24 < Nat.card (PSL 2 (ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let U7 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let L7 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have hZ_PSL : Subgroup.center (PSL 2 (ZMod 7)) = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    refine QuotientGroup.induction_on q (fun M hM => ?_) hq
    rw [Subgroup.mem_bot]
    refine (QuotientGroup.eq_one_iff M).mpr ((sl2_7_mem_center_iff M).mpr ?_)
    rw [Subgroup.mem_center_iff] at hM
    have hU := hM (toPSL 2 (ZMod 7) U7)
    have hL := hM (toPSL 2 (ZMod 7) L7)
    change toPSL 2 (ZMod 7) (U7 * M) = toPSL 2 (ZMod 7) (M * U7) at hU
    change toPSL 2 (ZMod 7) (L7 * M) = toPSL 2 (ZMod 7) (M * L7) at hL
    have hUpm : !![1, 1; 0, 1] * M.1 = M.1 * !![1, 1; 0, 1] ∨
        !![1, 1; 0, 1] * M.1 = -(M.1 * !![1, 1; 0, 1]) := by
      have hk := (sl2_7_mem_center_iff _).mp ((QuotientGroup.eq).mp hU)
      rcases hk with h1 | hm1
      · left
        have h1' : (U7 * M)⁻¹ * (M * U7) = 1 := Subtype.ext h1
        have hEq : U7 * M = M * U7 := eq_of_inv_mul_eq_one h1'
        exact congrArg Subtype.val hEq
      · right
        have h1 : (M * U7).1 = (U7 * M).1 * ((U7 * M)⁻¹ * (M * U7)).1 := by
          have hg : M * U7 = (U7 * M) * ((U7 * M)⁻¹ * (M * U7)) := by group
          exact congrArg Subtype.val hg
        rw [hm1, mul_neg, mul_one] at h1
        exact neg_eq_iff_eq_neg.mp h1.symm
    have hLpm : !![1, 0; 1, 1] * M.1 = M.1 * !![1, 0; 1, 1] ∨
        !![1, 0; 1, 1] * M.1 = -(M.1 * !![1, 0; 1, 1]) := by
      have hk := (sl2_7_mem_center_iff _).mp ((QuotientGroup.eq).mp hL)
      rcases hk with h1 | hm1
      · left
        have h1' : (L7 * M)⁻¹ * (M * L7) = 1 := Subtype.ext h1
        have hEq : L7 * M = M * L7 := eq_of_inv_mul_eq_one h1'
        exact congrArg Subtype.val hEq
      · right
        have h1 : (M * L7).1 = (L7 * M).1 * ((L7 * M)⁻¹ * (M * L7)).1 := by
          have hg : M * L7 = (L7 * M) * ((L7 * M)⁻¹ * (M * L7)) := by group
          exact congrArg Subtype.val hg
        rw [hm1, mul_neg, mul_one] at h1
        exact neg_eq_iff_eq_neg.mp h1.symm
    have hd : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
    have h2ne7 : (2 : ZMod 7) ≠ 0 := zmod7_two_ne_zero
    have hUeq : !![1, 1; 0, 1] * M.1 = M.1 * !![1, 1; 0, 1] := by
      rcases hUpm with h | h
      · exact h
      · exfalso
        have e00 := congrFun (congrFun h 0) 0
        have e10 := congrFun (congrFun h 1) 0
        have e11 := congrFun (congrFun h 1) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10 e11
        have h10 : M.1 1 0 = 0 := by
          have : (2 : ZMod 7) * M.1 1 0 = 0 := by linear_combination e10
          exact (mul_eq_zero.mp this).resolve_left h2ne7
        simp [h10] at e00
        have h00 : M.1 0 0 = 0 := by
          have : (2 : ZMod 7) * M.1 0 0 = 0 := by linear_combination e00
          exact (mul_eq_zero.mp this).resolve_left h2ne7
        rw [h00, h10] at hd; simp at hd
    have hLeq : !![1, 0; 1, 1] * M.1 = M.1 * !![1, 0; 1, 1] := by
      rcases hLpm with h | h
      · exact h
      · exfalso
        have e00 := congrFun (congrFun h 0) 0
        have e01 := congrFun (congrFun h 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
        have h01 : M.1 0 1 = 0 := by
          have : (2 : ZMod 7) * M.1 0 1 = 0 := by linear_combination e01
          exact (mul_eq_zero.mp this).resolve_left h2ne7
        simp [h01] at e00
        have h00 : M.1 0 0 = 0 := by
          have : (2 : ZMod 7) * M.1 0 0 = 0 := by linear_combination e00
          exact (mul_eq_zero.mp this).resolve_left h2ne7
        rw [h00, h01] at hd; simp at hd
    have hc : M.1 1 0 = 0 := by
      have e := congrFun (congrFun hUeq 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at e; exact e
    have hb : M.1 0 1 = 0 := by
      have e := congrFun (congrFun hLeq 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at e; exact e
    have had : M.1 0 0 = M.1 1 1 := by
      have e := congrFun (congrFun hUeq 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at e; linear_combination e.symm
    rw [hb, hc, had, mul_zero, sub_zero] at hd
    have hsq : (M.1 1 1 - 1) * (M.1 1 1 + 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp hsq with h1 | hm1
    · left; have hv : M.1 1 1 = 1 := sub_eq_zero.mp h1
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [had, hb, hc, hv]
    · right; have hv : M.1 1 1 = -1 := eq_neg_of_add_eq_zero_left hm1
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [had, hb, hc, hv]
  have hperf_PSL : commutator (PSL 2 (ZMod 7)) = ⊤ := by
    let D24 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) :=
      ⟨!![2, 0; 0, 4], by simp [Matrix.det_fin_two, zmod7_2_mul_4]⟩
    let D42 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) :=
      ⟨!![4, 0; 0, 2], by simp [Matrix.det_fin_two, zmod7_4_mul_2]⟩
    have hD24_inv : D24⁻¹ = D42 := by
      apply inv_eq_of_mul_eq_one_right; apply Subtype.ext; apply Matrix.ext; intro a b
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases a <;> fin_cases b <;>
        simp [D24, D42, Matrix.mul_apply, Fin.sum_univ_two, zmod7_2_mul_4, zmod7_4_mul_2]
    have hD42_inv : D42⁻¹ = D24 := by
      apply inv_eq_of_mul_eq_one_right; apply Subtype.ext; apply Matrix.ext; intro a b
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases a <;> fin_cases b <;>
        simp [D24, D42, Matrix.mul_apply, Fin.sum_univ_two, zmod7_2_mul_4, zmod7_4_mul_2]
    have hT_comm : ∀ (r s : Fin 2) (hrs : r ≠ s) (t : ZMod 7),
        Matrix.SpecialLinearGroup.transvection hrs t ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) := by
      intro r s hrs t
      fin_cases r <;> fin_cases s
      · exact absurd rfl hrs
      · have hc3 : ⁅D24, Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (5 * t)⁆ =
            Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t := by
          rw [commutatorElement_def, Matrix.SpecialLinearGroup.transvection_inv, hD24_inv]
          apply Subtype.ext; apply Matrix.ext; intro a b
          simp only [Matrix.SpecialLinearGroup.coe_mul]
          fin_cases a <;> fin_cases b <;>
            simp [D24, D42, Matrix.SpecialLinearGroup.transvection_coe,
              Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.single]
          · linear_combination zmod7_seven
          · linear_combination (-3 * t) * zmod7_seven
          · linear_combination zmod7_seven
        rw [← hc3]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · have hc3 : ⁅D42, Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (5 * t)⁆ =
            Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) t := by
          rw [commutatorElement_def, Matrix.SpecialLinearGroup.transvection_inv, hD42_inv]
          apply Subtype.ext; apply Matrix.ext; intro a b
          simp only [Matrix.SpecialLinearGroup.coe_mul]
          fin_cases a <;> fin_cases b <;>
            simp [D24, D42, Matrix.SpecialLinearGroup.transvection_coe,
              Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.single]
          · linear_combination zmod7_seven
          · linear_combination (-3 * t) * zmod7_seven
          · linear_combination zmod7_seven
        rw [← hc3]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · exact absurd rfl hrs
    have hSL_perf : commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) = ⊤ := by
      rw [eq_top_iff]; intro M _
      refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
        (fun X => X ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7))) M ?_ hT_comm
        (fun A B hA hB => Subgroup.mul_mem _ hA hB)
      intro i j hij c hc
      have hfac : Matrix.SpecialLinearGroup.diag2n hij c hc =
          Matrix.SpecialLinearGroup.transvection hij c *
          Matrix.SpecialLinearGroup.transvection hij.symm (-c⁻¹) *
          Matrix.SpecialLinearGroup.transvection hij c *
          (Matrix.SpecialLinearGroup.transvection hij 1 *
            Matrix.SpecialLinearGroup.transvection hij.symm (-1) *
            Matrix.SpecialLinearGroup.transvection hij 1)⁻¹ := by
        apply eq_mul_inv_of_mul_eq
        apply Subtype.ext; apply Matrix.ext; intro r s
        simp only [Matrix.SpecialLinearGroup.coe_mul]
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (
          fin_cases r <;> fin_cases s <;>
            simp [Matrix.SpecialLinearGroup.diag2n_coe, Matrix.SpecialLinearGroup.transvection_coe,
              Matrix.mul_apply, Fin.sum_univ_two, Matrix.single,
              mul_inv_cancel₀ hc, inv_mul_cancel₀ hc])
      rw [hfac]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hT_comm _ _ hij c)
        (hT_comm _ _ hij.symm (-c⁻¹))) (hT_comm _ _ hij c))
        (Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hT_comm _ _ hij 1)
          (hT_comm _ _ hij.symm (-1))) (hT_comm _ _ hij 1)))
    rw [eq_top_iff]; intro q _
    refine QuotientGroup.induction_on q (fun M => ?_)
    have hM : M ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) := by rw [hSL_perf]; trivial
    have hle : commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) ≤
        (commutator (PSL 2 (ZMod 7))).comap (toPSL 2 (ZMod 7)) := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      change toPSL 2 (ZMod 7) ⁅a, b⁆ ∈ commutator (PSL 2 (ZMod 7))
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact hle hM
  have hcard_gt24 : 24 < Nat.card (PSL 2 (ZMod 7)) := by
    have : Fintype (PSL 2 (ZMod 7)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    let f : Fin 4 × ZMod 7 → PSL 2 (ZMod 7) := fun ⟨k, b⟩ =>
      match k with
      | 0 => toPSL 2 (ZMod 7) ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩
      | 1 => toPSL 2 (ZMod 7) ⟨!![2, b; 0, 4], by simp [Matrix.det_fin_two, zmod7_2_mul_4]⟩
      | 2 => toPSL 2 (ZMod 7) ⟨!![3, b; 0, 5], by simp [Matrix.det_fin_two, zmod7_3_mul_5]⟩
      | 3 => toPSL 2 (ZMod 7) ⟨!![0, 1; -1, b], by simp [Matrix.det_fin_two]⟩
    have hfinj : Function.Injective f := by
      intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq
      have hpm : ∀ (A B : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)),
          toPSL 2 (ZMod 7) A = toPSL 2 (ZMod 7) B → A.1 = B.1 ∨ A.1 = -B.1 := by
        intro A B h
        rcases (sl2_7_mem_center_iff _).mp ((QuotientGroup.eq).mp h) with h1 | hm1
        · left
          have h1' : A⁻¹ * B = 1 := Subtype.ext h1
          have hAB : A = B := eq_of_inv_mul_eq_one h1'
          exact congrArg Subtype.val hAB
        · right
          have h1 : B.1 = A.1 * (A⁻¹ * B).1 := by
            have hg : B = A * (A⁻¹ * B) := by group
            exact congrArg Subtype.val hg
          rw [hm1, mul_neg, mul_one] at h1
          exact neg_eq_iff_eq_neg.mp h1.symm
      let M28 : Fin 4 → ZMod 7 → Matrix (Fin 2) (Fin 2) (ZMod 7) := fun k b =>
        match k with
        | 0 => !![1, b; 0, 1]
        | 1 => !![2, b; 0, 4]
        | 2 => !![3, b; 0, 5]
        | 3 => !![0, 1; -1, b]
      have hpm28 : M28 k₁ b₁ = M28 k₂ b₂ ∨ M28 k₁ b₁ = -M28 k₂ b₂ := by
        fin_cases k₁ <;> fin_cases k₂ <;> exact hpm _ _ heq
      obtain ⟨hk, hb⟩ := zmod7_28_inj k₁ k₂ b₁ b₂ M28 rfl hpm28
      exact Prod.ext hk hb
    calc 24 < 28 := by omega
      _ = Fintype.card (Fin 4 × ZMod 7) := by simp
      _ ≤ Fintype.card (PSL 2 (ZMod 7)) := Fintype.card_le_of_injective f hfinj
  exact ⟨hZ_PSL, hperf_PSL, hcard_gt24⟩

/-- `PSL_2(𝔽_7)` admits no `(2, 3)`-real generating pair (and hence no surjection from `GL_2(ℤ)`). -/
private lemma psl2_7_not_gl2Z_quotient (φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* PSL 2 (ZMod 7)) :
    ¬ Function.Surjective φ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨hZ_PSL, hperf_PSL, hcard_gt24⟩ := psl2_7_structural
  intro hsurj
  obtain ⟨x, y, u, hx2, hy3, hcl, huconj⟩ := gl2Z_quotient_23_real hZ_PSL hperf_PSL φ hsurj
  -- Lift x * y to M ∈ SL_2(ZMod 7) and classify its trace t ∈ ZMod 7!
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (x * y)
  have hCH : M.1 * M.1 = (M.1 0 0 + M.1 1 1) • M.1 - 1 := by
    have hd : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -hd
    · ring
    · ring
    · linear_combination -hd
  -- Every t ∉ {2, 5} forces (x * y)^m = 1 for some m ∈ {1, 2, 3, 4}, contradicting hcard_gt24!
  set t := M.1 0 0 + M.1 1 1
  have ht25 : t = 2 ∨ t = 5 := by
    by_contra hnot
    have hpow_le4 : x * y = 1 ∨ (x * y) ^ 2 = 1 ∨ (x * y) ^ 3 = 1 ∨ (x * y) ^ 4 = 1 := by
      have hmk : toPSL 2 (ZMod 7) M = x * y := hM
      have hM2_val : (M ^ 2).1 = M.1 * M.1 := by rw [sq]; rfl
      have hM3_val : (M ^ 3).1 = M.1 * M.1 * M.1 := by rw [pow_succ, sq]; rfl
      have hM4_val : (M ^ 4).1 = (M.1 * M.1) * (M.1 * M.1) := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]; rfl
      rcases zmod7_cases t with ht | ht | ht | ht | ht | ht | ht
      · -- t = 0: M^2 = -1
        right; left; rw [← hmk, ← map_pow]
        refine (QuotientGroup.eq_one_iff _).mpr ((sl2_7_mem_center_iff _).mpr (Or.inr ?_))
        rw [hM2_val, hCH, ht]; simp
      · -- t = 1: M^3 = -1
        right; right; left; rw [← hmk, ← map_pow]
        refine (QuotientGroup.eq_one_iff _).mpr ((sl2_7_mem_center_iff _).mpr (Or.inr ?_))
        rw [hM3_val]
        calc M.1 * M.1 * M.1 = ((1 : ZMod 7) • M.1 - 1) * M.1 := by rw [hCH, ht]
          _ = M.1 * M.1 - M.1 := by rw [one_smul, sub_mul, one_mul]
          _ = -1 := by rw [hCH, ht]; simp
      · exact absurd (Or.inl ht) hnot
      · -- t = 3: M^4 = -1
        right; right; right; rw [← hmk, ← map_pow]
        refine (QuotientGroup.eq_one_iff _).mpr ((sl2_7_mem_center_iff _).mpr (Or.inr ?_))
        rw [hM4_val, hCH, ht]
        have h23 := zmod7_arith_extra.2.1
        calc ((3 : ZMod 7) • M.1 - 1) * ((3 : ZMod 7) • M.1 - 1)
            = (2 : ZMod 7) • (M.1 * M.1) - (6 : ZMod 7) • M.1 + 1 := by
                apply Matrix.ext; intro i j
                simp [sub_mul, mul_sub]
                linear_combination (M.1 * M.1) i j * zmod7_seven
          _ = (2 : ZMod 7) • ((3 : ZMod 7) • M.1 - 1) - (6 : ZMod 7) • M.1 + 1 := by rw [hCH, ht]
          _ = -1 := by
                apply Matrix.ext; intro i j; simp [smul_sub, smul_smul, h23]; ring
      · -- t = 4: M^4 = -1
        right; right; right; rw [← hmk, ← map_pow]
        refine (QuotientGroup.eq_one_iff _).mpr ((sl2_7_mem_center_iff _).mpr (Or.inr ?_))
        rw [hM4_val, hCH, ht]
        have h24 := zmod7_arith_extra.2.2.2.2.1
        calc ((4 : ZMod 7) • M.1 - 1) * ((4 : ZMod 7) • M.1 - 1)
            = (2 : ZMod 7) • (M.1 * M.1) - (1 : ZMod 7) • M.1 + 1 := by
                apply Matrix.ext; intro i j
                simp [sub_mul, mul_sub]
                linear_combination (2 * (M.1 * M.1) i j - M.1 i j) * zmod7_seven
          _ = (2 : ZMod 7) • ((4 : ZMod 7) • M.1 - 1) - (1 : ZMod 7) • M.1 + 1 := by rw [hCH, ht]
          _ = -1 := by
                apply Matrix.ext; intro i j; simp [smul_sub, smul_smul, h24]; ring
      · exact absurd (Or.inr ht) hnot
      · -- t = 6: M^3 = 1
        right; right; left; rw [← hmk, ← map_pow]
        refine (QuotientGroup.eq_one_iff _).mpr ((sl2_7_mem_center_iff _).mpr (Or.inl ?_))
        rw [hM3_val]
        have h66 := zmod7_arith_extra.2.2.2.2.2.1
        have hneg6 := zmod7_arith_extra.2.2.2.2.2.2.1
        calc M.1 * M.1 * M.1 = ((6 : ZMod 7) • M.1 - 1) * M.1 := by rw [hCH, ht]
          _ = (6 : ZMod 7) • (M.1 * M.1) - M.1 := by rw [sub_mul, Matrix.smul_mul, one_mul]
          _ = (6 : ZMod 7) • ((6 : ZMod 7) • M.1 - 1) - M.1 := by rw [hCH, ht]
          _ = 1 := by
                apply Matrix.ext; intro i j; simp [smul_sub, smul_smul, h66]
                linear_combination (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) i j * hneg6
    have hle := card_closure_23_le_24 x y hx2 hy3 hpow_le4
    rw [hcl, Subgroup.card_top] at hle
    omega
  -- Now t ∈ {2, 5}: replace M by M' with tr(M') = 2 and M' ≠ 1 (unipotent of order 7),
  -- and use u (x*y) u⁻¹ = (x*y)⁻¹ to force a² = -1 in ZMod 7, contradiction!
  have hxy_ne1 : x * y ≠ 1 := by
    intro h1
    have hle := card_closure_23_le_24 x y hx2 hy3 (Or.inl h1)
    rw [hcl, Subgroup.card_top] at hle; omega
  obtain ⟨M', hM'mk, hM'tr⟩ : ∃ M' : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7),
      toPSL 2 (ZMod 7) M' = x * y ∧ M'.1 0 0 + M'.1 1 1 = 2 := by
    rcases ht25 with h2 | h5
    · exact ⟨M, hM, h2⟩
    · let negM : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) := ⟨-M.1, by simp [Matrix.det_neg, M.2]⟩
      refine ⟨negM, ?_, ?_⟩
      · rw [← hM]
        have hinv : negM⁻¹ * M = ⟨-1, by simp [Matrix.det_neg]⟩ := by
          apply inv_mul_eq_iff_eq_mul.mpr
          apply Subtype.ext; change M.1 = (-M.1) * (-1); simp
        exact (QuotientGroup.eq).mpr (by rw [hinv]; exact (sl2_7_mem_center_iff _).mpr (Or.inr rfl))
      · change -M.1 0 0 + -M.1 1 1 = 2
        have hneg5 := zmod7_arith_extra.2.2.2.2.2.2.2.1
        rw [← hneg5, ← h5]; ring
  have hM'ne1 : M'.1 ≠ 1 := fun h => hxy_ne1 (by
    rw [← hM'mk, show M' = 1 from Subtype.ext h, map_one])
  have hM'sq : (M'.1 - 1) * (M'.1 - 1) = 0 := by
    have hd : M'.1 0 0 * M'.1 1 1 - M'.1 0 1 * M'.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M'.2
    have hCH' : M'.1 * M'.1 = (2 : ZMod 7) • M'.1 - 1 := by
      rw [← hM'tr]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -hd
      · ring
      · ring
      · linear_combination -hd
    calc (M'.1 - 1) * (M'.1 - 1) = M'.1 * M'.1 - (2 : ZMod 7) • M'.1 + 1 := by
          apply Matrix.ext; intro i j; simp [sub_mul, mul_sub, two_smul]; ring
      _ = 0 := by rw [hCH']; apply Matrix.ext; intro i j; simp
  -- Lift u to U ∈ SL_2(ZMod 7): U * M' * U⁻¹ = ±M'⁻¹; trace 2 ≠ -2 forces U * M' * U⁻¹ = M'⁻¹!
  obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective u
  have hUM : U * M' * U⁻¹ = M'⁻¹ := by
    have hU' : toPSL 2 (ZMod 7) U = u := hU
    have hq : toPSL 2 (ZMod 7) (U * M' * U⁻¹) = toPSL 2 (ZMod 7) M'⁻¹ := by
      rw [map_mul, map_mul, map_inv, map_inv, hU', hM'mk]; exact huconj
    rcases (sl2_7_mem_center_iff _).mp ((QuotientGroup.eq).mp hq) with h1 | hm1
    · have h1' : (U * M' * U⁻¹)⁻¹ * M'⁻¹ = 1 := Subtype.ext h1
      exact eq_of_inv_mul_eq_one h1'
    · exfalso
      have hneg : (M'⁻¹).1 = -((U * M' * U⁻¹).1) := by
        have h1 : (M'⁻¹).1 = (U * M' * U⁻¹).1 * ((U * M' * U⁻¹)⁻¹ * M'⁻¹).1 := by
          have hg : M'⁻¹ = (U * M' * U⁻¹) * ((U * M' * U⁻¹)⁻¹ * M'⁻¹) := by group
          exact congrArg Subtype.val hg
        rw [hm1, mul_neg, mul_one] at h1; exact h1
      -- Take traces: tr(M'⁻¹) = tr(M') = 2, while tr(-U M' U⁻¹) = -tr(M') = -2 ≠ 2!
      have htr_inv : (M'⁻¹).1 0 0 + (M'⁻¹).1 1 1 = 2 := by
        have hinv_eq : (M'⁻¹).1 = (2 : ZMod 7) • 1 - M'.1 := by
          have h1 : ((2 : ZMod 7) • 1 - M'.1) * M'.1 = 1 := by
            have hCH' : M'.1 * M'.1 = (2 : ZMod 7) • M'.1 - 1 := by
              have h0 := hM'sq
              calc M'.1 * M'.1 = (M'.1 - 1) * (M'.1 - 1) + (2 : ZMod 7) • M'.1 - 1 := by
                    apply Matrix.ext; intro i j; simp [sub_mul, mul_sub, two_smul]; ring
                _ = (2 : ZMod 7) • M'.1 - 1 := by rw [h0, zero_add]
            rw [sub_mul, Matrix.smul_mul, one_mul, hCH']; simp
          have hri : M'.1 * (M'⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel M')
          calc (M'⁻¹).1 = (((2 : ZMod 7) • 1 - M'.1) * M'.1) * (M'⁻¹).1 := by rw [h1, Matrix.one_mul]
            _ = _ := by rw [Matrix.mul_assoc, hri, Matrix.mul_one]
        rw [hinv_eq]; simp; linear_combination -hM'tr
      have htr_conj : (U * M' * U⁻¹).1 0 0 + (U * M' * U⁻¹).1 1 1 = 2 := by
        have h1 : Matrix.trace (U.1 * M'.1 * U⁻¹.1) = Matrix.trace M'.1 := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
            show U⁻¹.1 * U.1 = 1 from congrArg Subtype.val (inv_mul_cancel U), Matrix.one_mul]
        simpa [Matrix.trace, Fin.sum_univ_two, hM'tr] using h1
      have htr_neg : (M'⁻¹).1 0 0 + (M'⁻¹).1 1 1 = -((U * M' * U⁻¹).1 0 0 + (U * M' * U⁻¹).1 1 1) := by
        rw [hneg]; simp; ring
      rw [htr_inv, htr_conj] at htr_neg
      exact zmod7_arith_extra.2.2.2.2.2.2.2.2 htr_neg
  -- Pick a fixed vector v0 ≠ 0 of M' and a basis P = [v0 | w] ∈ SL_2(ZMod 7), conjugating M' to E_{01}(c)!
  have hex_nz : ∃ i j : Fin 2, (M'.1 - 1) i j ≠ 0 := by
    by_contra h; push Not at h; exact hM'ne1 (sub_eq_zero.mp (Matrix.ext h))
  rcases hex_nz with ⟨i0, j0, hij⟩
  set v0 : Fin 2 → ZMod 7 := fun k => (M'.1 - 1) k j0
  have hv0_ne : v0 ≠ 0 := fun h => hij (congrFun h i0)
  have hMv0 : M'.1.mulVec v0 = v0 := by
    have h0 : (M'.1 - 1).mulVec v0 = 0 := by
      ext k; have e := congrFun (congrFun hM'sq k) j0
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, v0] using e
    exact sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h0)
  obtain ⟨P, hPv0⟩ : ∃ P : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7), P.1.mulVec ![1, 0] = v0 := by
    by_cases h0 : v0 0 = 0
    · have h1 : v0 1 ≠ 0 := fun h => hv0_ne (by ext k; fin_cases k <;> assumption)
      refine ⟨⟨!![0, -(v0 1)⁻¹; v0 1, 0], by simp [Matrix.det_fin_two, inv_mul_cancel₀ h1]⟩, ?_⟩
      ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
    · refine ⟨⟨!![v0 0, 0; v0 1, (v0 0)⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ h0]⟩, ?_⟩
      ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  set M1 := P⁻¹ * M' * P
  set U1 := P⁻¹ * U * P
  have hM1_e0 : M1.1.mulVec ![1, 0] = ![1, 0] := by
    change (P⁻¹.1 * M'.1 * P.1).mulVec ![1, 0] = ![1, 0]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv0, hMv0, ← hPv0, Matrix.mulVec_mulVec,
      show P⁻¹.1 * P.1 = 1 from congrArg Subtype.val (inv_mul_cancel P), Matrix.one_mulVec]
  have hM1_form : M1.1 0 0 = 1 ∧ M1.1 1 0 = 0 ∧ M1.1 1 1 = 1 ∧ M1.1 0 1 ≠ 0 := by
    have h00 : M1.1 0 0 = 1 := by
      have e := congrFun hM1_e0 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e
    have h10 : M1.1 1 0 = 0 := by
      have e := congrFun hM1_e0 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e
    have h11 : M1.1 1 1 = 1 := by
      have hd : M1.1 0 0 * M1.1 1 1 - M1.1 0 1 * M1.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M1.2
      rw [h00, h10, mul_zero, sub_zero, one_mul] at hd; exact hd
    refine ⟨h00, h10, h11, ?_⟩
    intro h01
    have hM1_1 : M1 = 1 := by
      apply Subtype.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    apply hM'ne1
    have : M' = 1 := by
      calc M' = P * M1 * P⁻¹ := by simp only [M1]; group
        _ = 1 := by rw [hM1_1]; simp
    exact congrArg Subtype.val this
  have hM1inv : (M1⁻¹).1 = !![1, -M1.1 0 1; 0, 1] := by
    have h1 : (!![1, -M1.1 0 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) * M1.1 = 1 := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hM1_form.1, hM1_form.2.1, hM1_form.2.2.1]
    have hri : M1.1 * (M1⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel M1)
    calc (M1⁻¹).1 = ((!![1, -M1.1 0 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) * M1.1) * (M1⁻¹).1 := by
          rw [h1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hri, Matrix.mul_one]
  have hU1M1 : U1 * M1 = M1⁻¹ * U1 := by
    have : U1 * M1 * U1⁻¹ = M1⁻¹ := by
      simp only [U1, M1]
      calc (P⁻¹ * U * P) * (P⁻¹ * M' * P) * (P⁻¹ * U * P)⁻¹
          = P⁻¹ * (U * M' * U⁻¹) * P := by group
        _ = P⁻¹ * M'⁻¹ * P := by rw [hUM]
        _ = (P⁻¹ * M' * P)⁻¹ := by group
    calc U1 * M1 = (U1 * M1 * U1⁻¹) * U1 := by group
      _ = M1⁻¹ * U1 := by rw [this]
  have hU1_eq := congrArg Subtype.val hU1M1
  change U1.1 * M1.1 = (M1⁻¹).1 * U1.1 at hU1_eq
  rw [hM1inv] at hU1_eq
  have hU10 : U1.1 1 0 = 0 := by
    have e := congrFun (congrFun hU1_eq 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM1_form.2.2.1] at e
    exact e.resolve_right hM1_form.2.2.2
  have hU01 : U1.1 0 0 * M1.1 0 1 = -M1.1 0 1 * U1.1 1 1 := by
    have e := congrFun (congrFun hU1_eq 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM1_form.2.2.1] at e
    linear_combination e
  have hUdet : U1.1 0 0 * U1.1 1 1 = 1 := by
    have hd : U1.1 0 0 * U1.1 1 1 - U1.1 0 1 * U1.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact U1.2
    rw [hU10, mul_zero, sub_zero] at hd; exact hd
  have hU00_eq : U1.1 0 0 = -U1.1 1 1 :=
    mul_right_cancel₀ hM1_form.2.2.2 (by linear_combination hU01)
  have hsq_neg1 : (U1.1 1 1) ^ 2 = -1 := by
    rw [hU00_eq] at hUdet; linear_combination -hUdet
  -- No square in ZMod 7 equals -1!
  exact zmod7_no_sq_neg1 (U1.1 1 1) hsq_neg1

/-- **Proposition 5.4** (Exact `Out(F_2) ≅ GL_2(ℤ)` simple-quotient obstruction). -/
theorem proof_prop_5_4_outf2 :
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
  have hpart1 : ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* Q, Function.Surjective φ →
        ∃ x y u : Q,
          x ^ 2 = 1 ∧ y ^ 3 = 1 ∧
          Subgroup.closure ({x, y} : Set Q) = ⊤ ∧
          u * (x * y) * u⁻¹ = (x * y)⁻¹ := by
    intro Q _ _ _ hQ φ hsurj
    have hZ : Subgroup.center Q = ⊥ := center_eq_bot_of_simple_nonabelian hQ
    have hperf : commutator Q = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator Q) with hbot | htop
      · exfalso; apply hQ; intro a b
        have h1 : ⁅a, b⁆ ∈ commutator Q := Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        rw [hbot, Subgroup.mem_bot, commutatorElement_def] at h1
        calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
          _ = b * a := by rw [h1, one_mul]
      · exact htop
    exact gl2Z_quotient_23_real hZ hperf φ hsurj
  refine ⟨hpart1, ?_, psl2_7_not_gl2Z_quotient, ?_⟩
  · intro φ hsurj
    have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
    have hnab : ¬ IsAbelianGroup (alternatingGroup (Fin 6)) := by
      intro hab
      let a : alternatingGroup (Fin 6) :=
        ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul,
            Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1),
            Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 2)]; rfl⟩
      let b : alternatingGroup (Fin 6) :=
        ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul,
            Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 2),
            Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3)]; rfl⟩
      have h := congrFun (congrArg DFunLike.coe (congrArg Subtype.val (hab a b))) 0
      revert h; decide
    obtain ⟨x, y, _, hx2, hy3, hcl, _⟩ := hpart1 (alternatingGroup (Fin 6)) hnab φ hsurj
    exact a6_not_23_generated x y hx2 hy3 hcl
  · intro Q _ _ _ hQ hnon23 φ hsurj
    obtain ⟨x, y, _, hx2, hy3, hcl, _⟩ := hpart1 Q hQ φ hsurj
    exact hnon23 x y hx2 hy3 hcl

end OutF2Obstruction

section BoundaryHomologyThm14

/-- Surjectivity of `SL_g(ℤ) →* SL_g(ZMod p)` for `g ≥ 2` and prime `p`, via transvections. -/
private lemma slReduction_surjective (g p : ℕ) (hg : 2 ≤ g) [Fact (Nat.Prime p)] :
    Function.Surjective (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) :
      Matrix.SpecialLinearGroup (Fin g) ℤ →* Matrix.SpecialLinearGroup (Fin g) (ZMod p)) := by
  have : Nontrivial (Fin g) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  set f := (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) :
      Matrix.SpecialLinearGroup (Fin g) ℤ →* Matrix.SpecialLinearGroup (Fin g) (ZMod p))
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  intro M _
  have hT : ∀ (i j : Fin g) (hij : i ≠ j) (a : ZMod p),
      Matrix.SpecialLinearGroup.transvection hij a ∈ f.range := by
    intro i j hij a
    refine ⟨Matrix.SpecialLinearGroup.transvection hij (a.val : ℤ), ?_⟩
    apply Subtype.ext; apply Matrix.ext; intro r s
    change (Matrix.SpecialLinearGroup.transvection hij (a.val : ℤ)).1.map (Int.castRingHom (ZMod p)) r s =
      (Matrix.SpecialLinearGroup.transvection hij a).1 r s
    simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.single, Matrix.one_apply]
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' (fun X => X ∈ f.range) M ?_ hT
    (fun A B hA hB => f.range.mul_mem hA hB)
  intro i j hij c hc
  have hsingle_mul : ∀ (a b c d : Fin g) (x y : ZMod p),
      Matrix.single a b x * Matrix.single c d y =
        if b = c then Matrix.single a d (x * y) else 0 := by
    intro a b c d x y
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
      apply Finset.sum_eq_zero; intro k _
      by_cases hbk : b = k
      · subst hbk; simp [Ne.symm hbc]
      · simp [hbk]
  have htr3 : ∀ (a : ZMod p), a ≠ 0 →
      (Matrix.SpecialLinearGroup.transvection hij a).1 *
        (Matrix.SpecialLinearGroup.transvection hij.symm (-a⁻¹)).1 *
        (Matrix.SpecialLinearGroup.transvection hij a).1 =
        (1 : Matrix (Fin g) (Fin g) (ZMod p)) - Matrix.single i i 1 - Matrix.single j j 1 +
        Matrix.single i j a + Matrix.single j i (-a⁻¹) := by
    intro a ha
    have hneg1 : ∀ u v : Fin g, Matrix.single u v (-1 : ZMod p) = -Matrix.single u v 1 := fun u v => by
      apply Matrix.ext; intro r s; by_cases h : u = r ∧ v = s <;> simp [Matrix.single, h]
    have hnega : Matrix.single i j (-a) = -Matrix.single i j a := by
      apply Matrix.ext; intro r s; by_cases h : i = r ∧ j = s <;> simp [Matrix.single, h]
    simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hsingle_mul, hij.symm, ↓reduceIte,
      mul_neg, neg_mul, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha, one_mul, add_zero]
    rw [hneg1 i i, hneg1 j j, hnega]
    abel
  have hfac : Matrix.SpecialLinearGroup.diag2n hij c hc =
      Matrix.SpecialLinearGroup.transvection hij c *
      Matrix.SpecialLinearGroup.transvection hij.symm (-c⁻¹) *
      Matrix.SpecialLinearGroup.transvection hij c *
      (Matrix.SpecialLinearGroup.transvection hij 1 *
        Matrix.SpecialLinearGroup.transvection hij.symm (-1) *
        Matrix.SpecialLinearGroup.transvection hij 1)⁻¹ := by
    apply eq_mul_inv_of_mul_eq
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [htr3 c hc, show (-1 : ZMod p) = -(1 : ZMod p)⁻¹ by simp, htr3 1 one_ne_zero, inv_one]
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
  exact f.range.mul_mem (f.range.mul_mem (f.range.mul_mem (hT i j hij c) (hT j i hij.symm (-c⁻¹)))
    (hT i j hij c))
    (f.range.inv_mem (f.range.mul_mem (f.range.mul_mem (hT i j hij 1) (hT j i hij.symm (-1)))
      (hT i j hij 1)))

private lemma slReductionPSL_surjective (g p : ℕ) (hg : 2 ≤ g) [Fact (Nat.Prime p)] :
    Function.Surjective (slReductionPSL g p) :=
  (QuotientGroup.mk'_surjective _).comp (slReduction_surjective g p hg)

/-- Every matrix `A ∈ GL_g(𝔽_p)` (`g ≥ 3`) that commutes with every transvection up to scalars
is itself a scalar matrix! -/
private lemma scalar_of_comm_transvections_mod_scalar {g p : ℕ} (hg : 3 ≤ g) [Fact (Nat.Prime p)]
    (A : Matrix.GeneralLinearGroup (Fin g) (ZMod p))
    (hcomm : ∀ (i j : Fin g) (hij : i ≠ j),
      ∃ c : ZMod p, A.1 * (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod p)).1 * A⁻¹.1 =
        c • (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod p)).1) :
    IsScalarMat A.1 := by
  -- For any i ≠ j, comparing traces (since g ≥ 3, pick k ∉ {i, j}) or eigenvalues forces c = 1!
  have hcomm1 : ∀ (i j : Fin g) (hij : i ≠ j),
      A.1 * (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod p)).1 =
      (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod p)).1 * A.1 := by
    intro i j hij
    obtain ⟨c, hc⟩ := hcomm i j hij
    -- Since g ≥ 3, pick k ≠ i, j! Wait: det(A T A⁻¹) = det(T) = 1, while det(c • T) = c^g — even better:
    -- Let T = 1 + E_{ij}. Then (A T A⁻¹ - 1)^2 = 0, so (c T - 1)^2 = (c - 1)^2 I + 2 c (c - 1) E_{ij} = 0!
    -- At diagonal entry (k, k) (or any diagonal entry!): (c - 1)^2 = 0 => c = 1!!
    have hT_sq : ((Matrix.SpecialLinearGroup.transvection hij (1 : ZMod p)).1 - 1) *
        ((Matrix.SpecialLinearGroup.transvection hij (1 : ZMod p)).1 - 1) = 0 := by
      apply Matrix.ext; intro r s
      simp only [Matrix.SpecialLinearGroup.transvection_coe, add_sub_cancel_left,
        Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases h2 : i = k ∧ j = s
      · by_cases h1 : i = r ∧ j = k
        · exact absurd (h2.1.trans h1.2.symm) hij
        · simp only [h1, ↓reduceIte, zero_mul]
      · simp only [h2, ↓reduceIte, mul_zero]
    have hconj_sq : (A.1 * (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod p)).1 * A⁻¹.1 - 1) *
        (A.1 * (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod p)).1 * A⁻¹.1 - 1) = 0 := by
      have hAAinv : A.1 * A⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel A)
      have hAinvA : A⁻¹.1 * A.1 = 1 := congrArg Units.val (inv_mul_cancel A)
      have hsub : A.1 * (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod p)).1 * A⁻¹.1 - 1 =
          A.1 * ((Matrix.SpecialLinearGroup.transvection hij (1 : ZMod p)).1 - 1) * A⁻¹.1 := by
        rw [mul_sub, sub_mul, Matrix.mul_one, hAAinv]
      rw [hsub]
      calc A.1 * ((Matrix.SpecialLinearGroup.transvection hij 1).1 - 1) * A⁻¹.1 *
            (A.1 * ((Matrix.SpecialLinearGroup.transvection hij 1).1 - 1) * A⁻¹.1)
          = A.1 * ((Matrix.SpecialLinearGroup.transvection hij 1).1 - 1) * (A⁻¹.1 * A.1) *
            ((Matrix.SpecialLinearGroup.transvection hij 1).1 - 1) * A⁻¹.1 := by simp [Matrix.mul_assoc]
        _ = A.1 * (((Matrix.SpecialLinearGroup.transvection hij 1).1 - 1) *
            ((Matrix.SpecialLinearGroup.transvection hij 1).1 - 1)) * A⁻¹.1 := by
            rw [hAinvA, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 0 := by rw [hT_sq, Matrix.mul_zero, Matrix.zero_mul]
    rw [hc] at hconj_sq
    have hc1 : c = 1 := by
      have e := congrFun (congrFun hconj_sq i) i
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
        Matrix.single, Matrix.zero_apply] at e
      rw [Finset.sum_eq_single i] at e
      · simp [hij.symm] at e
        exact sub_eq_zero.mp e
      · intro x _ hxi; simp [hxi, Ne.symm hxi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hc1, one_smul] at hc
    have hAinvA : A⁻¹.1 * A.1 = 1 := congrArg Units.val (inv_mul_cancel A)
    calc A.1 * (Matrix.SpecialLinearGroup.transvection hij 1).1
        = (A.1 * (Matrix.SpecialLinearGroup.transvection hij 1).1 * A⁻¹.1) * A.1 := by
            rw [Matrix.mul_assoc, hAinvA, Matrix.mul_one]
      _ = (Matrix.SpecialLinearGroup.transvection hij 1).1 * A.1 := by rw [hc]
  -- Now A commutes with every transvection 1 + E_{ij}, hence A is scalar!
  have hoff : ∀ i j : Fin g, i ≠ j → A.1 i j = 0 := by
    intro i j hij
    have hc := hcomm1 j i hij.symm
    rw [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul] at hc
    have h := congrFun (congrFun hc j) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single] at h
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at h
    · simp [hij] at h; exact h
    · intro x _ hxi; simp [Ne.symm hxi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro x _ hxj; simp [Ne.symm hxj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdiag : ∀ i : Fin g, A.1 i i = A.1 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro i
    by_cases hi : i = ⟨0, by omega⟩
    · rw [hi]
    · have hc := hcomm1 ⟨0, by omega⟩ i (Ne.symm hi)
      rw [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul] at hc
      have h := congrFun (congrFun hc ⟨0, by omega⟩) i
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single] at h
      rw [Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single i] at h
      · simp at h; exact h.symm
      · intro x _ hxi; simp [Ne.symm hxi]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · intro x _ hx0; simp [Ne.symm hx0]
      · intro h0'; exact absurd (Finset.mem_univ (⟨0, by omega⟩ : Fin g)) h0'
  refine ⟨A.1 ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
  apply Matrix.ext; intro i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.scalar_apply, hdiag i]
  · simp [Matrix.scalar_apply, hij, hoff i j hij]

private lemma zmod2_one_eq_neg_one : (1 : ZMod 2) = -1 := by decide

/-- Exact number-theoretic criterion for `-1` being a `g`-th power in `(ZMod p)ˣ`. -/
private lemma exists_pow_eq_neg_one_iff (g p : ℕ) (hg : 3 ≤ g) [Fact (Nat.Prime p)] :
    (∃ c : (ZMod p)ˣ, c ^ g = -1) ↔ (Odd g ∨ p = 2 ∨ 2 ^ (padicValNat 2 g + 1) ∣ p - 1) := by
  have hp : Nat.Prime p := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    constructor
    · intro _; exact Or.inr (Or.inl rfl)
    · intro _; refine ⟨1, ?_⟩; apply Units.ext; change (1 : ZMod 2) ^ g = -1; rw [one_pow]; exact zmod2_one_eq_neg_one
  · -- p is an odd prime!
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have h2dvd : 2 ∣ p - 1 := by rcases hp_odd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
    have hm_pos : 0 < p - 1 := by have := hp.two_le; omega
    obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf α = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card, ZMod.card_units]
    -- Show -1 = α ^ ((p - 1) / 2)!
    have hneg1 : (-1 : (ZMod p)ˣ) = α ^ ((p - 1) / 2) := by
      set h := α ^ ((p - 1) / 2)
      have hh2 : h ^ 2 = 1 := by
        rw [← pow_mul, Nat.div_mul_cancel h2dvd, ← hord]; exact pow_orderOf_eq_one α
      have hhne1 : h ≠ 1 := by
        intro h1
        have hdvd := orderOf_dvd_of_pow_eq_one h1
        rw [hord] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hsq : (h.1 - 1) * (h.1 + 1) = 0 := by
        have hv : h.1 ^ 2 = 1 := congrArg Units.val hh2
        linear_combination hv
      rcases mul_eq_zero.mp hsq with h1 | hm1
      · exact absurd (Units.ext (sub_eq_zero.mp h1)) hhne1
      · exact (Units.ext (eq_neg_of_add_eq_zero_left hm1)).symm
    have hiff_dvd : (∃ c : (ZMod p)ˣ, c ^ g = -1) ↔ Nat.gcd g (p - 1) ∣ (p - 1) / 2 := by
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hα c)
        have hpow : α ^ (k * (g : ℤ) - (((p - 1) / 2 : ℕ) : ℤ)) = 1 := by
          rw [zpow_sub, zpow_mul, hk, zpow_natCast, zpow_natCast, hc, hneg1, mul_inv_cancel]
        have hdvd : ((p - 1 : ℕ) : ℤ) ∣ k * (g : ℤ) - (((p - 1) / 2 : ℕ) : ℤ) := by
          have h := orderOf_dvd_iff_zpow_eq_one.mpr hpow
          rwa [hord] at h
        have hd1 : ((Nat.gcd g (p - 1) : ℕ) : ℤ) ∣ ((p - 1 : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right g (p - 1))
        have hd2 : ((Nat.gcd g (p - 1) : ℕ) : ℤ) ∣ (g : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left g (p - 1))
        have hd3 : ((Nat.gcd g (p - 1) : ℕ) : ℤ) ∣ (((p - 1) / 2 : ℕ) : ℤ) := by
          have hsub := dvd_trans hd1 hdvd
          have hkg := dvd_mul_of_dvd_right hd2 k
          have := dvd_sub hkg hsub
          simpa using this
        exact Int.natCast_dvd_natCast.mp hd3
      · intro hdvd
        -- By Bezout, gcd(g, p - 1) = g * u + (p - 1) * v; multiply by ((p - 1)/2) / gcd!
        rcases hdvd with ⟨q, hq⟩
        let u := Nat.gcdA g (p - 1)
        let v := Nat.gcdB g (p - 1)
        have hbez : (Nat.gcd g (p - 1) : ℤ) = (g : ℤ) * u + ((p - 1 : ℕ) : ℤ) * v :=
          Nat.gcd_eq_gcd_ab g (p - 1)
        refine ⟨α ^ (u * (q : ℤ)), ?_⟩
        rw [hneg1, ← zpow_natCast, ← zpow_mul, hq]
        have hexp : u * (q : ℤ) * (g : ℤ) =
            ((Nat.gcd g (p - 1) * q : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) * (v * (q : ℤ)) := by
          push_cast; linear_combination (q : ℤ) * hbez.symm
        have hαp : α ^ (p - 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one α
        rw [hexp, zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, hαp, one_zpow, inv_one, mul_one]
    rw [hiff_dvd]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hg0 : g ≠ 0 := by omega
    have hpm0 : p - 1 ≠ 0 := by omega
    -- Show gcd(g, p - 1) ∣ (p - 1)/2 ↔ Odd g ∨ 2^(v_2(g)+1) ∣ p - 1!
    have h2val : Nat.gcd g (p - 1) ∣ (p - 1) / 2 ↔ padicValNat 2 g < padicValNat 2 (p - 1) := by
      -- Since (p - 1) = 2 * ((p - 1) / 2), gcd(g, p-1) ∣ (p-1)/2 iff 2 * gcd(g, p-1) ∣ p - 1
      -- iff v_2(2 * gcd(g, p-1)) ≤ v_2(p - 1) iff 1 + min(v_2(g), v_2(p-1)) ≤ v_2(p - 1) iff v_2(g) < v_2(p - 1)!
      have hmul2 : Nat.gcd g (p - 1) ∣ (p - 1) / 2 ↔ 2 * Nat.gcd g (p - 1) ∣ p - 1 := by
        constructor
        · rintro ⟨q, hq⟩; refine ⟨q, ?_⟩
          have := Nat.mul_div_cancel' h2dvd; linarith
        · rintro ⟨q, hq⟩; refine ⟨q, ?_⟩
          have := Nat.mul_div_cancel' h2dvd; linarith
      rw [hmul2]
      constructor
      · intro h
        have hv : padicValNat 2 (2 * Nat.gcd g (p - 1)) ≤ padicValNat 2 (p - 1) :=
          (padicValNat_dvd_iff_le hpm0).mp (dvd_trans pow_padicValNat_dvd h)
        have hgcd0 : Nat.gcd g (p - 1) ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (by omega))
        rw [padicValNat.mul (by decide) hgcd0, padicValNat.self (by decide)] at hv
        -- Also v_2(gcd(g, p-1)) = min(v_2(g), v_2(p-1))!
        have hmin : min (padicValNat 2 g) (padicValNat 2 (p - 1)) ≤ padicValNat 2 (Nat.gcd g (p - 1)) := by
          have hpow_dvd : 2 ^ min (padicValNat 2 g) (padicValNat 2 (p - 1)) ∣ Nat.gcd g (p - 1) :=
            Nat.dvd_gcd
              (dvd_trans (Nat.pow_dvd_pow 2 (min_le_left _ _)) pow_padicValNat_dvd)
              (dvd_trans (Nat.pow_dvd_pow 2 (min_le_right _ _)) pow_padicValNat_dvd)
          exact (padicValNat_dvd_iff_le hgcd0).mp hpow_dvd
        omega
      · intro hlt
        -- Factor out the 2-part of gcd(g, p - 1): gcd(g, p - 1) = 2^a * m with m odd!
        set d := Nat.gcd g (p - 1)
        have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (by omega))
        have hvd_le : padicValNat 2 d ≤ padicValNat 2 g :=
          (padicValNat_dvd_iff_le hg0).mp (dvd_trans pow_padicValNat_dvd (Nat.gcd_dvd_left g (p - 1)))
        set m := d / 2 ^ padicValNat 2 d
        have hd_eq : d = 2 ^ padicValNat 2 d * m := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
        have hm_dvd : m ∣ p - 1 := dvd_trans ⟨2 ^ padicValNat 2 d, by linarith⟩ (Nat.gcd_dvd_right g (p - 1))
        have h2pow_dvd : 2 ^ (padicValNat 2 d + 1) ∣ p - 1 :=
          (padicValNat_dvd_iff_le hpm0).mpr (by omega)
        have hcop : Nat.Coprime (2 ^ (padicValNat 2 d + 1)) m := by
          refine Nat.Coprime.pow_left _ ?_
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          intro h2m
          have hpow1 : 2 ^ (padicValNat 2 d + 1) ∣ d := by
            rcases h2m with ⟨r, hr⟩
            refine ⟨r, ?_⟩
            calc d = 2 ^ padicValNat 2 d * m := hd_eq
              _ = 2 ^ padicValNat 2 d * (2 * r) := by rw [hr]
              _ = 2 ^ (padicValNat 2 d + 1) * r := by rw [pow_succ]; ring
          have := (padicValNat_dvd_iff_le hd0).mp hpow1
          omega
        have hprod := hcop.mul_dvd_of_dvd_of_dvd h2pow_dvd hm_dvd
        have heq : 2 * d = 2 ^ (padicValNat 2 d + 1) * m := by
          conv_lhs => rw [hd_eq]
          rw [pow_succ]; ring
        rwa [heq]
    rw [h2val]
    constructor
    · intro hlt
      by_cases hodd : Odd g
      · exact Or.inl hodd
      · right; right
        exact (padicValNat_dvd_iff_le hpm0).mpr hlt
    · rintro (hodd | hp2' | hdvd)
      · have hvg0 : padicValNat 2 g = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro h2g; rcases hodd with ⟨k, rfl⟩; rcases h2g with ⟨m, hm⟩; omega
        have hvpm : 1 ≤ padicValNat 2 (p - 1) :=
          (padicValNat_dvd_iff_le hpm0).mp (by simpa using h2dvd)
        omega
      · exact absurd hp2' hp2
      · exact (padicValNat_dvd_iff_le hpm0).mp hdvd

/-- Core unconditional Part 2 of Theorem 1.4: exact congruence criterion for extending
`SL_g(ℤ) ↠ PSL_g(𝔽_p)` to `GL_g(ℤ)`. -/
theorem gl_extension_iff (g p : ℕ) (hg : 3 ≤ g) [Fact (Nat.Prime p)] :
    (∃ Φ : Matrix.GeneralLinearGroup (Fin g) ℤ →* PSL g (ZMod p),
        Φ.comp (slToGL g) = slReductionPSL g p) ↔
    (Odd g ∨ p = 2 ∨ 2 ^ (padicValNat 2 g + 1) ∣ p - 1) := by
  rw [← exists_pow_eq_neg_one_iff g p hg]
  -- Reflection matrix r = diag(-1, 1, ..., 1) ∈ GL_g(ℤ).
  let rZ : Matrix.GeneralLinearGroup (Fin g) ℤ :=
    ⟨Matrix.diagonal (fun i : Fin g => if i.1 = 0 then (-1 : ℤ) else 1),
     Matrix.diagonal (fun i : Fin g => if i.1 = 0 then (-1 : ℤ) else 1),
     by apply Matrix.ext; intro i j; by_cases h : i = j
        · subst h; simp; split_ifs <;> norm_num
        · simp [h],
     by apply Matrix.ext; intro i j; by_cases h : i = j
        · subst h; simp; split_ifs <;> norm_num
        · simp [h]⟩
  let rP : Matrix.GeneralLinearGroup (Fin g) (ZMod p) :=
    Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod p)) rZ
  have hrP_det : rP.1.det = -1 := by
    have hrZ_det : rZ.1.det = -1 := by
      change (Matrix.diagonal (fun i : Fin g => if i.1 = 0 then (-1 : ℤ) else 1)).det = -1
      rw [Matrix.det_diagonal]
      have h0 : (⟨0, by omega⟩ : Fin g) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ h0]
      have hrest : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin g), (if i.1 = 0 then (-1 : ℤ) else 1) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
        have h0' : i.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [h0']
      simp [hrest]
    change (rZ.1.map (Int.castRingHom (ZMod p))).det = -1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hrZ_det, map_neg, map_one]
  constructor
  · rintro ⟨Φ, hΦ⟩
    -- Φ(rZ) = toPSL U for some U ∈ SL_g(ZMod p); then A := rP⁻¹ * U commutes with all transvections mod scalars!
    obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective (Φ rZ)
    set A : Matrix.GeneralLinearGroup (Fin g) (ZMod p) := rP⁻¹ * Matrix.SpecialLinearGroup.toGL U
    have hA_scalar : IsScalarMat A.1 := by
      refine scalar_of_comm_transvections_mod_scalar hg A fun i j hij => ?_
      -- Lift transvection hij 1 to SL_g(ℤ)!
      let T_Z : Matrix.SpecialLinearGroup (Fin g) ℤ := Matrix.SpecialLinearGroup.transvection hij 1
      let T_P : Matrix.SpecialLinearGroup (Fin g) (ZMod p) := Matrix.SpecialLinearGroup.transvection hij 1
      have hred_T : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) T_Z = T_P := by
        apply Subtype.ext; apply Matrix.ext; intro r s
        change (T_Z.1.map (Int.castRingHom (ZMod p))) r s = T_P.1 r s
        simp [T_Z, T_P, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single, Matrix.one_apply]
      -- Conjugate T_Z by rZ inside SL_g(ℤ)!
      let T'_Z : Matrix.SpecialLinearGroup (Fin g) ℤ :=
        ⟨rZ.1 * T_Z.1 * rZ⁻¹.1, by
          rw [Matrix.det_mul, Matrix.det_mul, T_Z.2, mul_one, ← Matrix.det_mul]
          change (rZ * rZ⁻¹).1.det = 1; rw [mul_inv_cancel]; exact Matrix.det_one⟩
      have hconj_Z : slToGL g T'_Z = rZ * slToGL g T_Z * rZ⁻¹ := Units.ext rfl
      have hΦ_eq : slReductionPSL g p T'_Z = toPSL g (ZMod p) (U * T_P * U⁻¹) := by
        have h1 := congrArg Φ hconj_Z
        have h2 : Φ (slToGL g T'_Z) = slReductionPSL g p T'_Z :=
          congrFun (congrArg DFunLike.coe hΦ) T'_Z
        have h3 : Φ (slToGL g T_Z) = toPSL g (ZMod p) T_P := by
          rw [show Φ (slToGL g T_Z) = slReductionPSL g p T_Z from congrFun (congrArg DFunLike.coe hΦ) T_Z]
          change toPSL g (ZMod p) (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) T_Z) = _
          rw [hred_T]
        have hU' : toPSL g (ZMod p) U = Φ rZ := hU
        rw [h2, map_mul, map_mul, map_inv, h3, ← hU', ← map_mul, ← map_inv, ← map_mul] at h1
        exact h1
      have hred_T' : (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) T'_Z).1 =
          rP.1 * T_P.1 * rP⁻¹.1 := by
        change (rZ.1 * T_Z.1 * rZ⁻¹.1).map (Int.castRingHom (ZMod p)) = _
        rw [Matrix.map_mul, Matrix.map_mul]
        have hTmap : T_Z.1.map (Int.castRingHom (ZMod p)) = T_P.1 := congrArg Subtype.val hred_T
        rw [hTmap]; rfl
      -- From toPSL(T'_P) = toPSL(U * T_P * U⁻¹), T'_P⁻¹ * (U * T_P * U⁻¹) ∈ center(SL_g(ZMod p))!
      have hcent := (QuotientGroup.eq).mp hΦ_eq
      -- Any central element of SL_g(ZMod p) is scalar!
      have hZ_sc : ∀ Z : Matrix.SpecialLinearGroup (Fin g) (ZMod p),
          Z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin g) (ZMod p)) → IsScalarMat Z.1 := by
        intro Z hZ
        refine scalar_of_comm_transvections_mod_scalar hg (Matrix.SpecialLinearGroup.toGL Z) fun a b hab => ?_
        refine ⟨1, ?_⟩
        rw [one_smul]
        have hZc := congrArg Subtype.val (Subgroup.mem_center_iff.mp hZ (Matrix.SpecialLinearGroup.transvection hab 1))
        change (Matrix.SpecialLinearGroup.transvection hab 1).1 * Z.1 =
          Z.1 * (Matrix.SpecialLinearGroup.transvection hab 1).1 at hZc
        have hZinv : Z.1 * Z⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel Z)
        change Z.1 * (Matrix.SpecialLinearGroup.transvection hab 1).1 * Z⁻¹.1 = _
        rw [← hZc, Matrix.mul_assoc, hZinv, Matrix.mul_one]
      rcases hZ_sc _ hcent with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      -- U * T_P * U⁻¹ = c • (rP * T_P * rP⁻¹), so (rP⁻¹ * U) * T_P * (rP⁻¹ * U)⁻¹ = c • T_P!
      have hUT : (U * T_P * U⁻¹).1 = c • (rP.1 * T_P.1 * rP⁻¹.1) := by
        set T'_P := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) T'_Z
        have h1 : U * T_P * U⁻¹ = T'_P * (T'_P⁻¹ * (U * T_P * U⁻¹)) := by group
        have h2 := congrArg Subtype.val h1
        change (U * T_P * U⁻¹).1 = T'_P.1 * (T'_P⁻¹ * (U * T_P * U⁻¹)).1 at h2
        rw [hc, hred_T'] at h2
        rw [h2]; apply Matrix.ext; intro r s
        simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
      have hrr : rP⁻¹.1 * rP.1 = 1 := congrArg Units.val (inv_mul_cancel rP)
      change (rP⁻¹.1 * U.1) * T_P.1 * (U⁻¹.1 * rP.1) = c • T_P.1
      calc (rP⁻¹.1 * U.1) * T_P.1 * (U⁻¹.1 * rP.1)
          = rP⁻¹.1 * (U.1 * T_P.1 * U⁻¹.1) * rP.1 := by simp [Matrix.mul_assoc]
        _ = rP⁻¹.1 * (c • (rP.1 * T_P.1 * rP⁻¹.1)) * rP.1 := by rw [← hUT]; rfl
        _ = c • ((rP⁻¹.1 * rP.1) * T_P.1 * (rP⁻¹.1 * rP.1)) := by
            simp [Matrix.mul_assoc]
        _ = c • T_P.1 := by rw [hrr, Matrix.one_mul, Matrix.mul_one]
    rcases hA_scalar with ⟨c, hc⟩
    -- Take det of U = rP * A = c • rP: 1 = det(U) = c^g * det(rP) = c^g * (-1)!
    have hU_eq : U.1 = c • rP.1 := by
      have h1 : U.1 = rP.1 * A.1 := by
        change U.1 = rP.1 * (rP⁻¹.1 * U.1)
        rw [← Matrix.mul_assoc, show rP.1 * rP⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel rP),
          Matrix.one_mul]
      rw [h1, hc]
      apply Matrix.ext; intro i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
    have hdet1 : c ^ g * (-1) = 1 := by
      have hd := U.2
      rw [hU_eq, Matrix.det_smul, Fintype.card_fin, hrP_det] at hd
      exact hd
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega : g ≠ 0), zero_mul] at hdet1; exact zero_ne_one hdet1
    refine ⟨Units.mk0 c hc0, ?_⟩
    apply Units.ext; change c ^ g = -1; linear_combination -hdet1
  · rintro ⟨c, hc⟩
    -- Explicit extension Φ : GL_g(ℤ) →* PSL_g(ZMod p) sending M ↦ toPSL (M_mod_p) if det M = 1,
    -- and M ↦ toPSL (c • M_mod_p) if det M = -1!
    have hcg : c.1 ^ g = -1 := congrArg Units.val hc
    have hdet_pm : ∀ M : Matrix.GeneralLinearGroup (Fin g) ℤ, M.1.det = 1 ∨ M.1.det = -1 := by
      intro M
      have hunit : IsUnit M.1.det := by
        refine ⟨⟨M.1.det, M⁻¹.1.det, ?_, ?_⟩, rfl⟩
        · rw [← Matrix.det_mul]; change (M * M⁻¹).1.det = 1; rw [mul_inv_cancel]; exact Matrix.det_one
        · rw [← Matrix.det_mul]; change (M⁻¹ * M).1.det = 1; rw [inv_mul_cancel]; exact Matrix.det_one
      exact Int.isUnit_iff.mp hunit
    let liftSL : Matrix.GeneralLinearGroup (Fin g) ℤ → Matrix.SpecialLinearGroup (Fin g) (ZMod p) :=
      fun M =>
        if h : M.1.det = 1 then
          ⟨M.1.map (Int.castRingHom (ZMod p)), by
            rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_one]⟩
        else
          ⟨c.1 • M.1.map (Int.castRingHom (ZMod p)), by
            have hdm1 : M.1.det = -1 := (hdet_pm M).resolve_left h
            rw [Matrix.det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
              hdm1, map_neg, map_one, hcg]
            ring⟩
    let Φ_fun : Matrix.GeneralLinearGroup (Fin g) ℤ → PSL g (ZMod p) :=
      fun M => toPSL g (ZMod p) (liftSL M)
    have hΦ_mul : ∀ A B : Matrix.GeneralLinearGroup (Fin g) ℤ, Φ_fun (A * B) = Φ_fun A * Φ_fun B := by
      intro A B
      simp only [Φ_fun, ← map_mul]
      have hAB_det : (A * B).1.det = A.1.det * B.1.det := Matrix.det_mul A.1 B.1
      rcases hdet_pm A with hA | hA <;> rcases hdet_pm B with hB | hB
      · have hAB : (A * B).1.det = 1 := by rw [hAB_det, hA, hB, mul_one]
        congr 1; apply Subtype.ext
        simp only [liftSL, hA, hB, hAB, ↓reduceDIte]
        change (A.1 * B.1).map (Int.castRingHom (ZMod p)) =
          A.1.map (Int.castRingHom (ZMod p)) * B.1.map (Int.castRingHom (ZMod p))
        exact Matrix.map_mul
      · have hAB : (A * B).1.det ≠ 1 := by rw [hAB_det, hA, hB]; omega
        have hBne : B.1.det ≠ 1 := by omega
        congr 1; apply Subtype.ext
        simp only [liftSL, hA, hBne, hAB, ↓reduceDIte]
        change c.1 • (A.1 * B.1).map (Int.castRingHom (ZMod p)) =
          A.1.map (Int.castRingHom (ZMod p)) * (c.1 • B.1.map (Int.castRingHom (ZMod p)))
        rw [Matrix.map_mul, Matrix.mul_smul]
      · have hAB : (A * B).1.det ≠ 1 := by rw [hAB_det, hA, hB]; omega
        have hAne : A.1.det ≠ 1 := by omega
        congr 1; apply Subtype.ext
        simp only [liftSL, hAne, hB, hAB, ↓reduceDIte]
        change c.1 • (A.1 * B.1).map (Int.castRingHom (ZMod p)) =
          (c.1 • A.1.map (Int.castRingHom (ZMod p))) * B.1.map (Int.castRingHom (ZMod p))
        rw [Matrix.map_mul, Matrix.smul_mul]
      · have hAB : (A * B).1.det = 1 := by rw [hAB_det, hA, hB]; ring
        have hAne : A.1.det ≠ 1 := by omega
        have hBne : B.1.det ≠ 1 := by omega
        -- Differ by scalar matrix c^2 • I_g ∈ center(SL_g(ZMod p))!
        change QuotientGroup.mk (liftSL (A * B)) = QuotientGroup.mk (liftSL A * liftSL B)
        rw [QuotientGroup.eq, Subgroup.mem_center_iff]
        intro X
        apply Subtype.ext; apply Matrix.ext; intro i j
        have hdiff : ((liftSL (A * B))⁻¹ * (liftSL A * liftSL B)).1 =
            Matrix.scalar (Fin g) (c.1 * c.1) := by
          have hAB_val : (liftSL (A * B)).1 = (A.1 * B.1).map (Int.castRingHom (ZMod p)) := by
            simp only [liftSL, hAB, ↓reduceDIte]; rfl
          have hA_val : (liftSL A).1 = c.1 • A.1.map (Int.castRingHom (ZMod p)) := by
            simp only [liftSL, hAne, ↓reduceDIte]
          have hB_val : (liftSL B).1 = c.1 • B.1.map (Int.castRingHom (ZMod p)) := by
            simp only [liftSL, hBne, ↓reduceDIte]
          have hprod : (liftSL A).1 * (liftSL B).1 = (c.1 * c.1) • (liftSL (A * B)).1 := by
            rw [hA_val, hB_val, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, ← hAB_val]
          change (liftSL (A * B))⁻¹.1 * ((liftSL A).1 * (liftSL B).1) = Matrix.scalar (Fin g) (c.1 * c.1)
          rw [hprod, Matrix.mul_smul, show (liftSL (A * B))⁻¹.1 * (liftSL (A * B)).1 = 1 from
            congrArg Subtype.val (inv_mul_cancel (liftSL (A * B)))]
          apply Matrix.ext; intro r s; by_cases hrs : r = s <;> simp [Matrix.scalar_apply, hrs]
        change (X.1 * ((liftSL (A * B))⁻¹ * (liftSL A * liftSL B)).1) i j =
          (((liftSL (A * B))⁻¹ * (liftSL A * liftSL B)).1 * X.1) i j
        rw [hdiff]; simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    refine ⟨{ toFun := Φ_fun
              map_one' := by
                have h1 : liftSL 1 = 1 := by
                  apply Subtype.ext
                  have hd1 : (1 : Matrix.GeneralLinearGroup (Fin g) ℤ).1.det = 1 := Matrix.det_one
                  simp only [liftSL, hd1, ↓reduceDIte]
                  apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [h]
                change toPSL g (ZMod p) (liftSL 1) = 1
                rw [h1, map_one]
              map_mul' := hΦ_mul }, ?_⟩
    ext M
    change toPSL g (ZMod p) (liftSL (slToGL g M)) =
      toPSL g (ZMod p) (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) M)
    congr 1; apply Subtype.ext
    have hdet : (slToGL g M).1.det = 1 := M.2
    simp only [liftSL, hdet, ↓reduceDIte]
    rfl

/-- **Theorem 1.4** (Boundary-homology finite simple quotients, `g ≥ 3`). -/
theorem proof_thm_1_4_hom (hBMS : BMS1967Input) (g : ℕ) (hg : 3 ≤ g) :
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
  have hpart2 : ∀ p : ℕ, Nat.Prime p →
      ((∃ Φ : Matrix.GeneralLinearGroup (Fin g) ℤ →* PSL g (ZMod p),
          Φ.comp (slToGL g) = slReductionPSL g p) ↔
        (Odd g ∨ p = 2 ∨ 2 ^ (padicValNat 2 g + 1) ∣ p - 1)) := fun p hp => by
    have : Fact (Nat.Prime p) := ⟨hp⟩
    exact gl_extension_iff g p hg
  refine ⟨?_, hpart2, ?_⟩
  · -- Part 1: SL_g(ℤ) classification via hBMS + surjectivity of slReductionPSL!
    intro Q _ _ _ hQ
    constructor
    · rintro ⟨φ, hsurj⟩
      obtain ⟨p, hp, e, _⟩ := hBMS g hg Q hQ φ hsurj
      exact ⟨p, hp, ⟨e⟩⟩
    · rintro ⟨p, hp, ⟨e⟩⟩
      have : Fact (Nat.Prime p) := ⟨hp⟩
      exact ⟨e.symm.toMonoidHom.comp (slReductionPSL g p),
        e.symm.surjective.comp (slReductionPSL_surjective g p (by omega))⟩
  · -- Part 3: GL_g(ℤ) classification via hBMS + hpart2!
    intro Q _ _ _ hQ
    constructor
    · rintro ⟨φ, hsurj⟩
      -- Since SL_g(ℤ) has index 2 in GL_g(ℤ) and Q is non-abelian simple, φ(SL_g(ℤ)) = Q!
      have hSL_surj : Function.Surjective (φ.comp (slToGL g)) := by
        let K := (slToGL g).range
        have hKnorm : K.Normal := by
          constructor
          rintro _ ⟨M, rfl⟩ G
          refine ⟨⟨G.1 * M.1 * G⁻¹.1, by
            rw [Matrix.det_mul, Matrix.det_mul, M.2, mul_one, ← Matrix.det_mul]
            change (G * G⁻¹).1.det = 1; rw [mul_inv_cancel]; exact Matrix.det_one⟩, Units.ext rfl⟩
        have hmap_norm : (K.map φ).Normal := by
          constructor
          rintro _ ⟨a, ha, rfl⟩ q
          obtain ⟨M, rfl⟩ := hsurj q
          exact ⟨M * a * M⁻¹, hKnorm.conj_mem a ha M, by simp⟩
        let : (K.map φ).Normal := hmap_norm
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (K.map φ) with hbot | htop
        · exfalso; apply hQ; intro q₁ q₂
          -- If φ kills SL_g(ℤ), then φ factors through det : GL_g(ℤ) → {±1}, so Q is abelian!
          obtain ⟨M₁, rfl⟩ := hsurj q₁
          obtain ⟨M₂, rfl⟩ := hsurj q₂
          have hcomm_in_K : M₁ * M₂ * M₁⁻¹ * M₂⁻¹ ∈ K := by
            refine ⟨⟨(M₁ * M₂ * M₁⁻¹ * M₂⁻¹).1, ?_⟩, Units.ext rfl⟩
            change (M₁.1 * M₂.1 * M₁⁻¹.1 * M₂⁻¹.1).det = 1
            rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
            have h1 : M₁.1.det * M₁⁻¹.1.det = 1 := by
              rw [← Matrix.det_mul]; change (M₁ * M₁⁻¹).1.det = 1; rw [mul_inv_cancel]; exact Matrix.det_one
            have h2 : M₂.1.det * M₂⁻¹.1.det = 1 := by
              rw [← Matrix.det_mul]; change (M₂ * M₂⁻¹).1.det = 1; rw [mul_inv_cancel]; exact Matrix.det_one
            linear_combination (M₂.1.det * M₂⁻¹.1.det) * h1 + h2
          have h1 : φ (M₁ * M₂ * M₁⁻¹ * M₂⁻¹) = 1 := by
            have := Subgroup.mem_map_of_mem φ hcomm_in_K
            rw [hbot, Subgroup.mem_bot] at this; exact this
          rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
          calc φ M₁ * φ M₂ = (φ M₁ * φ M₂ * (φ M₁)⁻¹ * (φ M₂)⁻¹) * (φ M₂ * φ M₁) := by group
            _ = φ M₂ * φ M₁ := by rw [h1, one_mul]
        · intro q
          have hq : q ∈ K.map φ := by rw [htop]; trivial
          rcases hq with ⟨_, ⟨M, rfl⟩, rfl⟩
          exact ⟨M, rfl⟩
      obtain ⟨p, hp, e, he⟩ := hBMS g hg Q hQ (φ.comp (slToGL g)) hSL_surj
      have hcong := (hpart2 p hp).mp ⟨e.toMonoidHom.comp φ, by
        ext M; exact he M⟩
      exact ⟨p, hp, hcong, ⟨e⟩⟩
    · rintro ⟨p, hp, hcong, ⟨e⟩⟩
      have : Fact (Nat.Prime p) := ⟨hp⟩
      obtain ⟨Φ, hΦ⟩ := (hpart2 p hp).mpr hcong
      have hΦ_surj : Function.Surjective Φ := by
        intro y
        obtain ⟨M, rfl⟩ := slReductionPSL_surjective g p (by omega) y
        exact ⟨slToGL g M, congrFun (congrArg DFunLike.coe hΦ) M⟩
      exact ⟨e.symm.toMonoidHom.comp Φ, e.symm.surjective.comp hΦ_surj⟩

end BoundaryHomologyThm14

end Handlebody081.Homology

end
