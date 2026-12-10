/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Handlebody081.Defs.ExternalHypotheses
public import Handlebody081.TQFT.Genus2PSL4
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# General-Genus Fibonacci TQFT Quotients and Algebraic Duality (`g ≥ 2`)

Proves the unconditional Verlinde non-self-duality inequality
`4 * D_{g-1} - D_g - 1 > 0` for all `g ≥ 2` via the exact recurrence
`Δ_{n+1} = D_n + Δ_n` (`Δ_n := 4 D_n - D_{n+1}`), and assembles Theorem 6.1,
Proposition 6.3, and Theorem 1.5 from the unconditional genus-2 theorem (`Genus2PSL4`)
and the explicit `TQFTGeneralInput` hypothesis for `g ≥ 3`.
-/

@[expose] public section

namespace Handlebody081.TQFT

open Handlebody081

/-- Stronger invariant including `2 * D_n ≤ D_{n+1}` for all `n ≥ 1`, which closes both
`D_{n+1} ≤ D_{n+2}` and `D_{n+1} + 3 ≤ 4 * D_n` by pure linear arithmetic! -/
private lemma verlinde_strong_invariants (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ verlindeDim n ∧ 2 * verlindeDim n ≤ verlindeDim (n + 1) ∧
    verlindeDim (n + 1) + 3 ≤ 4 * verlindeDim n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- n = 1: D_1 = 2, D_2 = 5
      decide
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      obtain ⟨hD2, hdouble, hgap⟩ := ih hm
      have hrec : verlindeDim (m + 1 + 1 + 1) =
          5 * verlindeDim (m + 1 + 1) - 5 * verlindeDim (m + 1) := rfl
      refine ⟨by omega, ?_, ?_⟩
      · -- Need 2 * D_{m+2} ≤ 5 * D_{m+2} - 5 * D_{m+1}, i.e. 5 * D_{m+1} ≤ 3 * D_{m+2}
        -- Follows immediately from 2 * D_{m+1} ≤ D_{m+2} (gives 6 * D_{m+1} ≤ 3 * D_{m+2})!
        omega
      · -- Need (5 * D_{m+2} - 5 * D_{m+1}) + 3 ≤ 4 * D_{m+2}, i.e. D_{m+2} + 3 ≤ 5 * D_{m+1}!
        -- Follows immediately from D_{m+2} + 3 ≤ 4 * D_{m+1}!
        omega

/-- Unconditional non-self-duality multiplicity gap `m_1 - m_2 = 4 D_{g-1} - D_g - 1 > 0`
for all `g ≥ 2`. -/
theorem verlinde_non_self_dual (g : ℕ) (hg : 2 ≤ g) :
    0 < 4 * verlindeDim (g - 1) - verlindeDim g - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hgap := (verlinde_strong_invariants n hn).2.2
  simp only [Nat.add_sub_cancel]
  omega

/-- Every element of `Multiplicative (ZMod 2)` is either `1` or `Multiplicative.ofAdd 1`. -/
private lemma multZMod2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  have hz : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases hz (Multiplicative.toAdd x) with h0 | h1
  · left; exact Multiplicative.toAdd.injective (by simpa using h0)
  · right; exact Multiplicative.toAdd.injective (by simpa using h1)

/-- Build an involution action `Multiplicative (ZMod 2) →* MulAut Q` from `τ * τ = 1`. -/
private def involutionAction {Q : Type*} [Group Q] (τ : MulAut Q) (hτ : τ * τ = 1) :
    Multiplicative (ZMod 2) →* MulAut Q where
  toFun s := if s = 1 then 1 else τ
  map_one' := by simp
  map_mul' a b := by
    have h1ne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
      intro h
      have := congrArg Multiplicative.toAdd h
      simp at this
    have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      apply Multiplicative.toAdd.injective
      change (1 : ZMod 2) + 1 = 0
      decide
    rcases multZMod2_cases a with rfl | rfl <;> rcases multZMod2_cases b with rfl | rfl
    · simp
    · simp [h1ne]
    · simp [h1ne]
    · simp [h1ne, hsq, hτ]

/-- **Proposition 6.3** (Extended `Mod^±(V_g)` via purely algebraic duality). -/
theorem proof_prop_6_3_tqft_duality (T : HandlebodyTower) (hTQFT : TQFTGeneralInput T) :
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
  refine ⟨proof_prop_6_3_g2, ?_⟩
  intro g hg B
  let H := T.datum g hg false
  obtain ⟨Q, instG, instF, instS, φ, τ, hB, hnab, hsurj, htw_ne, _, hτ2, hτout, hconj⟩ :=
    hTQFT.inf_quotients g hg B
  let α := involutionAction τ hτ2
  have h1ne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
    intro h; have := congrArg Multiplicative.toAdd h; simp at this
  have hα_compat : ∀ (s : Multiplicative (ZMod 2)) (x : H.ModPlus),
      φ (H.reflAction s x) = α s (φ x) := by
    intro s x
    rcases multZMod2_cases s with rfl | rfl
    · simp [α, involutionAction]
    · simp only [α, involutionAction, MonoidHom.coe_mk, OneHom.coe_mk, h1ne, ↓reduceIte]
      exact hconj x
  let Φ : H.ModPM →* Q ⋊[α] Multiplicative (ZMod 2) :=
    { toFun := fun p => ⟨φ p.left, p.right⟩
      map_one' := by
        ext
        · exact map_one φ
        · rfl
      map_mul' := fun a b => by
        ext
        · simp only [SemidirectProduct.mul_left, map_mul, hα_compat]
        · rfl }
  refine ⟨Q, instG, instF, instS, τ, α, Φ, hB, hnab, hτ2, hτout, ?_, ?_⟩
  · intro ⟨q, s⟩
    obtain ⟨x, rfl⟩ := hsurj q
    exact ⟨⟨x, s⟩, rfl⟩
  · rcases htw_ne with ⟨t, ht, hne⟩
    refine ⟨t, ht, ?_⟩
    intro h0
    exact hne (congrArg SemidirectProduct.left h0)

/-- **Theorem 6.1** (Twist-nontrivial simple quotients of Lie type for all `g ≥ 2`). -/
theorem proof_thm_6_1_tqft_master (T : HandlebodyTower) (hTQFT : TQFTGeneralInput T) :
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
  refine ⟨verlinde_non_self_dual, proof_thm_6_2_tqft_g2.2, ?_⟩
  intro g hg B
  obtain ⟨Q, instG, instF, instS, φ, _, hB, hnab, hsurj, htw_ne, htw_surj, _, _, _⟩ :=
    hTQFT.inf_quotients g hg B
  exact ⟨Q, instG, instF, instS, φ, hB, hnab, hsurj, htw_ne, htw_surj⟩

/-- **Theorem 1.5** (Infinitely many twist-nontrivial simple quotients, `g ≥ 2`). -/
theorem proof_thm_1_5_tqft (T : HandlebodyTower) (hTQFT : TQFTGeneralInput T) :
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
  refine ⟨verlinde_non_self_dual, proof_thm_6_2_tqft_g2.1, ?_, ?_⟩
  · intro p hp hp40
    obtain ⟨ψ, τ, _, hsurj, hne, hτ2, hτout, _, _⟩ := proof_prop_6_3_g2 p hp hp40
    exact ⟨ψ, τ, hsurj, hne, hτ2, hτout⟩
  · exact (proof_thm_6_1_tqft_master T hTQFT).2.2

end Handlebody081.TQFT

end
