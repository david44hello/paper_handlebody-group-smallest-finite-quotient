/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Tactic.LinearCombination

/-!
# Unconditional `p`-Rank Bounds for `PSL_3(𝔽_p)`, `PSU_3(𝔽_p)` (`p` odd), and `A_n`

Proves the three standalone, unconditional `p`-rank theorems of Theorem 1.6(3a) and
Palomar Flagship 4 (`RegistryChallenge.thm_1_6_prank_and_lantern_obstructions`):
1. `prank_alternating_le_half`: `m(A_n) ≤ ⌊n / 2⌋`;
2. `prank_psl3_le_two`: `m(PSL_3(𝔽_p)) ≤ 2`;
3. `prank_psu3_le_two`: `m(PSU_3(𝔽_p)) ≤ 2` (`p` odd, `|K| = p²`).
-/

@[expose] public section

namespace Handlebody081.Algebra

open Handlebody081

/-! ## Section 1: Elementary Abelian `p`-Group Helper & `m(A_n) ≤ ⌊n / 2⌋` -/

section AlternatingPRank

private def permCongrMul {α β : Type} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' f g := by ext x; simp [Equiv.permCongr_apply]

/-- Every elementary abelian `r`-subgroup (`r` prime) of a finite group has order a power of `r`. -/
lemma isElemAbelian_card_eq_prime_pow {G : Type*} [Group G] [Fintype G]
    {r : ℕ} (hr : Nat.Prime r) {E : Subgroup G} (hE : IsElemAbelian r E) :
    ∃ k : ℕ, Nat.card E = r ^ k := by
  have : Fact r.Prime := ⟨hr⟩
  exact IsPGroup.iff_card.mp (fun x => ⟨1, by
    rw [pow_one]
    exact Subtype.ext (by have := hE.2 x.1 x.2; simpa using this)⟩)

private lemma two_mul_le_pow {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    2 * k ≤ r ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simpa using hr
  | succ m hm ih =>
    have h1 : 2 ≤ r ^ m := le_trans hr (le_trans (by simp) (Nat.pow_le_pow_right (by omega) hm))
    rw [pow_succ]
    nlinarith

/-- Strong bound `Nat.card E ≤ r ^ (n / 2)` for every elementary abelian `r`-subgroup of `S_n`. -/
lemma prank_perm_le_half (n r : ℕ) (hr : Nat.Prime r)
    (E : Subgroup (Equiv.Perm (Fin n))) (hE : IsElemAbelian r E) :
    Nat.card E ≤ r ^ (n / 2) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hbot : E = ⊥
    · rw [hbot, Nat.card_unique]
      exact one_le_pow₀ hr.one_le
    · -- Pick `g ∈ E` with `g ≠ 1` and `a : Fin n` moved by `g`.
      have hex_g : ∃ g ∈ E, g ≠ 1 := by
        by_contra hall; push Not at hall
        exact hbot (eq_bot_iff.mpr (fun x hx => Subgroup.mem_bot.mpr (hall x hx)))
      obtain ⟨g, hgE, hg1⟩ := hex_g
      have hex_a : ∃ a : Fin n, g a ≠ a := by
        by_contra hall; push Not at hall
        exact hg1 (Equiv.ext hall)
      obtain ⟨a, ha⟩ := hex_a
      -- Orbit `O` of `a` under `E` and point stabilizer `Stab ≤ E`.
      let O : Finset (Fin n) := Finset.univ.filter (fun b => ∃ h : E, h.1 a = b)
      let Stab : Subgroup E :=
        { carrier := { h : E | h.1 a = a }
          one_mem' := rfl
          mul_mem' := fun {u v} hu hv => by change u.1 (v.1 a) = a; rw [hv, hu]
          inv_mem' := fun {u} hu => by
            change u.1⁻¹ a = a
            exact u.1.injective ((u.1.apply_symm_apply a).trans hu.symm) }
      -- Bijection `E ⧸ Stab ≃ O` via `h · Stab ↦ h a`.
      have hcard_quot : Nat.card (E ⧸ Stab) = O.card := by
        have hquot_wd : ∀ h₁ h₂ : E, h₁⁻¹ * h₂ ∈ Stab → h₁.1 a = h₂.1 a := by
          intro h₁ h₂ hmem
          change (h₁⁻¹ * h₂).1 a = a at hmem
          have : h₁.1 ((h₁⁻¹ * h₂).1 a) = h₁.1 a := congrArg h₁.1 hmem
          rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel_left] at this
          exact this.symm
        let f : E ⧸ Stab → { b : Fin n // b ∈ O } :=
          Quotient.lift (fun h : E => ⟨h.1 a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h, rfl⟩⟩⟩)
            (fun h₁ h₂ hrel => Subtype.ext (by
              have : h₁⁻¹ * h₂ ∈ Stab := QuotientGroup.leftRel_apply.mp hrel
              exact hquot_wd h₁ h₂ this))
        have hbij : Function.Bijective f := by
          refine ⟨?_, ?_⟩
          · intro q₁ q₂ hq
            obtain ⟨h₁, rfl⟩ := Quotient.exists_rep q₁
            obtain ⟨h₂, rfl⟩ := Quotient.exists_rep q₂
            apply Quotient.sound
            change QuotientGroup.leftRel Stab h₁ h₂
            rw [QuotientGroup.leftRel_apply]
            change (h₁⁻¹ * h₂).1 a = a
            have h12 : h₁.1 a = h₂.1 a := congrArg Subtype.val hq
            have : (h₁⁻¹ * h₂).1 a = h₁.1⁻¹ (h₂.1 a) := rfl
            rw [this, ← h12]
            exact h₁.1.symm_apply_apply a
          · rintro ⟨b, hb⟩
            obtain ⟨h, rfl⟩ := (Finset.mem_filter.mp hb).2
            exact ⟨Quotient.mk _ h, rfl⟩
        rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_coe]
      -- `2 ≤ O.card` (contains both `a` and `g a`).
      have hO_ge2 : 2 ≤ O.card := by
        have ha_mem : a ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, rfl⟩⟩
        have hga_mem : g a ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨g, hgE⟩, rfl⟩⟩
        have hsub : ({a, g a} : Finset (Fin n)) ⊆ O := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc 2 = ({a, g a} : Finset (Fin n)).card := (Finset.card_pair ha.symm).symm
          _ ≤ O.card := Finset.card_le_card hsub
      -- `O.card = r ^ k` for some `k ≥ 1`.
      obtain ⟨m, hm⟩ := isElemAbelian_card_eq_prime_pow hr hE
      have hlag : Nat.card E = O.card * Nat.card Stab := by
        rw [← hcard_quot, Subgroup.card_eq_card_quotient_mul_card_subgroup Stab]
      have hO_dvd : O.card ∣ r ^ m := ⟨Nat.card Stab, by rw [← hm, hlag]⟩
      obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hr).mp hO_dvd
      have hk1 : 1 ≤ k := by
        by_contra hk0; push Not at hk0
        have hk' : k = 0 := by omega
        rw [hk', pow_zero] at hk_eq; omega
      have hO_le_n : O.card ≤ n := by simpa using Finset.card_le_univ O
      -- Every `h ∈ Stab` fixes every element of `O` (because `E` is abelian)!
      have hStab_fix_O : ∀ (h : Stab) (b : Fin n), b ∈ O → h.1.1 b = b := by
        intro h b hb
        obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hb).2
        have hcomm : h.1.1 * u.1 = u.1 * h.1.1 := hE.1 h.1.1 h.1.2 u.1 u.2
        have h1 := congrArg (fun p : Equiv.Perm (Fin n) => p a) hcomm
        simp only [Equiv.Perm.mul_apply] at h1
        rw [h1, h.2]
      -- Embed `Stab` into `Equiv.Perm (Fin (n - O.card))` via the complement `Oᶜ`!
      let Comp := { b : Fin n // b ∉ O }
      have hcard_Comp : Fintype.card Comp = n - O.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      let eC : Comp ≃ Fin (n - O.card) := Fintype.equivFinOfCardEq hcard_Comp
      let resC : Stab →* Equiv.Perm Comp :=
        { toFun := fun h =>
            { toFun := fun b => ⟨h.1.1 b.1, fun hmem => by
                have hfix := hStab_fix_O h⁻¹ (h.1.1 b.1) hmem
                have hinv : (h⁻¹ : Stab).1.1 (h.1.1 b.1) = b.1 := h.1.1.symm_apply_apply b.1
                rw [hinv] at hfix; exact b.2 (hfix ▸ hmem)⟩
              invFun := fun b => ⟨(h⁻¹ : Stab).1.1 b.1, fun hmem => by
                have hfix := hStab_fix_O h ((h⁻¹ : Stab).1.1 b.1) hmem
                have hinv : h.1.1 ((h⁻¹ : Stab).1.1 b.1) = b.1 := h.1.1.apply_symm_apply b.1
                rw [hinv] at hfix; exact b.2 (hfix ▸ hmem)⟩
              left_inv := fun b => Subtype.ext (h.1.1.symm_apply_apply b.1)
              right_inv := fun b => Subtype.ext (h.1.1.apply_symm_apply b.1) }
          map_one' := by ext b; rfl
          map_mul' := fun u v => by ext b; rfl }
      have hresC_inj : Function.Injective resC := by
        intro u v huv
        apply Subtype.ext; apply Subtype.ext; refine Equiv.Perm.ext fun b => ?_
        by_cases hb : b ∈ O
        · rw [hStab_fix_O u b hb, hStab_fix_O v b hb]
        · exact congrArg (fun p : Equiv.Perm Comp => (p ⟨b, hb⟩).1) huv
      let emb : Stab →* Equiv.Perm (Fin (n - O.card)) :=
        (permCongrMul eC).toMonoidHom.comp resC
      have hemb_inj : Function.Injective emb :=
        (permCongrMul eC).injective.comp hresC_inj
      have hemb_ea : IsElemAbelian r emb.range := by
        constructor
        · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
          rw [← map_mul, ← map_mul]; congr 1
          exact Subtype.ext (Subtype.ext (hE.1 u.1.1 u.1.2 v.1.1 v.1.2))
        · rintro _ ⟨u, rfl⟩
          rw [← map_pow]
          have hu : u ^ r = 1 := Subtype.ext (Subtype.ext (by
            have := hE.2 u.1.1 u.1.2; simpa using this))
          rw [hu, map_one]
      have hIH := ih (n - O.card) (by omega) emb.range hemb_ea
      have hcard_Stab : Nat.card Stab = Nat.card emb.range :=
        Nat.card_congr (Equiv.ofBijective emb.rangeRestrict
          ⟨fun u v h => hemb_inj (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩)
      rw [hlag, hk_eq, hcard_Stab]
      have h2k : 2 * k ≤ r ^ k := two_mul_le_pow hr.two_le hk1
      calc r ^ k * Nat.card emb.range
          ≤ r ^ k * r ^ ((n - O.card) / 2) := Nat.mul_le_mul_left _ hIH
        _ = r ^ (k + (n - r ^ k) / 2) := by rw [← pow_add, hk_eq]
        _ ≤ r ^ (n / 2) := Nat.pow_le_pow_right hr.pos (by omega)

/-- **Unconditional `m(A_n) ≤ ⌊n / 2⌋`** (Theorem 1.6(3a) & Palomar Flagship 4). -/
theorem prank_alternating_le_half (n r : ℕ) (hr : Nat.Prime r)
    (E : Subgroup (alternatingGroup (Fin n))) (hE : IsElemAbelian r E) :
    Nat.card E ≤ r ^ (n / 2) := by
  let E' : Subgroup (Equiv.Perm (Fin n)) := E.map (alternatingGroup (Fin n)).subtype
  have hE' : IsElemAbelian r E' := by
    constructor
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact congrArg Subtype.val (hE.1 u hu v hv)
    · rintro _ ⟨u, hu, rfl⟩
      have := congrArg Subtype.val (hE.2 u hu)
      simpa using this
  have hcard : Nat.card E = Nat.card E' :=
    Nat.card_congr (Subgroup.equivMapOfInjective E _ Subtype.val_injective).toEquiv
  rw [hcard]
  exact prank_perm_le_half n r hr E' hE'

end AlternatingPRank

/-! ## Section 2: `SL_3` Center, Simultaneous Diagonalization, and Coprime `p`-Rank `m_r(PSL_3(K)) ≤ 2` -/

section PSL3Coprime

/-- The center of `SL_3(K)` over a field `K` consists precisely of scalar matrices `c • I` with `c³ = 1`. -/
lemma mem_center_sl3_iff {K : Type*} [Field K] (A : Matrix.SpecialLinearGroup (Fin 3) K) :
    A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) K) ↔
      ∃ c : K, c ^ 3 = 1 ∧ A.1 = Matrix.scalar (Fin 3) c := by
  constructor
  · intro hA
    rw [Subgroup.mem_center_iff] at hA
    have hoff : ∀ i j : Fin 3, i ≠ j → A.1 i j = 0 := by
      intro i j hij
      let E : Matrix.SpecialLinearGroup (Fin 3) K :=
        ⟨Matrix.transvection j i 1, Matrix.det_transvection_of_ne j i hij.symm 1⟩
      have hEA : E.1 * A.1 = A.1 * E.1 := congrArg Subtype.val (hA E)
      have hii := congrFun (congrFun hEA i) i
      have hL : (Matrix.transvection j i (1 : K) * A.1) i i = A.1 i i := by
        simp [Matrix.transvection, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.single, hij.symm]
      have hR : (A.1 * Matrix.transvection j i (1 : K)) i i = A.1 i i + A.1 i j := by
        rw [Matrix.mul_transvection_apply_same]; ring
      change (Matrix.transvection j i (1 : K) * A.1) i i = (A.1 * Matrix.transvection j i (1 : K)) i i at hii
      rw [hL, hR] at hii
      linear_combination -hii
    have hdiag : ∀ i j : Fin 3, i ≠ j → A.1 i i = A.1 j j := by
      intro i j hij
      let E : Matrix.SpecialLinearGroup (Fin 3) K :=
        ⟨Matrix.transvection i j 1, Matrix.det_transvection_of_ne i j hij 1⟩
      have hEA : E.1 * A.1 = A.1 * E.1 := congrArg Subtype.val (hA E)
      have hij' := congrFun (congrFun hEA i) j
      rw [Matrix.transvection_mul_apply_same, Matrix.mul_transvection_apply_same] at hij'
      linear_combination -hij'
    have h01 := (hdiag 0 1 (by decide)).symm
    have h02 := (hdiag 0 2 (by decide)).symm
    have hsc : A.1 = Matrix.scalar (Fin 3) (A.1 0 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.scalar_apply, hoff, h01, h02]
    have hdet : A.1.det = 1 := A.2
    rw [hsc, Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_three] at hdet
    exact ⟨A.1 0 0, by linear_combination hdet, hsc⟩
  · rintro ⟨c, -, hsc⟩
    rw [Subgroup.mem_center_iff]
    intro B; apply Subtype.ext
    change B.1 * A.1 = A.1 * B.1
    rw [hsc, Matrix.scalar_commute c (fun r' => mul_comm c r') B.1]

/-- Number of elements of a field satisfying `x ^ n = 1` (`n ≥ 1`) is at most `n`. -/
private lemma card_finset_pow_eq_one_le {L : Type*} [Field L] [DecidableEq L]
    (S : Finset L) {n : ℕ} (hn : 0 < n) (hS : ∀ x ∈ S, x ^ n = 1) :
    S.card ≤ n := by
  have hsub : S.val ⊆ Polynomial.nthRoots n (1 : L) := by
    intro x hx
    exact (Polynomial.mem_nthRoots hn).mpr (hS x hx)
  calc S.card = Multiset.card S.val := rfl
    _ ≤ Multiset.card (Polynomial.nthRoots n (1 : L)) :=
        Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)
    _ ≤ n := Polynomial.card_nthRoots n (1 : L)

/-- Over an algebraically closed field `L`, any linear operator `f : W →ₗ[L] W` on a
finite-dimensional space satisfying `f ^ N = 1` with `(N : L) ≠ 0` is diagonalizable
(`⨆ μ, ker(f - μ • 1) = ⊤`). -/
private lemma iSup_eigenspace_eq_top_of_pow_eq_one {L W : Type*} [Field L] [IsAlgClosed L]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W]
    (f : Module.End L W) (N : ℕ) (hN : (N : L) ≠ 0) (hfN : f ^ N = 1) :
    (⨆ μ : L, LinearMap.ker (f - μ • LinearMap.id)) = ⊤ := by
  set U : Submodule L W := ⨆ μ : L, LinearMap.ker (f - μ • LinearMap.id)
  have hU_inv : ∀ w ∈ U, f w ∈ U := by
    intro w hw
    induction hw using Submodule.iSup_induction' with
    | mem μ v hv =>
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hv
      rw [hv]
      exact Submodule.smul_mem U μ (le_iSup (fun m => LinearMap.ker (f - m • LinearMap.id)) μ
        (by rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hv, sub_self]))
    | zero => rw [map_zero]; exact U.zero_mem
    | add x y _ _ ihx ihy => rw [map_add]; exact U.add_mem ihx ihy
  by_contra hne_top
  have hNontriv : Nontrivial (W ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hne_top
  let fbar : Module.End L (W ⧸ U) :=
    Submodule.mapQ U U f (fun w hw => hU_inv w hw)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fbar
  obtain ⟨q, hq_ev⟩ := hμ.exists_hasEigenvector
  have hq_ne0 : q ≠ 0 := hq_ev.2
  have hq_eq : fbar q = μ • q := hq_ev.apply_eq_smul
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective U q
  have hw_notU : w ∉ U := fun h => hq_ne0 ((Submodule.Quotient.mk_eq_zero U).mpr h)
  have hfw : f w - μ • w ∈ U := by
    have hq' : Submodule.Quotient.mk (p := U) (f w - μ • w) = 0 := by
      have hsub : fbar (Submodule.Quotient.mk w) - μ • Submodule.Quotient.mk w = 0 := sub_eq_zero.mpr hq_eq
      simpa [fbar, Submodule.mapQ_apply] using hsub
    exact (Submodule.Quotient.mk_eq_zero U).mp hq'
  -- Induction: `(f ^ j) w - μ ^ j • w ∈ U` for all `j`.
  have hf_pow_mod : ∀ j : ℕ, (f ^ j) w - μ ^ j • w ∈ U := by
    intro j
    induction j with
    | zero => simp [U.zero_mem]
    | succ k ih =>
      have h1 : f ((f ^ k) w - μ ^ k • w) ∈ U := hU_inv _ ih
      have h2 : μ ^ k • (f w - μ • w) ∈ U := U.smul_mem _ hfw
      have hsum : (f ^ (k + 1)) w - μ ^ (k + 1) • w =
          f ((f ^ k) w - μ ^ k • w) + μ ^ k • (f w - μ • w) := by
        rw [pow_succ', Module.End.mul_apply, map_sub, map_smul, smul_sub, smul_smul, pow_succ]
        abel
      rw [hsum]; exact U.add_mem h1 h2
  -- Deduce `μ ^ N = 1` (hence `μ ≠ 0`).
  have hμN : μ ^ N = 1 := by
    have hN_mem := hf_pow_mod N
    rw [hfN, Module.End.one_apply] at hN_mem
    have hsc : (1 - μ ^ N) • w ∈ U := by rwa [sub_smul, one_smul]
    by_contra hne
    have hne0 : (1 : L) - μ ^ N ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact hw_notU (by
      have := U.smul_mem (1 - μ ^ N)⁻¹ hsc
      rwa [inv_smul_smul₀ hne0] at this)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    have : N = 0 := by omega
    rw [this, Nat.cast_zero] at hN; exact hN rfl
  have hμ_ne0 : μ ≠ 0 := by
    intro h0; rw [h0, zero_pow hN_pos.ne'] at hμN; exact zero_ne_one hμN
  -- Define `v := ∑ j ∈ Finset.range N, μ ^ (N - 1 - j) • (f ^ j) w`.
  let v : W := ∑ j ∈ Finset.range N, μ ^ (N - 1 - j) • (f ^ j) w
  -- Telescoping: `(f - μ • 1) v = (f ^ N) w - μ ^ N • w = 0`, so `v ∈ ker(f - μ • 1) ≤ U`!
  have hv_in_U : v ∈ U := by
    apply le_iSup (fun m => LinearMap.ker (f - m • LinearMap.id)) μ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hfv : f v = ∑ j ∈ Finset.range N, μ ^ (N - 1 - j) • (f ^ (j + 1)) w := by
      simp only [v, map_sum, map_smul, pow_succ', Module.End.mul_apply]
    have hμv : μ • v = ∑ j ∈ Finset.range N, μ ^ (N - j) • (f ^ j) w := by
      simp only [v, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      rw [← pow_succ', show N - 1 - j + 1 = N - j by omega]
    rw [hfv, hμv]
    -- Re-index `fv` by `j' = j + 1`!
    have htel : ∑ j ∈ Finset.range N, μ ^ (N - 1 - j) • (f ^ (j + 1)) w -
        ∑ j ∈ Finset.range N, μ ^ (N - j) • (f ^ j) w = (f ^ N) w - μ ^ N • w := by
      -- Prove for any `k ≤ N` by induction on `k`!
      have hgen : ∀ k : ℕ, k ≤ N →
          ∑ j ∈ Finset.range k, μ ^ (N - 1 - j) • (f ^ (j + 1)) w -
          ∑ j ∈ Finset.range k, μ ^ (N - j) • (f ^ j) w =
          μ ^ (N - k) • (f ^ k) w - μ ^ N • w := by
        intro k hk
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have ihm := ih (by omega)
          have heq_exp : N - 1 - m = N - (m + 1) := by omega
          rw [heq_exp]
          have hsub : (∑ j ∈ Finset.range m, μ ^ (N - 1 - j) • (f ^ (j + 1)) w +
              μ ^ (N - (m + 1)) • (f ^ (m + 1)) w) -
              (∑ j ∈ Finset.range m, μ ^ (N - j) • (f ^ j) w + μ ^ (N - m) • (f ^ m) w) =
              (∑ j ∈ Finset.range m, μ ^ (N - 1 - j) • (f ^ (j + 1)) w -
               ∑ j ∈ Finset.range m, μ ^ (N - j) • (f ^ j) w) +
              (μ ^ (N - (m + 1)) • (f ^ (m + 1)) w - μ ^ (N - m) • (f ^ m) w) := by abel
          rw [hsub, ihm]; abel
      simpa using hgen N (le_refl N)
    rw [htel, hfN, Module.End.one_apply, hμN, one_smul, sub_self]
  -- Modulo `U`: `v - ((N : L) * μ ^ (N - 1)) • w ∈ U`!
  have hdiff_U : v - ((N : L) * μ ^ (N - 1)) • w ∈ U := by
    have hrew : v - ((N : L) * μ ^ (N - 1)) • w =
        ∑ j ∈ Finset.range N, μ ^ (N - 1 - j) • ((f ^ j) w - μ ^ j • w) := by
      simp only [v, smul_sub, Finset.sum_sub_distrib, smul_smul]
      congr 1
      have hterm : ∀ j ∈ Finset.range N, μ ^ (N - 1 - j) * μ ^ j = μ ^ (N - 1) := by
        intro j hj; rw [Finset.mem_range] at hj
        rw [← pow_add]; congr 1; omega
      calc ((N : L) * μ ^ (N - 1)) • w
          = (∑ _j ∈ Finset.range N, μ ^ (N - 1)) • w := by simp
        _ = ∑ _j ∈ Finset.range N, μ ^ (N - 1) • w := Finset.sum_smul
        _ = ∑ j ∈ Finset.range N, (μ ^ (N - 1 - j) * μ ^ j) • w :=
            Finset.sum_congr rfl (fun j hj => by rw [hterm j hj])
    rw [hrew]
    exact U.sum_mem (fun j _ => U.smul_mem _ (hf_pow_mod j))
  have hsc_in_U : ((N : L) * μ ^ (N - 1)) • w ∈ U := by
    have := U.sub_mem hv_in_U hdiff_U
    simpa using this
  have hcoeff_ne0 : (N : L) * μ ^ (N - 1) ≠ 0 :=
    mul_ne_zero hN (pow_ne_zero _ hμ_ne0)
  exact hw_notU (by
    have := U.smul_mem ((N : L) * μ ^ (N - 1))⁻¹ hsc_in_U
    rwa [inv_smul_smul₀ hcoeff_ne0] at this)

/-- Simultaneous diagonalization over an algebraically closed field `L`: any commuting family `F`
of operators on a finite-dimensional `L`-space `W` with `f^N = 1` (`(N : L) ≠ 0`) admits a
spanning set (hence basis) of common eigenvectors, yielding an injective map `F →* (Fin d → Lˣ)`
up to scalars (in fact `F →* (ι → L)` where `|ι| = finrank W`). -/
private lemma exists_common_eigenbasis {L W : Type*} [Field L] [IsAlgClosed L]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W]
    {G : Type*} [Group G] (ρ : G →* Module.End L W)
    (hcomm : ∀ a b : G, ρ a * ρ b = ρ b * ρ a)
    (N : ℕ) (hN : (N : L) ≠ 0) (hpow : ∀ g : G, (ρ g) ^ N = 1) :
    ∃ (b : Module.Basis (Fin (Module.finrank L W)) L W) (χ : Fin (Module.finrank L W) → G →* Lˣ),
      ∀ (i : Fin (Module.finrank L W)) (g : G), ρ g (b i) = (χ i g : L) • b i := by
  classical
  -- Prove by strong induction on `d = Module.finrank L W` for arbitrary subspaces `U ≤ W`!
  have hgen : ∀ (d : ℕ) (U : Submodule L W), Module.finrank L U = d →
      (∀ g : G, ∀ u ∈ U, ρ g u ∈ U) →
      ∃ (b : Module.Basis (Fin d) L U) (χ : Fin d → G →* Lˣ),
        ∀ (i : Fin d) (g : G), (ρ g (b i).1 : W) = (χ i g : L) • (b i).1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro U hd hU_inv
      -- Check if every `ρ g` acts as a scalar on `U`.
      by_cases hscalar : ∀ g : G, ∃ c : L, ∀ u ∈ U, ρ g u = c • u
      · -- Every `ρ g` is scalar on `U`, so ANY basis of `U` works!
        let b : Module.Basis (Fin d) L U := (Module.finBasis L U).reindex (finCongr hd)
        have hval_ne : ∀ (i : Fin d), (b i).1 ≠ 0 := fun i h0 =>
          b.ne_zero i (Subtype.ext h0)
        -- For `d = 0`, `Fin 0` is empty!
        by_cases hd0 : d = 0
        · subst hd0
          exact ⟨b, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
          let i0 : Fin d := ⟨0, hd_pos⟩
          have hsc_uniq : ∀ (g : G) (c₁ c₂ : L),
              (∀ u ∈ U, ρ g u = c₁ • u) → (∀ u ∈ U, ρ g u = c₂ • u) → c₁ = c₂ := by
            intro g c₁ c₂ h1 h2
            have heq : c₁ • (b i0).1 = c₂ • (b i0).1 := (h1 _ (b i0).2).symm.trans (h2 _ (b i0).2)
            exact smul_left_injective L (hval_ne i0) heq
          let cfun : G → L := fun g => Classical.choose (hscalar g)
          have hcfun : ∀ g, ∀ u ∈ U, ρ g u = cfun g • u := fun g => Classical.choose_spec (hscalar g)
          have hc_one : cfun 1 = 1 :=
            hsc_uniq 1 (cfun 1) 1 (hcfun 1) (fun u _ => by simp)
          have hc_mul : ∀ a b' : G, cfun (a * b') = cfun a * cfun b' := by
            intro a b'
            refine hsc_uniq (a * b') _ _ (hcfun (a * b')) (fun u hu => ?_)
            rw [map_mul, Module.End.mul_apply, hcfun b' u hu, map_smul, hcfun a u hu, smul_smul, mul_comm]
          have hc_ne0 : ∀ g : G, cfun g ≠ 0 := by
            intro g h0
            have h1 : cfun (g * g⁻¹) = 0 := by rw [hc_mul, h0, zero_mul]
            rw [mul_inv_cancel, hc_one] at h1
            exact one_ne_zero h1
          let χ0 : G →* Lˣ :=
            { toFun := fun g => Units.mk0 (cfun g) (hc_ne0 g)
              map_one' := Units.ext hc_one
              map_mul' := fun a b' => Units.ext (hc_mul a b') }
          exact ⟨b, fun _ => χ0, fun i g => hcfun g (b i).1 (b i).2⟩
      · -- Some `ρ g₀` is NOT scalar on `U`!
        push Not at hscalar
        obtain ⟨g₀, hg₀⟩ := hscalar
        let f₀ : Module.End L U :=
          { toFun := fun u => ⟨ρ g₀ u.1, hU_inv g₀ u.1 u.2⟩
            map_add' := fun u v => Subtype.ext (map_add (ρ g₀) u.1 v.1)
            map_smul' := fun c u => Subtype.ext (map_smul (ρ g₀) c u.1) }
        have hf₀N : f₀ ^ N = 1 := by
          ext u
          have hpow_u : ∀ k : ℕ, ((f₀ ^ k) u).1 = ((ρ g₀) ^ k) u.1 := by
            intro k; induction k with
            | zero => rfl
            | succ m ihm =>
              rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
              exact congrArg (ρ g₀) ihm
          change ((f₀ ^ N) u).1 = u.1
          rw [hpow_u N, hpow g₀]; rfl
        have hiSup := iSup_eigenspace_eq_top_of_pow_eq_one f₀ N hN hf₀N
        -- Pick an eigenvalue `μ` with `0 < finrank (ker (f₀ - μ • 1))`!
        have hex_μ : ∃ μ : L, LinearMap.ker (f₀ - μ • LinearMap.id) ≠ ⊥ := by
          by_contra hall; push Not at hall
          have hbot : (⨆ μ : L, LinearMap.ker (f₀ - μ • LinearMap.id)) = ⊥ := by
            simp [hall]
          rw [hbot] at hiSup
          -- `⊥ = ⊤` on `U` implies `U = ⊥`, so `ρ g₀` IS scalar (with `c = 0`)!
          obtain ⟨u, hu, hne⟩ := hg₀ 0
          apply hne
          have hu0 : (⟨u, hu⟩ : U) = 0 := by
            have : (⟨u, hu⟩ : U) ∈ (⊥ : Submodule L U) := hiSup ▸ Submodule.mem_top
            exact (Submodule.mem_bot L).mp this
          have hu0' : u = 0 := congrArg Subtype.val hu0
          rw [hu0', map_zero, smul_zero]
        obtain ⟨μ, hμ_ne⟩ := hex_μ
        set E1 : Submodule L U := LinearMap.ker (f₀ - μ • LinearMap.id)
        set E2 : Submodule L U := ⨆ (ν : L) (_ : ν ≠ μ), LinearMap.ker (f₀ - ν • LinearMap.id)
        -- `E1` and `E2` are disjoint and span `U`, both `G`-invariant, with strictly smaller dimensions!
        have hE1_ne_top : E1 ≠ ⊤ := by
          intro htop
          obtain ⟨u, hu, hne⟩ := hg₀ μ
          apply hne
          have hker : (⟨u, hu⟩ : U) ∈ E1 := htop ▸ Submodule.mem_top
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero] at hker
          exact congrArg Subtype.val hker
        have hsup : E1 ⊔ E2 = ⊤ := by
          rw [eq_top_iff, ← hiSup]
          refine iSup_le (fun ν => ?_)
          by_cases hν : ν = μ
          · subst hν; exact le_sup_left
          · exact le_trans (le_iSup₂ (f := fun ν (_ : ν ≠ μ) => LinearMap.ker (f₀ - ν • LinearMap.id)) ν hν) le_sup_right
        have hinf : E1 ⊓ E2 = ⊥ := by
          -- Use a `List L` product of operators `(f₀ - ν • 1)` via `List.foldr`!
          let prodOp (S : List L) : Module.End L U :=
            S.foldr (fun a T => (f₀ - a • LinearMap.id) * T) 1
          have hcomm_op : ∀ a b : L, (f₀ - a • LinearMap.id) * (f₀ - b • LinearMap.id) =
              (f₀ - b • LinearMap.id) * (f₀ - a • LinearMap.id) := by
            intro a b; ext z; simp [Module.End.mul_apply, smul_sub, smul_smul, mul_comm]; abel
          have hprod_append : ∀ A B : List L, prodOp (A ++ B) = prodOp A * prodOp B := by
            intro A B; induction A with
            | nil => simp [prodOp]
            | cons a t iht =>
              simp only [prodOp, List.cons_append, List.foldr_cons] at iht ⊢
              rw [iht, mul_assoc]
          have hprod_comm1 : ∀ (a : L) (B : List L),
              (f₀ - a • LinearMap.id) * prodOp B = prodOp B * (f₀ - a • LinearMap.id) := by
            intro a B; induction B with
            | nil => simp [prodOp]
            | cons b t iht =>
              simp only [prodOp, List.foldr_cons] at iht ⊢
              rw [← mul_assoc, hcomm_op a b, mul_assoc, iht, ← mul_assoc]
          have hprod_comm : ∀ A B : List L, prodOp A * prodOp B = prodOp B * prodOp A := by
            intro A B; induction A with
            | nil => simp [prodOp]
            | cons a t iht =>
              simp only [prodOp, List.foldr_cons] at iht ⊢
              rw [mul_assoc, iht, ← mul_assoc, hprod_comm1 a B, mul_assoc]
          rw [eq_bot_iff]
          intro v ⟨hv1, hv2⟩
          rw [Submodule.mem_bot]
          have hfv : f₀ v = μ • v := by
            change v ∈ LinearMap.ker (f₀ - μ • LinearMap.id) at hv1
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              sub_eq_zero] at hv1
            exact hv1
          have hkill : ∀ w ∈ E2, ∃ (S : List L), (∀ ν ∈ S, ν ≠ μ) ∧ prodOp S w = 0 := by
            intro w hw
            have hE2_eq : E2 = ⨆ (p : { ν : L // ν ≠ μ }), LinearMap.ker (f₀ - p.1 • LinearMap.id) := by
              simp [E2, iSup_subtype]
            rw [hE2_eq] at hw
            induction hw using Submodule.iSup_induction' with
            | mem p u hu =>
              refine ⟨[p.1], fun ν hν => (List.mem_singleton.mp hν).symm ▸ p.2, ?_⟩
              simp [prodOp, LinearMap.mem_ker.mp hu]
            | zero => exact ⟨[], by simp, by simp [prodOp]⟩
            | add x y _ _ ihx ihy =>
              obtain ⟨Sx, hSx, hx0⟩ := ihx
              obtain ⟨Sy, hSy, hy0⟩ := ihy
              refine ⟨Sx ++ Sy, fun ν hν => by
                rcases List.mem_append.mp hν with h | h; exact hSx ν h; exact hSy ν h, ?_⟩
              rw [hprod_append, map_add, Module.End.mul_apply, Module.End.mul_apply, hy0, map_zero,
                add_zero, ← Module.End.mul_apply, hprod_comm Sx Sy, Module.End.mul_apply, hx0, map_zero]
          obtain ⟨S, hS_ne, hS_kill⟩ := hkill v hv2
          have heval : ∀ (T : List L), prodOp T v = (T.map (fun ν => μ - ν)).prod • v := by
            intro T; induction T with
            | nil => simp [prodOp]
            | cons a t iht =>
              simp only [prodOp, List.foldr_cons] at iht ⊢
              rw [Module.End.mul_apply, iht, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
                LinearMap.id_apply, hfv, ← sub_smul, smul_smul, mul_comm, List.map_cons, List.prod_cons]
          rw [heval S] at hS_kill
          have hprod_ne0 : (S.map (fun ν => μ - ν)).prod ≠ 0 := by
            refine List.prod_ne_zero ?_
            intro hmem
            rcases List.mem_map.mp hmem with ⟨ν, hν, h0⟩
            exact (hS_ne ν hν).symm (sub_eq_zero.mp h0)
          exact (smul_eq_zero.mp hS_kill).resolve_left hprod_ne0
        -- Map `E1, E2` into submodules `U1, U2 ≤ W`!
        let U1 : Submodule L W := E1.map U.subtype
        let U2 : Submodule L W := E2.map U.subtype
        have hU1_inv : ∀ g : G, ∀ u ∈ U1, ρ g u ∈ U1 := by
          rintro g _ ⟨x, hx, rfl⟩
          refine ⟨⟨ρ g x.1, hU_inv g x.1 x.2⟩, ?_, rfl⟩
          change x ∈ LinearMap.ker (f₀ - μ • LinearMap.id) at hx
          change (⟨ρ g x.1, hU_inv g x.1 x.2⟩ : U) ∈ LinearMap.ker (f₀ - μ • LinearMap.id)
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
          apply Subtype.ext
          have hcomm_g : ρ g₀ (ρ g x.1) = ρ g (ρ g₀ x.1) := by
            simpa [Module.End.mul_apply] using congrArg (fun f : Module.End L W => f x.1) (hcomm g₀ g)
          change ρ g₀ (ρ g x.1) = μ • ρ g x.1
          rw [hcomm_g, show ρ g₀ x.1 = μ • x.1 from congrArg Subtype.val hx, map_smul]
        have hU2_inv : ∀ g : G, ∀ u ∈ U2, ρ g u ∈ U2 := by
          rintro g _ ⟨x, hx, rfl⟩
          refine ⟨⟨ρ g x.1, hU_inv g x.1 x.2⟩, ?_, rfl⟩
          have hE2_eq : E2 = ⨆ (p : { ν : L // ν ≠ μ }), LinearMap.ker (f₀ - p.1 • LinearMap.id) := by
            simp [E2, iSup_subtype]
          rw [hE2_eq] at hx ⊢
          let gU : Module.End L U :=
            { toFun := fun u => ⟨ρ g u.1, hU_inv g u.1 u.2⟩
              map_add' := fun a b => Subtype.ext (map_add (ρ g) a.1 b.1)
              map_smul' := fun c a => Subtype.ext (map_smul (ρ g) c a.1) }
          change gU x ∈ _
          induction hx using Submodule.iSup_induction' with
          | mem p v hv =>
            apply le_iSup (fun q : { ν : L // ν ≠ μ } => LinearMap.ker (f₀ - q.1 • LinearMap.id)) p
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
            apply Subtype.ext
            have hcomm_g : ρ g₀ (ρ g v.1) = ρ g (ρ g₀ v.1) := by
              simpa [Module.End.mul_apply] using congrArg (fun f : Module.End L W => f v.1) (hcomm g₀ g)
            change ρ g₀ (ρ g v.1) = p.1 • ρ g v.1
            rw [hcomm_g, show ρ g₀ v.1 = p.1 • v.1 from congrArg Subtype.val hv, map_smul]
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
        have hd1_pos : 0 < Module.finrank L U1 := by
          have heq1 : Module.finrank L U1 = Module.finrank L E1 :=
            (Submodule.equivMapOfInjective U.subtype Subtype.val_injective E1).finrank_eq.symm
          rw [heq1]
          obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ_ne
          exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v0, hv0_mem⟩, fun h => hv0_ne (congrArg Subtype.val h)⟩
        have hsum_d : Module.finrank L U1 + Module.finrank L U2 = d := by
          have h1 : Module.finrank L U1 = Module.finrank L E1 :=
            (Submodule.equivMapOfInjective U.subtype Subtype.val_injective E1).finrank_eq.symm
          have h2 : Module.finrank L U2 = Module.finrank L E2 :=
            (Submodule.equivMapOfInjective U.subtype Subtype.val_injective E2).finrank_eq.symm
          rw [h1, h2]
          have h := Submodule.finrank_sup_add_finrank_inf_eq E1 E2
          rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hd] at h
          exact h.symm
        have hd1_lt : Module.finrank L U1 < d := by
          have h1 : Module.finrank L U1 = Module.finrank L E1 :=
            (Submodule.equivMapOfInjective U.subtype Subtype.val_injective E1).finrank_eq.symm
          rw [h1, ← hd]
          exact Submodule.finrank_lt hE1_ne_top
        have hd2_lt : Module.finrank L U2 < d := by omega
        set d1 := Module.finrank L U1
        set d2 := Module.finrank L U2
        obtain ⟨b1, χ1, hb1⟩ := ih d1 hd1_lt U1 rfl hU1_inv
        obtain ⟨b2, χ2, hb2⟩ := ih d2 hd2_lt U2 rfl hU2_inv
        -- Combine bases `b1` of `U1` and `b2` of `U2` into a basis of `U`!
        let e1 : U1 ≃ₗ[L] E1 := (Submodule.equivMapOfInjective U.subtype Subtype.val_injective E1).symm
        let e2 : U2 ≃ₗ[L] E2 := (Submodule.equivMapOfInjective U.subtype Subtype.val_injective E2).symm
        let b1E : Module.Basis (Fin d1) L E1 := b1.map e1
        let b2E : Module.Basis (Fin d2) L E2 := b2.map e2
        have hisComp : IsCompl E1 E2 := isCompl_iff.mpr ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
        let eU : (E1 × E2) ≃ₗ[L] U := Submodule.prodEquivOfIsCompl E1 E2 hisComp
        let bProd : Module.Basis (Fin d1 ⊕ Fin d2) L U := (b1E.prod b2E).map eU
        let eFin : (Fin d1 ⊕ Fin d2) ≃ Fin d :=
          finSumFinEquiv.trans (finCongr hsum_d)
        let b : Module.Basis (Fin d) L U := bProd.reindex eFin
        let χ : Fin d → G →* Lˣ := fun i =>
          match eFin.symm i with
          | Sum.inl i1 => χ1 i1
          | Sum.inr i2 => χ2 i2
        refine ⟨b, χ, fun i g => ?_⟩
        simp only [b, χ, Module.Basis.reindex_apply]
        cases hs : eFin.symm i with
        | inl i1 =>
          have hval : (bProd (Sum.inl i1)).1 = (b1 i1).1 := by
            have he1 := congrArg Subtype.val
              ((Submodule.equivMapOfInjective U.subtype Subtype.val_injective E1).apply_symm_apply (b1 i1))
            have hbp : bProd (Sum.inl i1) = eU (e1 (b1 i1), 0) := by
              simp [bProd, b1E]
            have hfst : eU (e1 (b1 i1), 0) = (e1 (b1 i1)).1 := by
              change (E1.subtype.coprod E2.subtype) (e1 (b1 i1), 0) = (e1 (b1 i1)).1
              simp
            rw [hbp, hfst]; exact he1
          rw [hval]; exact hb1 i1 g
        | inr i2 =>
          have hval : (bProd (Sum.inr i2)).1 = (b2 i2).1 := by
            have he2 := congrArg Subtype.val
              ((Submodule.equivMapOfInjective U.subtype Subtype.val_injective E2).apply_symm_apply (b2 i2))
            have hbp : bProd (Sum.inr i2) = eU (0, e2 (b2 i2)) := by
              simp [bProd, b2E]
            have hsnd : eU (0, e2 (b2 i2)) = (e2 (b2 i2)).1 := by
              change (E1.subtype.coprod E2.subtype) (0, e2 (b2 i2)) = (e2 (b2 i2)).1
              simp
            rw [hbp, hsnd]; exact he2
          rw [hval]; exact hb2 i2 g
  obtain ⟨b, χ, hb⟩ := hgen (Module.finrank L W) ⊤ (finrank_top L W) (fun _ _ _ => Submodule.mem_top)
  let bW : Module.Basis (Fin (Module.finrank L W)) L W := b.map Submodule.topEquiv
  refine ⟨bW, χ, fun i g => ?_⟩
  simpa [bW] using hb i g

/-- **Coprime `p`-rank bound `m_r(PSL_3(K)) ≤ 2`** for ANY finite field `K` and ANY prime `r`
with `(r : K) ≠ 0` (covers BOTH `PSL_3(𝔽_p)` and `PSU_3(𝔽_p)` for `r ≠ p`!). -/
theorem prank_psl3_coprime_le_two {K : Type*} [Field K] [Fintype K]
    (r : ℕ) (hr : Nat.Prime r) (hrK : (r : K) ≠ 0)
    (E : Subgroup (PSL 3 K)) (hE : IsElemAbelian r E) :
    Nat.card E ≤ r ^ 2 := by
  classical
  set Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) K)
  set Etilde : Subgroup (Matrix.SpecialLinearGroup (Fin 3) K) := E.comap (toPSL 3 K)
  -- `Nat.card Z ≤ 3`
  have hZ_le3 : Nat.card Z ≤ 3 := by
    let fZ : Z → K := fun A => A.1.1 0 0
    have hfZ_inj : Function.Injective fZ := by
      intro A B hAB
      obtain ⟨cA, _, hcA⟩ := (mem_center_sl3_iff A.1).mp A.2
      obtain ⟨cB, _, hcB⟩ := (mem_center_sl3_iff B.1).mp B.2
      have hc_eq : cA = cB := by
        have h1 : A.1.1 0 0 = cA := by rw [hcA]; simp [Matrix.scalar_apply]
        have h2 : B.1.1 0 0 = cB := by rw [hcB]; simp [Matrix.scalar_apply]
        exact h1.symm.trans (hAB.trans h2)
      apply Subtype.ext; apply Subtype.ext
      rw [hcA, hcB, hc_eq]
    have hZ_pow3 : ∀ A : Z, (fZ A) ^ 3 = 1 := by
      intro A
      obtain ⟨cA, hc3, hcA⟩ := (mem_center_sl3_iff A.1).mp A.2
      have h1 : A.1.1 0 0 = cA := by rw [hcA]; simp [Matrix.scalar_apply]
      change A.1.1 0 0 ^ 3 = 1
      rwa [h1]
    have hcard_im : (Finset.univ.image fZ).card ≤ 3 :=
      card_finset_pow_eq_one_le (Finset.univ.image fZ) (by decide) (by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨A, _, rfl⟩; exact hZ_pow3 A)
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card Z = (Finset.univ.image fZ).card := (Finset.card_image_of_injective _ hfZ_inj).symm
      _ ≤ 3 := hcard_im
  -- `Z ≤ Etilde` and `Etilde ⧸ Z_E ≃* E`!
  have hZ_le_E : Z ≤ Etilde := fun A hA => by
    change (QuotientGroup.mk A : PSL 3 K) ∈ E
    rw [(QuotientGroup.eq_one_iff A).mpr hA]; exact E.one_mem
  let toE : Etilde →* E :=
    { toFun := fun A => ⟨toPSL 3 K A.1, A.2⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun _ _ => by apply Subtype.ext; simp }
  have htoE_surj : Function.Surjective toE := by
    rintro ⟨q, hq⟩
    obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective Z q
    exact ⟨⟨A, hq⟩, rfl⟩
  have htoE_ker : ∀ A : Etilde, A ∈ toE.ker ↔ A.1 ∈ Z := fun A => by
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff A.1
  let L := AlgebraicClosure K
  let ιK : K →+* L := algebraMap K L
  have hιK_inj : Function.Injective ιK := RingHom.injective ιK
  let mapL : Matrix.SpecialLinearGroup (Fin 3) K →* Matrix.SpecialLinearGroup (Fin 3) L :=
    Matrix.SpecialLinearGroup.map ιK
  have hmapL_inj : Function.Injective mapL := by
    intro A B hAB
    apply Subtype.ext; ext i j
    exact hιK_inj (congrFun (congrFun (congrArg Subtype.val hAB) i) j)
  -- Split into Case 1 (`Etilde` abelian) and Case 2 (`Etilde` non-abelian)!
  by_cases hAb : ∀ A B : Etilde, A * B = B * A
  · -- Case 1: `Etilde` is abelian!
    -- Choose `N` with `(N : L) ≠ 0` and `∀ A : Etilde, A ^ N = 1` (`N = r` if `(3 : K) = 0`, else `N = 3 * r`).
    have hpowN : ∃ N : ℕ, (N : L) ≠ 0 ∧ ∀ A : Etilde, A ^ N = 1 := by
      by_cases h3 : (3 : K) = 0
      · refine ⟨r, by simpa [map_natCast] using fun h => hrK (hιK_inj (by simpa using h)), fun A => ?_⟩
        have hArZ : (A ^ r).1 ∈ Z := by
          rw [← htoE_ker (A ^ r), MonoidHom.mem_ker, map_pow]
          exact Subtype.ext (by have := hE.2 (toE A).1 (toE A).2; simpa using this)
        obtain ⟨c, hc3, hsc⟩ := (mem_center_sl3_iff (A ^ r).1).mp hArZ
        have hc1 : c = 1 := by
          have hsub3 : (c - 1) ^ 3 = 0 := by
            have h3c : (3 : K) * c = 0 := by rw [h3, zero_mul]
            linear_combination hc3 - c * h3c + h3c
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub3)
        apply Subtype.ext; apply Subtype.ext
        rw [hsc, hc1]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
      · refine ⟨3 * r, ?_, fun A => ?_⟩
        · intro h0
          have hK0 : (3 : K) * (r : K) = 0 := by
            apply hιK_inj
            rw [map_mul, map_zero, map_ofNat, map_natCast]
            rw [Nat.cast_mul, Nat.cast_ofNat] at h0
            exact h0
          rcases mul_eq_zero.mp hK0 with h | h
          · exact h3 h
          · exact hrK h
        · have hArZ : (A ^ r).1 ∈ Z := by
            rw [← htoE_ker (A ^ r), MonoidHom.mem_ker, map_pow]
            exact Subtype.ext (by have := hE.2 (toE A).1 (toE A).2; simpa using this)
          obtain ⟨c, hc3, hsc⟩ := (mem_center_sl3_iff (A ^ r).1).mp hArZ
          have hA3r : ((A ^ r) ^ 3).1.1 = 1 := by
            change ((A ^ r).1.1) ^ 3 = 1
            rw [hsc, ← map_pow, hc3, map_one]
          apply Subtype.ext; apply Subtype.ext
          rw [mul_comm, pow_mul]
          exact hA3r
    obtain ⟨N, hNL, hEpowN⟩ := hpowN
    let ρ : Etilde →* Module.End L (Fin 3 → L) :=
      { toFun := fun A => Matrix.toLin' (mapL A.1).1
        map_one' := by simp; rfl
        map_mul' := fun A B => by
          ext v; simp [Module.End.mul_apply] }
    have hρ_comm : ∀ A B : Etilde, ρ A * ρ B = ρ B * ρ A := fun A B => by
      rw [← map_mul, ← map_mul, hAb A B]
    have hρ_pow : ∀ A : Etilde, (ρ A) ^ N = 1 := fun A => by
      rw [← map_pow, hEpowN A, map_one]
    obtain ⟨b, χ, hb⟩ := exists_common_eigenbasis ρ hρ_comm N hNL hρ_pow
    have hdim3 : Module.finrank L (Fin 3 → L) = 3 := by simp
    let i0 : Fin (Module.finrank L (Fin 3 → L)) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank L (Fin 3 → L)) := ⟨1, by omega⟩
    let i2 : Fin (Module.finrank L (Fin 3 → L)) := ⟨2, by omega⟩
    -- Define `ψ : Etilde →* L × L` (actually `Lˣ × Lˣ`) via `A ↦ (χ i0 A / χ i1 A, χ i1 A / χ i2 A)`.
    let ψ : Etilde →* Lˣ × Lˣ :=
      { toFun := fun A => (χ i0 A * (χ i1 A)⁻¹, χ i1 A * (χ i2 A)⁻¹)
        map_one' := by simp
        map_mul' := fun A B => by
          ext <;> simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv_rev, Units.val_mul] <;> ring }
    -- `ker ψ = toE.ker` (`A` is scalar iff all 3 eigenvalues agree)!
    have hker_eq : ψ.ker = toE.ker := by
      ext A
      rw [MonoidHom.mem_ker, htoE_ker]
      constructor
      · intro hA
        have h01 : χ i0 A = χ i1 A := mul_inv_eq_one.mp (congrArg Prod.fst hA)
        have h12 : χ i1 A = χ i2 A := mul_inv_eq_one.mp (congrArg Prod.snd hA)
        have hall : ∀ i : Fin (Module.finrank L (Fin 3 → L)), χ i A = χ i0 A := by
          intro i
          rcases i with ⟨k, hk⟩
          have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hcases with rfl | rfl | rfl
          · rfl
          · exact h01.symm
          · exact (h01.trans h12).symm
        -- Hence `ρ A = (χ i0 A : L) • 1` on the basis `b`, so `mapL A.1` is scalar!
        have hlin : ρ A = (χ i0 A : L) • LinearMap.id := by
          apply b.ext; intro i
          rw [hb i A, hall i]; simp
        have hmatL : (mapL A.1).1 = Matrix.scalar (Fin 3) (χ i0 A : L) := by
          apply Matrix.toLin'.injective
          rw [show Matrix.toLin' (mapL A.1).1 = ρ A from rfl, hlin]
          ext v j; simp [Matrix.scalar_apply, Pi.single_apply]
        -- Since `mapL A.1 = A.1.map ιK` is scalar over `L` and `ιK` is injective, `A.1` is scalar over `K`!
        rw [mem_center_sl3_iff]
        refine ⟨A.1.1 0 0, ?_, ?_⟩
        · have hscK : A.1.1 = Matrix.scalar (Fin 3) (A.1.1 0 0) := by
            ext r' c'
            apply hιK_inj
            have h00 : ιK (A.1.1 0 0) = (χ i0 A : L) := by
              have := congrFun (congrFun hmatL 0) 0
              simpa [mapL, Matrix.scalar_apply] using this
            have hrc : ιK (A.1.1 r' c') = if r' = c' then (χ i0 A : L) else 0 := by
              have := congrFun (congrFun hmatL r') c'
              simpa [mapL, Matrix.scalar_apply, Matrix.diagonal_apply] using this
            simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
            rw [hrc, ← h00]; split_ifs <;> simp
          have hdet : A.1.1.det = 1 := A.1.2
          rw [hscK, Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_three] at hdet
          linear_combination hdet
        · ext r' c'
          apply hιK_inj
          have h00 : ιK (A.1.1 0 0) = (χ i0 A : L) := by
            have := congrFun (congrFun hmatL 0) 0
            simpa [mapL, Matrix.scalar_apply] using this
          have hrc : ιK (A.1.1 r' c') = if r' = c' then (χ i0 A : L) else 0 := by
            have := congrFun (congrFun hmatL r') c'
            simpa [mapL, Matrix.scalar_apply, Matrix.diagonal_apply] using this
          simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
          rw [hrc, ← h00]; split_ifs <;> simp
      · intro hAZ
        obtain ⟨c, _, hsc⟩ := (mem_center_sl3_iff A.1).mp hAZ
        have hlin : ∀ i, χ i A = Units.mk0 (ιK c) (by
            intro h0
            have hc0 : c = 0 := hιK_inj (by simpa using h0)
            have hdet : A.1.1.det = 1 := A.1.2
            rw [hsc, hc0, map_zero, Matrix.det_zero] at hdet
            exact zero_ne_one hdet) := by
          intro i
          have h1 := hb i A
          have h2 : ρ A (b i) = ιK c • b i := by
            change (mapL A.1).1.mulVec (b i) = ιK c • b i
            have hscL : (mapL A.1).1 = Matrix.scalar (Fin 3) (ιK c) := by
              ext r' c'; simp [mapL, hsc, Matrix.scalar_apply, Matrix.diagonal_apply]
              split_ifs <;> simp
            rw [hscL]
            ext j; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
          apply Units.ext
          exact smul_left_injective L (b.ne_zero i) (h1.symm.trans h2)
        ext <;> simp [ψ, hlin i0, hlin i1, hlin i2]
    -- Every element of `ψ.range` lies in `μ_r(L) × μ_r(L)`!
    have hψ_pow_r : ∀ A : Etilde, (ψ A) ^ r = 1 := by
      intro A
      rw [← map_pow]
      have hAr : A ^ r ∈ toE.ker := by
        rw [MonoidHom.mem_ker, map_pow]
        exact Subtype.ext (by have := hE.2 (toE A).1 (toE A).2; simpa using this)
      rw [← hker_eq] at hAr
      exact MonoidHom.mem_ker.mp hAr
    -- `Nat.card E = Nat.card ψ.range ≤ r * r = r^2`!
    have hcard_E_eq : Nat.card E = Nat.card ψ.range := by
      have e1 : (Etilde ⧸ toE.ker) ≃* E := QuotientGroup.quotientKerEquivOfSurjective toE htoE_surj
      have e2 : (Etilde ⧸ ψ.ker) ≃* ψ.range := QuotientGroup.quotientKerEquivRange ψ
      have e3 : (Etilde ⧸ toE.ker) ≃* (Etilde ⧸ ψ.ker) := QuotientGroup.quotientMulEquivOfEq hker_eq.symm
      exact (Nat.card_congr e1.toEquiv).symm.trans ((Nat.card_congr e3.toEquiv).trans (Nat.card_congr e2.toEquiv))
    let S1 : Finset L := Finset.univ.image (fun p : ψ.range => (p.1.1 : L))
    let S2 : Finset L := Finset.univ.image (fun p : ψ.range => (p.1.2 : L))
    have hS1_le : S1.card ≤ r := card_finset_pow_eq_one_le S1 hr.pos (by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨_, A, rfl⟩, _, rfl⟩
      have h1 := congrArg (fun p : Lˣ × Lˣ => (p.1 : L)) (hψ_pow_r A)
      simpa using h1)
    have hS2_le : S2.card ≤ r := card_finset_pow_eq_one_le S2 hr.pos (by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨_, A, rfl⟩, _, rfl⟩
      have h2 := congrArg (fun p : Lˣ × Lˣ => (p.2 : L)) (hψ_pow_r A)
      simpa using h2)
    let emb : ψ.range → S1 × S2 := fun p =>
      (⟨(p.1.1 : L), Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩,
       ⟨(p.1.2 : L), Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩)
    have hemb_inj : Function.Injective emb := by
      intro p q hpq
      apply Subtype.ext; apply Prod.ext
      · exact Units.ext (congrArg (fun z => z.1.1) hpq)
      · exact Units.ext (congrArg (fun z => z.2.1) hpq)
    rw [hcard_E_eq, Nat.card_eq_fintype_card]
    calc Fintype.card ψ.range ≤ Fintype.card (S1 × S2) := Fintype.card_le_of_injective emb hemb_inj
      _ = S1.card * S2.card := by simp
      _ ≤ r * r := Nat.mul_le_mul hS1_le hS2_le
      _ = r ^ 2 := (sq r).symm
  · -- Case 2: `Etilde` is NON-ABELIAN!
    push Not at hAb
    obtain ⟨A, B, hAB_ne⟩ := hAb
    -- Commutator `w := A * B * A⁻¹ * B⁻¹` lies in `Z \ {1}`!
    have hwZ : (A * B * A⁻¹ * B⁻¹).1 ∈ Z := by
      rw [← htoE_ker]
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
      have hc : toE A * toE B = toE B * toE A :=
        Subtype.ext (hE.1 (toE A).1 (toE A).2 (toE B).1 (toE B).2)
      rw [hc]; group
    obtain ⟨ω, hω3, hωsc⟩ := (mem_center_sl3_iff (A * B * A⁻¹ * B⁻¹).1).mp hwZ
    have hω_ne1 : ω ≠ 1 := by
      intro h1; subst h1
      apply hAB_ne; apply Subtype.ext; apply Subtype.ext
      have hAB1 : (A * B * A⁻¹ * B⁻¹).1.1 = 1 := by
        rw [hωsc]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
      have hAB2 : A * B * A⁻¹ * B⁻¹ = 1 := Subtype.ext (Subtype.ext hAB1)
      have hAB3 : A * B = B * A := by
        calc A * B = (A * B * A⁻¹ * B⁻¹) * (B * A) := by group
          _ = 1 * (B * A) := by rw [hAB2]
          _ = B * A := one_mul _
      exact congrArg (fun z : Etilde => z.1.1) hAB3
    -- Commutation relation `A * B = ω • (B * A)` in `M_3(K)`.
    have hAB_comm : A.1.1 * B.1.1 = ω • (B.1.1 * A.1.1) := by
      have h1 : (A * B * A⁻¹ * B⁻¹).1.1 * (B.1.1 * A.1.1) = Matrix.scalar (Fin 3) ω * (B.1.1 * A.1.1) :=
        congrArg (· * (B.1.1 * A.1.1)) hωsc
      have h2 : (A * B * A⁻¹ * B⁻¹).1.1 * (B.1.1 * A.1.1) = A.1.1 * B.1.1 := by
        have : (A * B * A⁻¹ * B⁻¹) * (B * A) = A * B := by group
        exact congrArg (fun z : Etilde => z.1.1) this
      rw [h2, Matrix.scalar_apply] at h1
      rw [h1]; ext i j; simp [Matrix.diagonal_mul]
    -- Deduce `r = 3` (since `A^r ∈ Z` commutes with `B`, while `A^r * B = ω^r • (B * A^r)` ⇒ `ω^r = 1`)!
    have hr3 : r = 3 := by
      have hpow_comm : ∀ k : ℕ, (A.1.1 ^ k) * B.1.1 = (ω ^ k) • (B.1.1 * (A.1.1 ^ k)) := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, pow_succ, Matrix.mul_assoc, hAB_comm, Matrix.mul_smul, ← Matrix.mul_assoc,
            ih, Matrix.smul_mul, smul_smul, mul_comm ω, Matrix.mul_assoc]
      have hArZ : (A ^ r).1 ∈ Z := by
        rw [← htoE_ker, MonoidHom.mem_ker, map_pow]
        exact Subtype.ext (by have := hE.2 (toE A).1 (toE A).2; simpa using this)
      have hArB : (A.1.1 ^ r) * B.1.1 = B.1.1 * (A.1.1 ^ r) := by
        have := congrArg Subtype.val ((Subgroup.mem_center_iff.mp hArZ) B.1).symm
        simpa using this
      have hωr_eq := (hpow_comm r).symm.trans hArB
      have hωr1 : ω ^ r = 1 := by
        have hBA_ne0 : B.1.1 * A.1.1 ^ r ≠ 0 := by
          intro h0
          have hdet : (B.1 * A.1 ^ r).1.det = 1 := (B.1 * A.1 ^ r).2
          have hval : (B.1 * A.1 ^ r).1 = 0 := by simpa using h0
          rw [hval, Matrix.det_zero] at hdet
          exact zero_ne_one hdet
        have hsub : (ω ^ r - 1) • (B.1.1 * A.1.1 ^ r) = 0 := by
          rw [sub_smul, one_smul, hωr_eq, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hBA_ne0)
      have hord3 : orderOf ω = 3 := by
        have hdvd : orderOf ω ∣ 3 := orderOf_dvd_of_pow_eq_one hω3
        have hne1 : orderOf ω ≠ 1 := fun h1 => hω_ne1 (orderOf_eq_one_iff.mp h1)
        exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
      have h3r : 3 ∣ r := hord3 ▸ orderOf_dvd_of_pow_eq_one hωr1
      exact ((hr.eq_one_or_self_of_dvd 3 h3r).resolve_left (by decide)).symm
    -- Now construct the explicit commutator pairing `pair : Etilde →* Z × Z` with `ker pair = Z ∩ Etilde`!
    have hcomm_mem_Z : ∀ C D : Etilde, (C * D * C⁻¹ * D⁻¹).1 ∈ Z := by
      intro C D
      rw [← htoE_ker, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
      have hc : toE C * toE D = toE D * toE C :=
        Subtype.ext (hE.1 (toE C).1 (toE C).2 (toE D).1 (toE D).2)
      rw [hc]; group
    let commWith (D : Etilde) : Etilde →* Z :=
      { toFun := fun C => ⟨(C * D * C⁻¹ * D⁻¹).1, hcomm_mem_Z C D⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun C₁ C₂ => by
          apply Subtype.ext
          have hcent := Subgroup.mem_center_iff.mp (hcomm_mem_Z C₂ D) C₁.1
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv] at hcent
          change (C₁.1 * C₂.1) * D.1 * (C₁.1 * C₂.1)⁻¹ * D.1⁻¹ =
            (C₁.1 * D.1 * C₁.1⁻¹ * D.1⁻¹) * (C₂.1 * D.1 * C₂.1⁻¹ * D.1⁻¹)
          calc (C₁.1 * C₂.1) * D.1 * (C₁.1 * C₂.1)⁻¹ * D.1⁻¹
              = C₁.1 * ((C₂.1 * D.1 * C₂.1⁻¹ * D.1⁻¹) * D.1) * C₁.1⁻¹ * D.1⁻¹ := by group
            _ = (C₁.1 * (C₂.1 * D.1 * C₂.1⁻¹ * D.1⁻¹)) * D.1 * C₁.1⁻¹ * D.1⁻¹ := by group
            _ = ((C₂.1 * D.1 * C₂.1⁻¹ * D.1⁻¹) * C₁.1) * D.1 * C₁.1⁻¹ * D.1⁻¹ := by rw [hcent]
            _ = (C₂.1 * D.1 * C₂.1⁻¹ * D.1⁻¹) * (C₁.1 * D.1 * C₁.1⁻¹ * D.1⁻¹) := by group
            _ = (C₁.1 * D.1 * C₁.1⁻¹ * D.1⁻¹) * (C₂.1 * D.1 * C₂.1⁻¹ * D.1⁻¹) :=
                (Subgroup.mem_center_iff.mp (hcomm_mem_Z C₂ D) _).symm }
    let pair : Etilde →* Z × Z := (commWith A).prod (commWith B)
    -- Show `pair.ker ≤ toE.ker` (any `C ∈ Etilde` commuting with `A` and `B` is scalar)!
    have hker_le : pair.ker ≤ toE.ker := by
      intro C hC
      rw [MonoidHom.mem_ker] at hC
      have hCA : C.1 * A.1 = A.1 * C.1 := by
        have h1 : C.1 * A.1 * C.1⁻¹ * A.1⁻¹ = 1 := congrArg (fun p : Z × Z => p.1.1) hC
        calc C.1 * A.1 = (C.1 * A.1 * C.1⁻¹ * A.1⁻¹) * (A.1 * C.1) := by group
          _ = A.1 * C.1 := by rw [h1, one_mul]
      have hCB : C.1 * B.1 = B.1 * C.1 := by
        have h1 : C.1 * B.1 * C.1⁻¹ * B.1⁻¹ = 1 := congrArg (fun p : Z × Z => p.2.1) hC
        calc C.1 * B.1 = (C.1 * B.1 * C.1⁻¹ * B.1⁻¹) * (B.1 * C.1) := by group
          _ = B.1 * C.1 := by rw [h1, one_mul]
      -- Over `L = AlgebraicClosure K`, pick an eigenvector `v ≠ 0` of `AL := mapL A.1`!
      set AL := (mapL A.1).1
      set BL := (mapL B.1).1
      set CL := (mapL C.1).1
      set BiL := (mapL B.1⁻¹).1
      have hBiB : BiL * BL = 1 := by
        have : mapL B.1⁻¹ * mapL B.1 = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        exact congrArg Subtype.val this
      have hBBi : BL * BiL = 1 := by
        have : mapL B.1 * mapL B.1⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        exact congrArg Subtype.val this
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (Matrix.toLin' AL)
      obtain ⟨v0, hv0_ev⟩ := hlam.exists_hasEigenvector
      have hv0_ne0 : v0 ≠ 0 := hv0_ev.2
      have hAv0 : AL.mulVec v0 = lam • v0 := hv0_ev.apply_eq_smul
      have hlam_ne0 : lam ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hAv0
        have h1 : (mapL A.1⁻¹).1.mulVec (AL.mulVec v0) = 0 := by rw [hAv0, Matrix.mulVec_zero]
        have hinv : (mapL A.1⁻¹).1 * AL = 1 :=
          congrArg Subtype.val (show mapL A.1⁻¹ * mapL A.1 = 1 by rw [← map_mul, inv_mul_cancel, map_one])
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h1
        exact hv0_ne0 h1
      have hAB_L : AL * BL = ιK ω • (BL * AL) := by
        ext i j
        have h1 := congrArg ιK (congrFun (congrFun hAB_comm i) j)
        simp only [AL, BL, mapL, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.mul_apply,
          Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at h1 ⊢
        exact h1
      set v1 : Fin 3 → L := BL.mulVec v0
      set v2 : Fin 3 → L := BL.mulVec v1
      have hv1_ne0 : v1 ≠ 0 := fun h0 => hv0_ne0 (by
        have := congrArg (BiL.mulVec ·) h0
        rwa [Matrix.mulVec_mulVec, hBiB, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
      have hv2_ne0 : v2 ≠ 0 := fun h0 => hv1_ne0 (by
        have := congrArg (BiL.mulVec ·) h0
        rwa [Matrix.mulVec_mulVec, hBiB, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
      have hAv1 : AL.mulVec v1 = (ιK ω * lam) • v1 := by
        change AL.mulVec (BL.mulVec v0) = _
        rw [Matrix.mulVec_mulVec, hAB_L, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hAv0,
          Matrix.mulVec_smul, smul_smul]
      have hAv2 : AL.mulVec v2 = (ιK ω ^ 2 * lam) • v2 := by
        change AL.mulVec (BL.mulVec v1) = (ιK ω ^ 2 * lam) • (BL.mulVec v1)
        rw [Matrix.mulVec_mulVec, hAB_L, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hAv1,
          Matrix.mulVec_smul, smul_smul]; ring_nf
      -- Eigenvalues `lam, ιK ω * lam, ιK ω^2 * lam` are pairwise distinct!
      have hωL_ne1 : ιK ω ≠ 1 := fun h => hω_ne1 (hιK_inj (by simpa using h))
      have hωL3 : ιK ω ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
      have hωL2_ne1 : ιK ω ^ 2 ≠ 1 := by
        intro h2
        have : ιK ω = 1 := by
          calc ιK ω = ιK ω * 1 := (mul_one _).symm
            _ = ιK ω * (ιK ω ^ 2) := by rw [h2]
            _ = ιK ω ^ 3 := by ring
            _ = 1 := hωL3
        exact hωL_ne1 this
      have hωL_ne2 : ιK ω ≠ ιK ω ^ 2 := by
        intro h; apply hωL_ne1
        have hne0 : ιK ω ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at hωL3; exact zero_ne_one hωL3
        exact mul_left_cancel₀ hne0 (by linear_combination -h)
      have hlam01 : lam ≠ ιK ω * lam := fun h => hωL_ne1 (mul_right_cancel₀ hlam_ne0 (by linear_combination -h))
      have hlam02 : lam ≠ ιK ω ^ 2 * lam := fun h => hωL2_ne1 (mul_right_cancel₀ hlam_ne0 (by linear_combination -h))
      have hlam12 : ιK ω * lam ≠ ιK ω ^ 2 * lam := fun h => hωL_ne2 (mul_right_cancel₀ hlam_ne0 h)
      -- `v0, v1, v2` are linearly independent in `Fin 3 → L`, hence span `Fin 3 → L`!
      let vs : Fin 3 → (Fin 3 → L) := ![v0, v1, v2]
      let μs : Fin 3 → L := ![lam, ιK ω * lam, ιK ω ^ 2 * lam]
      have hvs_ev : ∀ j : Fin 3, AL.mulVec (vs j) = μs j • vs j := by
        intro j; fin_cases j
        · exact hAv0
        · exact hAv1
        · exact hAv2
      have hμ_inj : Function.Injective μs := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact (hlam01 hab).elim
        · exact (hlam02 hab).elim
        · exact (hlam01.symm hab).elim
        · rfl
        · exact (hlam12 hab).elim
        · exact (hlam02.symm hab).elim
        · exact (hlam12.symm hab).elim
        · rfl
      have hli : LinearIndependent L vs := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        -- Apply `(AL - μs j • 1)` twice to isolate each `c i`!
        have hkill_i : ∀ i : Fin 3,
            (∏ j ∈ Finset.univ.erase i, (μs i - μs j)) • (c i • vs i) = 0 := by
          intro i
          have hsum_eq : c 0 • vs 0 + c 1 • vs 1 + c 2 • vs 2 = 0 := by
            simpa [Fin.sum_univ_three, add_assoc] using hc
          have hstep : ∀ (a b : L) (u : Fin 3 → L),
              (AL - a • 1).mulVec ((AL - b • 1).mulVec u) =
              AL.mulVec (AL.mulVec u) - (a + b) • AL.mulVec u + (a * b) • u := by
            intro a b u
            simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              Matrix.mulVec_sub, Matrix.mulVec_smul]
            ext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          have happly : ∀ (a b : L),
              ((μs 0 - a) * (μs 0 - b)) • (c 0 • vs 0) +
              ((μs 1 - a) * (μs 1 - b)) • (c 1 • vs 1) +
              ((μs 2 - a) * (μs 2 - b)) • (c 2 • vs 2) = 0 := by
            intro a b
            have h0 : (AL - a • 1).mulVec ((AL - b • 1).mulVec (c 0 • vs 0 + c 1 • vs 1 + c 2 • vs 2)) = 0 := by
              rw [hsum_eq, Matrix.mulVec_zero, Matrix.mulVec_zero]
            have hterm : ∀ k : Fin 3, (AL - a • 1).mulVec ((AL - b • 1).mulVec (c k • vs k)) =
                ((μs k - a) * (μs k - b)) • (c k • vs k) := by
              intro k
              rw [hstep, Matrix.mulVec_smul, hvs_ev k, Matrix.mulVec_smul, Matrix.mulVec_smul,
                hvs_ev k, smul_smul, smul_smul, smul_smul]
              ext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
            simp only [Matrix.mulVec_add, hterm] at h0
            exact h0
          rcases i with ⟨k, hk⟩
          interval_cases k
          · have h := happly (μs 1) (μs 2)
            simp only [sub_self, zero_mul, mul_zero, zero_smul, add_zero] at h
            have hE : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
            change (∏ j ∈ Finset.univ.erase (0 : Fin 3), (μs 0 - μs j)) • (c 0 • vs 0) = 0
            rw [hE, Finset.prod_pair (by decide)]; exact h
          · have h := happly (μs 0) (μs 2)
            simp only [sub_self, zero_mul, mul_zero, zero_smul, add_zero, zero_add] at h
            have hE : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
            change (∏ j ∈ Finset.univ.erase (1 : Fin 3), (μs 1 - μs j)) • (c 1 • vs 1) = 0
            rw [hE, Finset.prod_pair (by decide)]; exact h
          · have h := happly (μs 0) (μs 1)
            simp only [sub_self, zero_mul, mul_zero, zero_smul, add_zero, zero_add] at h
            have hE : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
            change (∏ j ∈ Finset.univ.erase (2 : Fin 3), (μs 2 - μs j)) • (c 2 • vs 2) = 0
            rw [hE, Finset.prod_pair (by decide)]; exact h
        intro i
        have hi := hkill_i i
        have hprod_ne0 : (∏ j ∈ Finset.univ.erase i, (μs i - μs j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun j hj =>
            sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hμ_inj h).symm))
        have hcvi : c i • vs i = 0 := (smul_eq_zero.mp hi).resolve_left hprod_ne0
        have hvi_ne0 : vs i ≠ 0 := by
          fin_cases i
          · exact hv0_ne0
          · exact hv1_ne0
          · exact hv2_ne0
        exact (smul_eq_zero.mp hcvi).resolve_right hvi_ne0
      let bL : Module.Basis (Fin 3) L (Fin 3 → L) :=
        basisOfLinearIndependentOfCardEqFinrank hli (by simp)
      have hbL_coe : ∀ k : Fin 3, bL k = vs k := fun k => by simp [bL]
      -- Since `CL` commutes with `AL`, `CL` preserves each 1-dim eigenspace `L • vs j`!
      have hCA_L : CL * AL = AL * CL := by
        have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) K => (mapL M).1) hCA
        simpa [CL, AL, mapL] using this
      have hCB_L : CL * BL = BL * CL := by
        have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) K => (mapL M).1) hCB
        simpa [CL, BL, mapL] using this
      have hC_diag : ∀ j : Fin 3, ∃ cj : L, CL.mulVec (vs j) = cj • vs j := by
        intro j
        set d := bL.repr (CL.mulVec (vs j))
        have hexp : CL.mulVec (vs j) = ∑ k : Fin 3, d k • vs k := by
          have := (bL.sum_repr (CL.mulVec (vs j))).symm
          simp only [hbL_coe] at this
          exact this
        have hAC : AL.mulVec (CL.mulVec (vs j)) = μs j • (CL.mulVec (vs j)) := by
          rw [Matrix.mulVec_mulVec, ← hCA_L, ← Matrix.mulVec_mulVec, hvs_ev j, Matrix.mulVec_smul]
        have hzero : ∑ k : Fin 3, (d k * (μs k - μs j)) • vs k = 0 := by
          have h1 : AL.mulVec (∑ k : Fin 3, d k • vs k) = ∑ k : Fin 3, (d k * μs k) • vs k := by
            simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hvs_ev, smul_smul]
          have h2 : μs j • (∑ k : Fin 3, d k • vs k) = ∑ k : Fin 3, (d k * μs j) • vs k := by
            simp only [Finset.smul_sum, smul_smul, mul_comm]
          rw [hexp] at hAC
          rw [h1, h2] at hAC
          have h3 : ∑ k : Fin 3, (d k * μs k) • vs k - ∑ k : Fin 3, (d k * μs j) • vs k = 0 :=
            sub_eq_zero.mpr hAC
          rw [← Finset.sum_sub_distrib] at h3
          simpa only [← sub_smul, ← mul_sub] using h3
        have hdk0 : ∀ k : Fin 3, k ≠ j → d k = 0 := by
          intro k hkj
          have hcoeff := Fintype.linearIndependent_iff.mp hli _ hzero k
          exact (mul_eq_zero.mp hcoeff).resolve_right (sub_ne_zero.mpr (fun h => hkj (hμ_inj h)))
        refine ⟨d j, ?_⟩
        rw [hexp, Finset.sum_eq_single j (fun k _ hkj => by rw [hdk0 k hkj, zero_smul]) (by simp)]
      obtain ⟨c0, hc0⟩ := hC_diag 0
      obtain ⟨c1, hc1⟩ := hC_diag 1
      obtain ⟨c2, hc2⟩ := hC_diag 2
      -- Commuting with `BL` forces `c0 = c1 = c2`!
      have hc01 : c1 = c0 := by
        have h1 : CL.mulVec v1 = c0 • v1 := by
          change CL.mulVec (BL.mulVec v0) = _
          rw [Matrix.mulVec_mulVec, hCB_L, ← Matrix.mulVec_mulVec, show v0 = vs 0 from rfl, hc0,
            Matrix.mulVec_smul]; rfl
        exact smul_left_injective L hv1_ne0 ((show CL.mulVec v1 = c1 • v1 from hc1).symm.trans h1)
      have hc12 : c2 = c1 := by
        have h1 : CL.mulVec v2 = c1 • v2 := by
          change CL.mulVec (BL.mulVec v1) = _
          rw [Matrix.mulVec_mulVec, hCB_L, ← Matrix.mulVec_mulVec, show v1 = vs 1 from rfl, hc1,
            Matrix.mulVec_smul]; rfl
        exact smul_left_injective L hv2_ne0 ((show CL.mulVec v2 = c2 • v2 from hc2).symm.trans h1)
      -- Hence `CL = c0 • 1` on the basis `bL`, so `C.1 ∈ Z`!
      have hCL_sc : CL = Matrix.scalar (Fin 3) c0 := by
        apply Matrix.toLin'.injective
        apply bL.ext; intro j
        rw [hbL_coe]
        change CL.mulVec (vs j) = (Matrix.scalar (Fin 3) c0).mulVec (vs j)
        have hRHS : (Matrix.scalar (Fin 3) c0).mulVec (vs j) = c0 • vs j := by
          ext t; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
        rw [hRHS]
        fin_cases j
        · exact hc0
        · rw [← hc01]; exact hc1
        · rw [← hc01, ← hc12]; exact hc2
      rw [htoE_ker, mem_center_sl3_iff]
      have hscK : C.1.1 = Matrix.scalar (Fin 3) (C.1.1 0 0) := by
        ext r' c'; apply hιK_inj
        have h00 : ιK (C.1.1 0 0) = c0 := by
          have := congrFun (congrFun hCL_sc 0) 0
          simpa [CL, mapL, Matrix.scalar_apply] using this
        have hrc : ιK (C.1.1 r' c') = if r' = c' then c0 else 0 := by
          have := congrFun (congrFun hCL_sc r') c'
          simpa [CL, mapL, Matrix.scalar_apply, Matrix.diagonal_apply] using this
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
        rw [hrc, ← h00]; split_ifs <;> simp
      have hdet : C.1.1.det = 1 := C.1.2
      rw [hscK, Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_three] at hdet
      exact ⟨C.1.1 0 0, by linear_combination hdet, hscK⟩
    -- Since `pair.ker ≤ toE.ker`, `Nat.card E ≤ Nat.card (Etilde ⧸ pair.ker) = Nat.card pair.range ≤ |Z|^2 ≤ 3^2 = r^2`!
    have hcard_E_le : Nat.card E ≤ Nat.card pair.range := by
      have eE : (Etilde ⧸ toE.ker) ≃* E := QuotientGroup.quotientKerEquivOfSurjective toE htoE_surj
      have eP : (Etilde ⧸ pair.ker) ≃* pair.range := QuotientGroup.quotientKerEquivRange pair
      let q : (Etilde ⧸ pair.ker) →* (Etilde ⧸ toE.ker) :=
        QuotientGroup.map pair.ker toE.ker (MonoidHom.id Etilde) (by simpa using hker_le)
      have hq_surj : Function.Surjective q := by
        intro y
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective toE.ker y
        exact ⟨QuotientGroup.mk' pair.ker x, rfl⟩
      calc Nat.card E = Nat.card (Etilde ⧸ toE.ker) := (Nat.card_congr eE.toEquiv).symm
        _ ≤ Nat.card (Etilde ⧸ pair.ker) := Nat.card_le_card_of_surjective q hq_surj
        _ = Nat.card pair.range := Nat.card_congr eP.toEquiv
    have hcard_pair : Nat.card pair.range ≤ Nat.card Z * Nat.card Z := by
      have h1 : Nat.card pair.range ≤ Nat.card (Z × Z) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      simpa [Nat.card_prod] using h1
    rw [hr3]
    calc Nat.card E ≤ Nat.card pair.range := hcard_E_le
      _ ≤ Nat.card Z * Nat.card Z := hcard_pair
      _ ≤ 3 * 3 := Nat.mul_le_mul hZ_le3 hZ_le3
      _ = 3 ^ 2 := by decide

end PSL3Coprime

/-! ## Section 3: Characteristic-`p` `p`-Rank Bounds for `PSL_3(𝔽_p)` and `PSU_3(𝔽_p)` (`p` odd) -/

section CharacteristicP

/-- **Unconditional `m(PSL_3(𝔽_p)) ≤ 2`** (Theorem 1.6(3a) & Palomar Flagship 4). -/
theorem prank_psl3_le_two (p r : ℕ) (hp : Nat.Prime p) (hr : Nat.Prime r)
    (E : Subgroup (PSL 3 (ZMod p))) (hE : IsElemAbelian r E) :
    Nat.card E ≤ r ^ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_cases hrp : r = p
  · -- Characteristic `p` case: `U_3(𝔽_p)` is a non-abelian Sylow `p`-subgroup of `PSL_3(𝔽_p)` of order `p^3`!
    rw [hrp]
    have hE' : IsElemAbelian p E := hrp ▸ hE
    clear hrp hr hE; rename' hE' => hE
    -- Compute `v_p(Nat.card (PSL 3 (ZMod p))) = 3` using `Matrix.card_SL_field`.
    set Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
    have hSL_card : Nat.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) =
        p ^ 3 * (p ^ 2 - 1) * (p ^ 3 - 1) := by
      rw [Matrix.card_SL_field]
      simp only [ZMod.card, Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one]
      have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      have hnum : (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) =
          (p ^ 3 * (p ^ 2 - 1) * (p ^ 3 - 1)) * (p - 1) := by
        have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp.one_le
        have hp3 : 1 ≤ p ^ 3 := one_le_pow₀ hp.one_le
        have hpp3 : p ≤ p ^ 3 := le_self_pow₀ hp.one_le (by decide)
        have hp2p3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by decide)
        zify [hp.one_le, hp2, hp3, hpp3, hp2p3]
        ring
      rw [hnum, Nat.mul_div_cancel _ hp1]
    -- Build the non-abelian upper-triangular unipotent subgroup `U3 ≤ SL_3(𝔽_p)` of order `p^3`!
    let mkU (a b c : ZMod p) : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) :=
      ⟨!![1, a, b; 0, 1, c; 0, 0, 1], by simp [Matrix.det_fin_three]⟩
    let U3 : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :=
      { carrier := { M | ∃ a b c : ZMod p, M = mkU a b c }
        one_mem' := ⟨0, 0, 0, by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mkU]⟩
        mul_mem' := by
          rintro _ _ ⟨a1, b1, c1, rfl⟩ ⟨a2, b2, c2, rfl⟩
          refine ⟨a1 + a2, b1 + b2 + a1 * c2, c1 + c2, ?_⟩
          apply Subtype.ext
          change (mkU a1 b1 c1).1 * (mkU a2 b2 c2).1 = (mkU (a1 + a2) (b1 + b2 + a1 * c2) (c1 + c2)).1
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [mkU, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
        inv_mem' := by
          rintro _ ⟨a, b, c, rfl⟩
          refine ⟨-a, a * c - b, -c, ?_⟩
          symm
          apply eq_inv_of_mul_eq_one_left
          apply Subtype.ext
          change (mkU (-a) (a * c - b) (-c)).1 * (mkU a b c).1 = 1
          ext i j
          fin_cases i <;> fin_cases j <;>
            (simp [mkU, Matrix.mul_apply, Fin.sum_univ_three]; try ring) }
    let toU3 : ZMod p × ZMod p × ZMod p → U3 := fun t => ⟨mkU t.1 t.2.1 t.2.2, t.1, t.2.1, t.2.2, rfl⟩
    have htoU3_bij : Function.Bijective toU3 := by
      refine ⟨?_, ?_⟩
      · intro s t hst
        have hv := congrArg (fun z : U3 => z.1.1) hst
        have h01 : s.1 = t.1 := congrFun (congrFun hv 0) 1
        have h02 : s.2.1 = t.2.1 := congrFun (congrFun hv 0) 2
        have h12 : s.2.2 = t.2.2 := congrFun (congrFun hv 1) 2
        exact Prod.ext h01 (Prod.ext h02 h12)
      · rintro ⟨_, a, b, c, rfl⟩; exact ⟨(a, b, c), rfl⟩
    have hU3_card : Nat.card U3 = p ^ 3 := by
      rw [← Nat.card_congr (Equiv.ofBijective toU3 htoU3_bij), Nat.card_prod, Nat.card_prod,
        Nat.card_eq_fintype_card, ZMod.card]; ring
    -- `U3 ∩ Z = ⊥`, so `U3P := U3.map (toPSL 3 (ZMod p))` has order `p^3` and is NON-ABELIAN!
    have hU3_disj_Z : ∀ M ∈ U3, M ∈ Z → M = 1 := by
      rintro _ ⟨a, b, c, rfl⟩ hZ
      obtain ⟨lam, _, hsc⟩ := (mem_center_sl3_iff _).mp hZ
      have h01 : a = 0 := by
        have h := congrFun (congrFun hsc 0) 1
        change a = Matrix.scalar (Fin 3) lam 0 1 at h
        simpa [Matrix.scalar_apply] using h
      have h02 : b = 0 := by
        have h := congrFun (congrFun hsc 0) 2
        change b = Matrix.scalar (Fin 3) lam 0 2 at h
        simpa [Matrix.scalar_apply] using h
      have h12 : c = 0 := by
        have h := congrFun (congrFun hsc 1) 2
        change c = Matrix.scalar (Fin 3) lam 1 2 at h
        simpa [Matrix.scalar_apply] using h
      subst h01; subst h02; subst h12
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mkU]
    let U3P : Subgroup (PSL 3 (ZMod p)) := U3.map (toPSL 3 (ZMod p))
    let fU3 : U3 →* PSL 3 (ZMod p) := (toPSL 3 (ZMod p)).comp U3.subtype
    have hU3_inj : Function.Injective fU3 := by
      intro x y hxy
      have hdiv : (x⁻¹ * y).1 ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
        change toPSL 3 (ZMod p) (x⁻¹ * y).1 = 1
        rw [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv]
        exact inv_mul_eq_one.mpr hxy)
      have h1 := hU3_disj_Z _ (x⁻¹ * y).2 hdiv
      exact inv_mul_eq_one.mp (Subtype.ext h1)
    have hU3P_card : Nat.card U3P = p ^ 3 := by
      have heq : fU3.range = U3P := by
        ext q; simp [fU3, U3P, Subgroup.mem_map]
      rw [← hU3_card, ← heq]
      exact (Nat.card_congr (Equiv.ofBijective fU3.rangeRestrict
        ⟨fun a b h => hU3_inj (congrArg Subtype.val h),
          fU3.rangeRestrict_surjective⟩)).symm
    have hU3P_nab : ¬ IsAbelianGroup U3P := by
      intro hab
      let u1 : U3 := ⟨mkU 1 0 0, 1, 0, 0, rfl⟩
      let u2 : U3 := ⟨mkU 0 0 1, 0, 0, 1, rfl⟩
      have hcommP := congrArg Subtype.val
        (hab ⟨toPSL 3 (ZMod p) u1.1, u1.1, u1.2, rfl⟩ ⟨toPSL 3 (ZMod p) u2.1, u2.1, u2.2, rfl⟩)
      have hcommU : u1 * u2 = u2 * u1 := hU3_inj (by simpa [fU3, map_mul] using hcommP)
      have hcommM : u1.1.1 * u2.1.1 = u2.1.1 * u1.1.1 := congrArg (fun z : U3 => z.1.1) hcommU
      have h02 := congrFun (congrFun hcommM 0) 2
      simp [u1, u2, mkU, Matrix.mul_apply, Fin.sum_univ_three] at h02
    -- `p ^ 4 ∤ Nat.card (PSL 3 (ZMod p))` (since `Nat.card (PSL 3) ∣ Nat.card (SL 3) = p^3 * (p^2-1)*(p^3-1)`).
    have hndvd4 : ¬ (p ^ 4 ∣ Nat.card (PSL 3 (ZMod p))) := by
      intro hd4
      have hdSL : p ^ 4 ∣ p ^ 3 * (p ^ 2 - 1) * (p ^ 3 - 1) := by
        rw [← hSL_card]
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
        exact dvd_trans hd4 ⟨Nat.card Z, hlag⟩
      have hcop1 : Nat.Coprime p (p ^ 2 - 1) := by
        have h1 : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel (one_le_pow₀ hp.one_le)
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have : p ∣ 1 := (Nat.dvd_add_right hd).mp (by rw [h1]; exact dvd_pow_self p (by decide))
        exact hp.not_dvd_one this
      have hcop2 : Nat.Coprime p (p ^ 3 - 1) := by
        have h1 : p ^ 3 - 1 + 1 = p ^ 3 := Nat.sub_add_cancel (one_le_pow₀ hp.one_le)
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have : p ∣ 1 := (Nat.dvd_add_right hd).mp (by rw [h1]; exact dvd_pow_self p (by decide))
        exact hp.not_dvd_one this
      have hrew : p ^ 3 * (p ^ 2 - 1) * (p ^ 3 - 1) = p ^ 3 * ((p ^ 2 - 1) * (p ^ 3 - 1)) := by ring
      rw [hrew, show p ^ 4 = p ^ 3 * p by rw [pow_succ]] at hdSL
      have hp_dvd : p ∣ (p ^ 2 - 1) * (p ^ 3 - 1) :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 3)).mp hdSL
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp (hcop1.mul_right hcop2) hp_dvd
    -- `E` has order `p^k`, and `p^k ∣ Nat.card (PSL 3 (ZMod p))`, so `k ≤ 3`; if `k = 3`, `E` is Sylow `p`,
    -- hence conjugate to `U3P`, contradicting `hU3P_nab`!
    obtain ⟨k, hk⟩ := isElemAbelian_card_eq_prime_pow hp hE
    have hk_le3 : k ≤ 3 := by
      by_contra hgt; push Not at hgt
      have hd4 : p ^ 4 ∣ Nat.card (PSL 3 (ZMod p)) :=
        dvd_trans (Nat.pow_dvd_pow p (by omega)) (hk ▸ Subgroup.card_subgroup_dvd_card E)
      exact hndvd4 hd4
    have hk_ne3 : k ≠ 3 := by
      intro hk3; subst hk3
      have hE_pg : IsPGroup p E := IsPGroup.of_card hk
      have hU_pg : IsPGroup p U3P := IsPGroup.of_card hU3P_card
      have hE_max : ∀ H : Subgroup (PSL 3 (ZMod p)), IsPGroup p H → E ≤ H → H = E := by
        intro H hH hle
        obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hH
        have hm_le3 : m ≤ 3 := by
          by_contra hgt; push Not at hgt
          exact hndvd4 (dvd_trans (Nat.pow_dvd_pow p (by omega)) (hm ▸ Subgroup.card_subgroup_dvd_card H))
        have hge : p ^ 3 ≤ p ^ m := by
          rw [← hk, ← hm]; exact Nat.card_le_card_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
        have hm3 : m = 3 := le_antisymm hm_le3 ((Nat.pow_le_pow_iff_right hp.one_lt).mp hge)
        exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hk, hm, hm3])).symm
      have hU_max : ∀ H : Subgroup (PSL 3 (ZMod p)), IsPGroup p H → U3P ≤ H → H = U3P := by
        intro H hH hle
        obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hH
        have hm_le3 : m ≤ 3 := by
          by_contra hgt; push Not at hgt
          exact hndvd4 (dvd_trans (Nat.pow_dvd_pow p (by omega)) (hm ▸ Subgroup.card_subgroup_dvd_card H))
        have hge : p ^ 3 ≤ p ^ m := by
          rw [← hU3P_card, ← hm]; exact Nat.card_le_card_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
        have hm3 : m = 3 := le_antisymm hm_le3 ((Nat.pow_le_pow_iff_right hp.one_lt).mp hge)
        exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hU3P_card, hm, hm3])).symm
      let sylE : Sylow p (PSL 3 (ZMod p)) :=
        { toSubgroup := E
          isPGroup' := hE_pg
          is_maximal' := fun {H} hH hle => hE_max H hH hle }
      let sylU : Sylow p (PSL 3 (ZMod p)) :=
        { toSubgroup := U3P
          isPGroup' := hU_pg
          is_maximal' := fun {H} hH hle => hU_max H hH hle }
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (PSL 3 (ZMod p)) sylE sylU
      let eEU : E ≃* U3P :=
        (sylE.equivSMul g).trans (MulEquiv.subgroupCongr (congrArg Sylow.toSubgroup hg))
      apply hU3P_nab
      intro x y
      exact eEU.symm.injective (by
        rw [map_mul, map_mul]
        exact Subtype.ext (hE.1 _ (eEU.symm x).2 _ (eEU.symm y).2))
    rw [hk]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  · -- Coprime case `r ≠ p`: direct from `prank_psl3_coprime_le_two`!
    have hrK : (r : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
      exact hrp ((hr.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one).symm
    exact prank_psl3_coprime_le_two r hr hrK E hE

private def herm3 (p : ℕ) {K : Type*} [Field K] (x y : Fin 3 → K) : K :=
  dotProduct (fun i => (x i) ^ p) ((hermitianJ3 K).mulVec y)

private lemma frobenius_sq_of_card_sq {p : ℕ} {K : Type*} [Field K] [Fintype K]
    (hp : Nat.Prime p) (hKcard : Fintype.card K = p ^ 2) (x : K) :
    (x ^ p) ^ p = x := by
  classical
  rw [← pow_mul, ← sq]
  by_cases hx : x = 0
  · subst hx; exact zero_pow (pow_ne_zero 2 hp.ne_zero)
  · have h1 : (Units.mk0 x hx) ^ (p ^ 2 - 1) = 1 := by
      have hcardU : Fintype.card Kˣ = p ^ 2 - 1 := by rw [Fintype.card_units, hKcard]
      rw [← hcardU]; exact pow_card_eq_one
    have h2 : x ^ (p ^ 2 - 1) = 1 := congrArg Units.val h1
    have h3 : p ^ 2 = (p ^ 2 - 1) + 1 := (Nat.sub_add_cancel (by nlinarith [hp.two_le])).symm
    rw [h3, pow_succ, h2, one_mul]

private lemma herm3_conj {p : ℕ} {K : Type*} [Field K] [Fintype K] [CharP K p]
    (hp : Nat.Prime p) (hKcard : Fintype.card K = p ^ 2) (x y : Fin 3 → K) :
    (herm3 p x y) ^ p = herm3 p y x := by
  have : Fact p.Prime := ⟨hp⟩
  have hJ3_symm : (hermitianJ3 K).transpose = hermitianJ3 K := by
    ext i j; simp [hermitianJ3, add_comm]
  have hJ3_frob : (hermitianJ3 K).map (fun x => x ^ p) = hermitianJ3 K := by
    ext i j; simp only [Matrix.map_apply, hermitianJ3]
    split_ifs; exact one_pow p; exact zero_pow hp.ne_zero
  simp only [herm3, dotProduct, Matrix.mulVec, Fin.sum_univ_three, add_pow_char, mul_pow,
    frobenius_sq_of_card_sq hp hKcard]
  have hJ : ∀ i j : Fin 3, (hermitianJ3 K i j) ^ p = hermitianJ3 K i j := fun i j =>
    congrFun (congrFun hJ3_frob i) j
  have hJs : ∀ i j : Fin 3, hermitianJ3 K i j = hermitianJ3 K j i := fun i j =>
    congrFun (congrFun hJ3_symm j) i
  simp only [hJ]
  rw [hJs 0 1, hJs 0 2, hJs 1 2]; ring

private lemma herm3_unit {p : ℕ} {K : Type*} [Field K] [CharP K p] (hp : Nat.Prime p)
    {A : Matrix.SpecialLinearGroup (Fin 3) K} (hU : IsUnitaryJ3 p A) (x y : Fin 3 → K) :
    herm3 p (A.1.mulVec x) (A.1.mulVec y) = herm3 p x y := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob_vec : (fun i => (A.1.mulVec x i) ^ p) =
      (A.1.map (fun t => t ^ p)).mulVec (fun j => (x j) ^ p) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three,
      add_pow_char, mul_pow]
  simp only [herm3]
  rw [hfrob_vec]
  set M := A.1.map (fun t => t ^ p)
  calc M.mulVec (fun j => x j ^ p) ⬝ᵥ (hermitianJ3 K).mulVec (A.1.mulVec y)
      = (hermitianJ3 K).mulVec (A.1.mulVec y) ⬝ᵥ M.mulVec (fun j => x j ^ p) := dotProduct_comm _ _
    _ = Matrix.vecMul ((hermitianJ3 K).mulVec (A.1.mulVec y)) M ⬝ᵥ (fun j => x j ^ p) :=
        Matrix.dotProduct_mulVec _ _ _
    _ = M.transpose.mulVec ((hermitianJ3 K).mulVec (A.1.mulVec y)) ⬝ᵥ (fun j => x j ^ p) := by
        rw [Matrix.mulVec_transpose]
    _ = (fun j => x j ^ p) ⬝ᵥ M.transpose.mulVec ((hermitianJ3 K).mulVec (A.1.mulVec y)) :=
        dotProduct_comm _ _
    _ = (fun j => x j ^ p) ⬝ᵥ (M.transpose * hermitianJ3 K * A.1).mulVec y := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (fun j => x j ^ p) ⬝ᵥ (hermitianJ3 K).mulVec y := by rw [hU]

private lemma herm3_add_r {p : ℕ} {K : Type*} [Field K] (x y z : Fin 3 → K) :
    herm3 p x (y + z) = herm3 p x y + herm3 p x z := by
  simp [herm3, Matrix.mulVec_add, dotProduct_add]

private lemma herm3_smul_r {p : ℕ} {K : Type*} [Field K] (c : K) (x y : Fin 3 → K) :
    herm3 p x (c • y) = c * herm3 p x y := by
  simp [herm3, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma herm3_zero_r {p : ℕ} {K : Type*} [Field K] (x : Fin 3 → K) :
    herm3 p x 0 = 0 := by
  simp [herm3]

private lemma herm3_add_l {p : ℕ} {K : Type*} [Field K] [Fintype K] [CharP K p]
    (hp : Nat.Prime p) (hKcard : Fintype.card K = p ^ 2) (x y z : Fin 3 → K) :
    herm3 p (x + y) z = herm3 p x z + herm3 p y z := by
  have : Fact p.Prime := ⟨hp⟩
  have : (herm3 p (x + y) z) ^ p = (herm3 p x z + herm3 p y z) ^ p := by
    rw [herm3_conj hp hKcard, herm3_add_r, ← herm3_conj hp hKcard x z,
      ← herm3_conj hp hKcard y z, add_pow_char]
  have h1 := congrArg (· ^ p) this
  simpa [frobenius_sq_of_card_sq hp hKcard] using h1

private lemma herm3_smul_l {p : ℕ} {K : Type*} [Field K] (c : K) (x y : Fin 3 → K) :
    herm3 p (c • x) y = c ^ p * herm3 p x y := by
  simp only [herm3, Pi.smul_apply, smul_eq_mul, mul_pow, dotProduct]
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

private lemma herm3_nondeg {p : ℕ} {K : Type*} [Field K] (x : Fin 3 → K) (hx : x ≠ 0) :
    ∃ y : Fin 3 → K, herm3 p x y ≠ 0 := by
  have hJ3_mul_J3 : hermitianJ3 K * hermitianJ3 K = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermitianJ3, Matrix.mul_apply, Fin.sum_univ_three]
  have hex_i : ∃ i : Fin 3, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i, hi⟩ := hex_i
  refine ⟨(hermitianJ3 K).mulVec (Pi.single i 1), ?_⟩
  simp only [herm3, Matrix.mulVec_mulVec, hJ3_mul_J3, Matrix.one_mulVec, dotProduct]
  have hsum : (∑ j : Fin 3, x j ^ p * Pi.single (M := fun _ => K) i (1 : K) j) = x i ^ p := by
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji]) (by simp)]
    simp
  rw [hsum]; exact pow_ne_zero p hi

private lemma char_powp_eq_one {p : ℕ} {K : Type*} [Field K] [CharP K p] (hp : Nat.Prime p)
    (c : K) (hc : c ^ p = 1) : c = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub : (c - 1) ^ p = 0 := by
    have := sub_pow_char c (1 : K)
    rw [one_pow, hc, sub_self] at this
    exact this
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

private lemma card_frob_lin_le {p : ℕ} {K : Type*} [Field K] (hp : Nat.Prime p)
    (α : K) (S : Finset K) (hS : ∀ x ∈ S, x ^ p = α * x) : S.card ≤ p := by
  classical
  let poly : Polynomial K := Polynomial.X ^ p - Polynomial.C α * Polynomial.X
  have hdeg : poly.natDegree ≤ p := by
    have h1 : (Polynomial.X ^ p : Polynomial K).natDegree = p := Polynomial.natDegree_X_pow p
    have h2 : (Polynomial.C α * Polynomial.X : Polynomial K).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X])
    have h3 : poly.natDegree ≤ max p 1 := le_trans (Polynomial.natDegree_sub_le _ _) (by
      rw [h1]; exact max_le_max_left p h2)
    have := hp.two_le; omega
  have hne0 : poly ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : Polynomial K => f.coeff p) h0
    have hp_gt1 : 1 < p := hp.one_lt
    simp [poly, Polynomial.coeff_X_pow, Polynomial.coeff_X, hp_gt1.ne] at hcoeff
  have hsub : S.val ⊆ poly.roots := by
    intro x hx
    rw [Polynomial.mem_roots hne0, Polynomial.IsRoot.def]
    simp [poly, hS x hx]
  calc S.card = Multiset.card S.val := rfl
    _ ≤ Multiset.card poly.roots :=
        Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)
    _ ≤ poly.natDegree := Polynomial.card_roots' poly
    _ ≤ p := hdeg

private lemma psu3_isotropic_card_le {p : ℕ} {K : Type} [Field K] [Fintype K] [CharP K p]
    (hp : Nat.Prime p) (hp_odd : Odd p) (hKcard : Fintype.card K = p ^ 2) (h2K : (2 : K) ≠ 0)
    {P : Type} [Group P] [Fintype P]
    (matOf : P → Matrix.SpecialLinearGroup (Fin 3) K)
    (hP_unit : ∀ u, IsUnitaryJ3 p (matOf u))
    (hP_comm : ∀ u v, (matOf u).1 * (matOf v).1 = (matOf v).1 * (matOf u).1)
    (hP_powp : ∀ u, (matOf u).1 ^ p = 1)
    (hmatOf_inj : Function.Injective (fun u => (matOf u).1))
    (v : Fin 3 → K) (hv_ne0 : v ≠ 0) (hv_fix : ∀ u, (matOf u).1.mulVec v = v)
    (hv_iso : herm3 p v v = 0) :
    Fintype.card P ≤ p ^ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let vLin : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun x => herm3 p v x
      map_add' := herm3_add_r v
      map_smul' := fun c x => by simp [herm3_smul_r] }
  let vPerp : Submodule K (Fin 3 → K) := LinearMap.ker vLin
  have hvLin_surj : Function.Surjective vLin := by
    obtain ⟨y, hy⟩ := herm3_nondeg (p := p) v hv_ne0
    intro t; refine ⟨(t * (herm3 p v y)⁻¹) • y, ?_⟩
    change herm3 p v ((t * (herm3 p v y)⁻¹) • y) = t
    rw [herm3_smul_r]; field_simp [hy]
  have hvPerp_dim : Module.finrank K vPerp = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker vLin
    have hrg : LinearMap.range vLin = ⊤ := LinearMap.range_eq_top.mpr hvLin_surj
    rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun K] at hrk
    change 1 + Module.finrank K vPerp = 3 at hrk
    omega
  -- Complete `v` to a hyperbolic basis `(v, w0, uvec)`.
  obtain ⟨u0, hu0⟩ := herm3_nondeg (p := p) v hv_ne0
  let u1 : Fin 3 → K := (herm3 p v u0)⁻¹ • u0
  have hvu1 : herm3 p v u1 = 1 := by simp [u1, herm3_smul_r, inv_mul_cancel₀ hu0]
  let d : K := herm3 p u1 u1
  have hd_frob : d ^ p = d := herm3_conj hp hKcard u1 u1
  let c0 : K := -(d / 2)
  let uvec : Fin 3 → K := u1 + c0 • v
  have hvu : herm3 p v uvec = 1 := by
    change herm3 p v (u1 + c0 • v) = 1
    rw [herm3_add_r, hvu1, herm3_smul_r, hv_iso, mul_zero, add_zero]
  have huv : herm3 p uvec v = 1 := by
    have := herm3_conj hp hKcard v uvec; rw [hvu, one_pow] at this; exact this.symm
  have huu : herm3 p uvec uvec = 0 := by
    have hc0_frob : c0 ^ p = c0 := by
      have h2p : (2 : K) ^ p = 2 := by
        have h2eq : (2 : K) = (1 : K) + 1 := by ring
        rw [h2eq, add_pow_char, one_pow]
      have hneg1 : (-1 : K) ^ p = -1 := Odd.neg_one_pow hp_odd
      change (-(d / 2)) ^ p = -(d / 2)
      rw [show -(d / 2) = (-1) * (d / 2) by ring, mul_pow, hneg1, div_pow, hd_frob, h2p]
    have hu1v : herm3 p u1 v = 1 := by
      have := herm3_conj hp hKcard v u1; rw [hvu1, one_pow] at this; exact this.symm
    change herm3 p (u1 + c0 • v) (u1 + c0 • v) = 0
    rw [herm3_add_l hp hKcard, herm3_add_r, herm3_add_r,
      herm3_smul_r c0 u1 v, herm3_smul_l c0 v u1, herm3_smul_l c0 v (c0 • v),
      herm3_smul_r c0 v v, hu1v, hvu1, hv_iso, hc0_frob]
    change d + -(d / 2) * 1 + (-(d / 2) * 1 + -(d / 2) * (-(d / 2) * 0)) = 0
    field_simp [h2K]; ring
  let uLin : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun x => herm3 p uvec x
      map_add' := herm3_add_r uvec
      map_smul' := fun c x => by simp [herm3_smul_r] }
  let vuLin : vPerp →ₗ[K] K := uLin.comp vPerp.subtype
  have hker_dim : 1 ≤ Module.finrank K (LinearMap.ker vuLin) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker vuLin
    have hrg : Module.finrank K (LinearMap.range vuLin) ≤ 1 := by
      calc Module.finrank K (LinearMap.range vuLin) ≤ Module.finrank K K := Submodule.finrank_le _
        _ = 1 := Module.finrank_self K
    rw [hvPerp_dim] at hrk; omega
  obtain ⟨⟨w0, hw0_v⟩, hw0_u, hw0_ne0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker vuLin) (by
      intro hbot; rw [hbot, finrank_bot] at hker_dim; omega)
  have hw0_ne : w0 ≠ 0 := fun h => hw0_ne0 (Subtype.ext h)
  have hvw0 : herm3 p v w0 = 0 := hw0_v
  have huw0 : herm3 p uvec w0 = 0 := hw0_u
  have hw0v : herm3 p w0 v = 0 := by
    have := herm3_conj hp hKcard v w0; rw [hvw0, zero_pow hp.ne_zero] at this; exact this.symm
  have hw0u : herm3 p w0 uvec = 0 := by
    have := herm3_conj hp hKcard uvec w0; rw [huw0, zero_pow hp.ne_zero] at this; exact this.symm
  have hli : LinearIndependent K ![v, w0, uvec] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v + c 1 • w0 + c 2 • uvec = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      have := congrArg (herm3 p v ·) hsum
      simp [herm3_add_r, herm3_smul_r, herm3_zero_r, hv_iso, hvw0, hvu] at this
      exact this
    have hc0 : c 0 = 0 := by
      have := congrArg (herm3 p uvec ·) hsum
      simp [herm3_add_r, herm3_smul_r, herm3_zero_r, huv, huw0, huu] at this
      exact this
    have hc1 : c 1 = 0 := by
      rw [hc0, hc2, zero_smul, zero_smul, zero_add, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hw0_ne
    intro i; fin_cases i <;> simp [hc0, hc1, hc2]
  let b : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb_coe : ∀ k : Fin 3, b k = ![v, w0, uvec] k := fun k => by simp [b]
  set s : K := herm3 p w0 w0
  have hs_ne0 : s ≠ 0 := by
    intro hs0
    obtain ⟨y, hy⟩ := herm3_nondeg (p := p) w0 hw0_ne
    have hwy : herm3 p w0 y = 0 := by
      rw [← b.sum_repr y]
      simp only [Fin.sum_univ_three, hb_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, herm3_add_r, herm3_smul_r]
      rw [hw0v, hw0u, show herm3 p w0 w0 = 0 from hs0]; ring
    exact hy hwy
  have hupper : ∀ g : P,
      ∃ a b' c : K,
        (matOf g).1.mulVec w0 = a • v + w0 ∧
        (matOf g).1.mulVec uvec = b' • v + c • w0 + uvec ∧
        a ^ p + s * c = 0 ∧
        b' ^ p + b' + s * c ^ p * c = 0 := by
    intro g
    set dw := b.repr ((matOf g).1.mulVec w0)
    set du := b.repr ((matOf g).1.mulVec uvec)
    have hgw_exp : (matOf g).1.mulVec w0 = dw 0 • v + dw 1 • w0 + dw 2 • uvec := by
      have := (b.sum_repr ((matOf g).1.mulVec w0)).symm
      simp only [Fin.sum_univ_three, hb_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
      exact this
    have hgu_exp : (matOf g).1.mulVec uvec = du 0 • v + du 1 • w0 + du 2 • uvec := by
      have := (b.sum_repr ((matOf g).1.mulVec uvec)).symm
      simp only [Fin.sum_univ_three, hb_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
      exact this
    have hdw2 : dw 2 = 0 := by
      have h1 : herm3 p v ((matOf g).1.mulVec w0) = 0 := by
        rw [← hv_fix g, herm3_unit hp (hP_unit g) v w0, hvw0]
      rw [hgw_exp] at h1
      simp [herm3_add_r, herm3_smul_r, hv_iso, hvw0, hvu] at h1
      exact h1
    have hdu2 : du 2 = 1 := by
      have h1 : herm3 p v ((matOf g).1.mulVec uvec) = 1 := by
        rw [← hv_fix g, herm3_unit hp (hP_unit g) v uvec, hvu]
      rw [hgu_exp] at h1
      simp [herm3_add_r, herm3_smul_r, hv_iso, hvw0, hvu] at h1
      exact h1
    have hdw1 : dw 1 = 1 := by
      have hpow_w : ∀ t : ℕ, ∃ α : K, ((matOf g).1 ^ t).mulVec w0 = α • v + (dw 1 ^ t) • w0 := by
        intro t
        induction t with
        | zero => exact ⟨0, by simp⟩
        | succ m ih =>
          obtain ⟨α, ihm⟩ := ih
          refine ⟨α + dw 1 ^ m * dw 0, ?_⟩
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hv_fix g, hgw_exp, hdw2, zero_smul, add_zero, smul_add,
            smul_smul, smul_smul, pow_succ]
          ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      obtain ⟨α, hα⟩ := hpow_w p
      rw [hP_powp g, Matrix.one_mulVec] at hα
      have hdiff : (-α) • v + (1 - dw 1 ^ p) • w0 + (0 : K) • uvec = 0 := by
        ext t
        have ht := congrFun hα t
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at ht ⊢
        linear_combination ht
      have hcoeff := Fintype.linearIndependent_iff.mp hli ![-α, 1 - dw 1 ^ p, 0]
        (by simpa [Fin.sum_univ_three, add_assoc] using hdiff) 1
      exact char_powp_eq_one hp (dw 1) (sub_eq_zero.mp hcoeff).symm
    rw [hdw1, hdw2, one_smul, zero_smul, add_zero] at hgw_exp
    rw [hdu2, one_smul] at hgu_exp
    have hwu : herm3 p ((matOf g).1.mulVec w0) ((matOf g).1.mulVec uvec) = 0 := by
      rw [herm3_unit hp (hP_unit g) w0 uvec, hw0u]
    rw [hgw_exp, hgu_exp] at hwu
    have heq1 : dw 0 ^ p + s * du 1 = 0 := by
      simp only [herm3_add_l hp hKcard, herm3_add_r, herm3_smul_l, herm3_smul_r,
        hv_iso, hvw0, hvu, hw0v, hw0u, show herm3 p w0 w0 = s from rfl] at hwu
      linear_combination hwu
    have huu' : herm3 p ((matOf g).1.mulVec uvec) ((matOf g).1.mulVec uvec) = 0 := by
      rw [herm3_unit hp (hP_unit g) uvec uvec, huu]
    rw [hgu_exp] at huu'
    have heq2 : du 0 ^ p + du 0 + s * du 1 ^ p * du 1 = 0 := by
      simp only [herm3_add_l hp hKcard, herm3_add_r, herm3_smul_l, herm3_smul_r,
        hv_iso, hvw0, hvu, hw0v, hw0u, huv, huw0, huu, show herm3 p w0 w0 = s from rfl] at huu'
      linear_combination huu'
    exact ⟨dw 0, du 0, du 1, hgw_exp, hgu_exp, heq1, heq2⟩
  let aP : P → K := fun g => Classical.choose (hupper g)
  let bP : P → K := fun g => Classical.choose (Classical.choose_spec (hupper g))
  let cP : P → K := fun g => Classical.choose (Classical.choose_spec (Classical.choose_spec (hupper g)))
  have hspec : ∀ g : P,
      (matOf g).1.mulVec w0 = aP g • v + w0 ∧
      (matOf g).1.mulVec uvec = bP g • v + cP g • w0 + uvec ∧
      aP g ^ p + s * cP g = 0 ∧
      bP g ^ p + bP g + s * cP g ^ p * cP g = 0 :=
    fun g => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hupper g)))
  have hcomm_ac : ∀ g1 g2 : P, aP g1 * aP g2 ^ p = aP g2 * aP g1 ^ p := by
    intro g1 g2
    have heq := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M.mulVec uvec) (hP_comm g1 g2)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at heq
    have hLHS : (matOf g1).1.mulVec ((matOf g2).1.mulVec uvec) =
        (bP g2 + cP g2 * aP g1 + bP g1) • v + (cP g2 + cP g1) • w0 + uvec := by
      rw [(hspec g2).2.1, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hv_fix g1, (hspec g1).1, (hspec g1).2.1, smul_add, smul_smul]
      ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hRHS : (matOf g2).1.mulVec ((matOf g1).1.mulVec uvec) =
        (bP g1 + cP g1 * aP g2 + bP g2) • v + (cP g1 + cP g2) • w0 + uvec := by
      rw [(hspec g1).2.1, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hv_fix g2, (hspec g2).1, (hspec g2).2.1, smul_add, smul_smul]
      ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hLHS, hRHS] at heq
    have hv_eq := congrArg (herm3 p uvec ·) heq
    simp only [herm3_add_r, herm3_smul_r, huv, huw0, huu] at hv_eq
    have hac : aP g1 * cP g2 = aP g2 * cP g1 := by linear_combination hv_eq
    have hs1 := (hspec g1).2.2.1
    have hs2 := (hspec g2).2.2.1
    linear_combination -s * hac + aP g1 * hs2 - aP g2 * hs1
  have him_le : (Finset.univ.image aP).card ≤ p := by
    by_cases hall0 : ∀ g : P, aP g = 0
    · calc (Finset.univ.image aP).card ≤ ({(0 : K)} : Finset K).card :=
          Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩; simp [hall0 g])
        _ = 1 := rfl
        _ ≤ p := hp.one_le
    · push Not at hall0
      obtain ⟨g0, hg0⟩ := hall0
      let S := (Finset.univ.image aP).image (fun x => x / aP g0)
      have hS_le : S.card ≤ p := card_frob_lin_le hp 1 S (by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
        rw [one_mul, div_pow, div_eq_div_iff (pow_ne_zero p hg0) hg0, mul_comm (aP g ^ p)]
        exact (hcomm_ac g g0).symm)
      have hinj_div : Function.Injective (fun x : K => x / aP g0) :=
        fun x y h => by
          rw [div_eq_div_iff hg0 hg0] at h
          exact mul_right_cancel₀ hg0 h
      rwa [Finset.card_image_of_injective _ hinj_div] at hS_le
  have hfib_le : ∀ α : K, (Finset.univ.filter (fun g : P => aP g = α)).card ≤ p := by
    intro α
    by_cases hne : (Finset.univ.filter (fun g : P => aP g = α)).Nonempty
    · obtain ⟨g0, hg0_mem⟩ := hne
      have hg0_a : aP g0 = α := (Finset.mem_filter.mp hg0_mem).2
      let F := Finset.univ.filter (fun g : P => aP g = α)
      let D := F.image (fun g => bP g - bP g0)
      have hD_le : D.card ≤ p := card_frob_lin_le hp (-1) D (by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
        have hga : aP g = aP g0 := (Finset.mem_filter.mp hg).2.trans hg0_a.symm
        have hgc : cP g = cP g0 := by
          have h1 := (hspec g).2.2.1; have h2 := (hspec g0).2.2.1
          rw [hga] at h1
          have : s * (cP g - cP g0) = 0 := by linear_combination h1 - h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs_ne0)
        have hb1 := (hspec g).2.2.2; have hb2 := (hspec g0).2.2.2
        rw [hgc] at hb1
        have hsub : bP g ^ p - bP g0 ^ p + (bP g - bP g0) = 0 := by linear_combination hb1 - hb2
        rw [sub_pow_char]; linear_combination hsub)
      have hinj_b : Set.InjOn (fun g : P => bP g - bP g0) F := by
        intro g1 hg1 g2 hg2 h12
        have ha12 : aP g1 = aP g2 := (Finset.mem_filter.mp hg1).2.trans (Finset.mem_filter.mp hg2).2.symm
        have hc12 : cP g1 = cP g2 := by
          have h1 := (hspec g1).2.2.1; have h2 := (hspec g2).2.2.1
          rw [ha12] at h1
          have : s * (cP g1 - cP g2) = 0 := by linear_combination h1 - h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs_ne0)
        have hb12 : bP g1 = bP g2 := by linear_combination h12
        apply hmatOf_inj
        apply Matrix.toLin'.injective
        apply b.ext; intro j
        rw [hb_coe]
        fin_cases j
        · change (matOf g1).1.mulVec v = (matOf g2).1.mulVec v; rw [hv_fix g1, hv_fix g2]
        · change (matOf g1).1.mulVec w0 = (matOf g2).1.mulVec w0; rw [(hspec g1).1, (hspec g2).1, ha12]
        · change (matOf g1).1.mulVec uvec = (matOf g2).1.mulVec uvec; rw [(hspec g1).2.1, (hspec g2).2.1, hb12, hc12]
      rwa [Finset.card_image_of_injOn hinj_b] at hD_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc Fintype.card P
      = ∑ α ∈ Finset.univ.image aP, (Finset.univ.filter (fun g : P => aP g = α)).card := by
        change (Finset.univ : Finset P).card = _
        rw [← Finset.card_biUnion]
        · congr 1; ext g; simp
        · intro α₁ _ α₂ _ hne
          exact Finset.disjoint_filter.mpr (fun g _ h1 h2 => hne (h1.symm.trans h2))
    _ ≤ ∑ _α ∈ Finset.univ.image aP, p := Finset.sum_le_sum (fun α _ => hfib_le α)
    _ = (Finset.univ.image aP).card * p := by simp
    _ ≤ p * p := Nat.mul_le_mul_right p him_le
    _ = p ^ 2 := (sq p).symm

private lemma psu3_nonisotropic_card_le {p : ℕ} {K : Type} [Field K] [Fintype K] [CharP K p]
    (hp : Nat.Prime p) (hKcard : Fintype.card K = p ^ 2)
    {P : Type} [Group P] [Fintype P] (hP_pg : IsPGroup p P)
    (matOf : P → Matrix.SpecialLinearGroup (Fin 3) K)
    (hmatOf_one : matOf 1 = 1)
    (hmatOf_mul : ∀ u1 u2, (matOf (u1 * u2)).1 = (matOf u1).1 * (matOf u2).1)
    (hP_unit : ∀ u, IsUnitaryJ3 p (matOf u))
    (hP_powp : ∀ u, (matOf u).1 ^ p = 1)
    (hmatOf_inj : Function.Injective (fun u => (matOf u).1))
    (v : Fin 3 → K) (hv_ne0 : v ≠ 0) (hv_fix : ∀ u, (matOf u).1.mulVec v = v)
    (hv_iso : herm3 p v v ≠ 0) :
    Fintype.card P ≤ p ^ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let vLin : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun x => herm3 p v x
      map_add' := herm3_add_r v
      map_smul' := fun c x => by simp [herm3_smul_r] }
  let vPerp : Submodule K (Fin 3 → K) := LinearMap.ker vLin
  have hvLin_surj : Function.Surjective vLin := by
    obtain ⟨y, hy⟩ := herm3_nondeg (p := p) v hv_ne0
    intro t; refine ⟨(t * (herm3 p v y)⁻¹) • y, ?_⟩
    change herm3 p v ((t * (herm3 p v y)⁻¹) • y) = t
    rw [herm3_smul_r]; field_simp [hy]
  have hvPerp_dim : Module.finrank K vPerp = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker vLin
    have hrg : LinearMap.range vLin = ⊤ := LinearMap.range_eq_top.mpr hvLin_surj
    rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun K] at hrk
    change 1 + Module.finrank K vPerp = 3 at hrk
    omega
  have hvPerp_inv : ∀ (u : P) (x : Fin 3 → K), x ∈ vPerp → (matOf u).1.mulVec x ∈ vPerp := by
    intro u x hx
    change herm3 p v ((matOf u).1.mulVec x) = 0
    rw [← hv_fix u, herm3_unit hp (hP_unit u) v x]; exact hx
  have hex_w : ∃ w : vPerp, w ≠ 0 ∧ ∀ u : P, (matOf u).1.mulVec w.1 = w.1 := by
    let W0 := { w : vPerp // w ≠ 0 }
    let _actW0 : MulAction P W0 :=
      { smul := fun u w => ⟨⟨(matOf u).1.mulVec w.1.1, hvPerp_inv u w.1.1 w.1.2⟩, fun h0 => w.2 (by
          have hinv : (matOf u)⁻¹.1 * (matOf u).1 = 1 := by
            change (matOf u).1.adjugate * (matOf u).1 = 1
            rw [Matrix.adjugate_mul, (matOf u).2, one_smul]
          have h0' : (matOf u).1.mulVec w.1.1 = 0 := congrArg Subtype.val h0
          have := congrArg ((matOf u)⁻¹.1.mulVec ·) h0'
          rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact Subtype.ext this)⟩
        one_smul := fun w => Subtype.ext (Subtype.ext (by
          change (matOf 1).1.mulVec w.1.1 = w.1.1
          rw [hmatOf_one]; exact Matrix.one_mulVec w.1.1))
        mul_smul := fun u1 u2 w => Subtype.ext (Subtype.ext (by
          change (matOf (u1 * u2)).1.mulVec w.1.1 = (matOf u1).1.mulVec ((matOf u2).1.mulVec w.1.1)
          rw [hmatOf_mul]; exact (Matrix.mulVec_mulVec _ _ _).symm)) }
    have hcard_W0 : Fintype.card W0 = p ^ 4 - 1 := by
      have htot : Fintype.card vPerp = p ^ 4 := by
        let bW : Module.Basis (Fin 2) K vPerp := (Module.finBasis K vPerp).reindex (finCongr hvPerp_dim)
        rw [Fintype.card_congr bW.equivFun.toEquiv, Fintype.card_fun, hKcard, Fintype.card_fin]; ring
      have h1 : Fintype.card { w : vPerp // w = 0 } = 1 := Fintype.card_unique
      have hsub : Fintype.card W0 = Fintype.card vPerp - Fintype.card { w : vPerp // w = 0 } :=
        Fintype.card_subtype_compl (fun w : vPerp => w = 0)
      rw [hsub, htot, h1]
    have hnot_dvd : ¬ (p ∣ Fintype.card W0) := by
      rw [hcard_W0]; intro hd
      have h1 : p ^ 4 - 1 + 1 = p ^ 4 := Nat.sub_add_cancel (one_le_pow₀ hp.one_le)
      have : p ∣ 1 := (Nat.dvd_add_right hd).mp (by rw [h1]; exact dvd_pow_self p (by decide))
      exact hp.not_dvd_one this
    have hmod := hP_pg.card_modEq_card_fixedPoints W0
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmod
    have hfix_ne0 : Fintype.card (MulAction.fixedPoints P W0) ≠ 0 := by
      intro h0; rw [h0] at hmod; exact hnot_dvd (Nat.dvd_of_mod_eq_zero hmod)
    have : Nonempty (MulAction.fixedPoints P W0) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hfix_ne0)
    obtain ⟨⟨w, hw_ne0⟩, hw_fix⟩ := Classical.arbitrary (MulAction.fixedPoints P W0)
    exact ⟨w, hw_ne0, fun u => congrArg (fun z : W0 => z.1.1) (hw_fix u)⟩
  obtain ⟨⟨w, hw_vPerp⟩, hw_ne0, hw_fix⟩ := hex_w
  dsimp only at hw_fix
  have hw_ne : w ≠ 0 := fun h => hw_ne0 (Subtype.ext h)
  have hvw : herm3 p v w = 0 := hw_vPerp
  have hex_u : ∃ uvec ∈ vPerp, ∀ c : K, uvec ≠ c • w := by
    let bW : Module.Basis (Fin 2) K vPerp := (Module.finBasis K vPerp).reindex (finCongr hvPerp_dim)
    by_contra hall; push Not at hall
    obtain ⟨c0, hc0⟩ := hall (bW 0).1 (bW 0).2
    obtain ⟨c1, hc1⟩ := hall (bW 1).1 (bW 1).2
    have h01 : c1 • (bW 0).1 - c0 • (bW 1).1 = 0 := by
      rw [hc0, hc1, smul_smul, smul_smul, mul_comm c1 c0, sub_self]
    have h01' : c1 • bW 0 + (-c0) • bW 1 = 0 := Subtype.ext (by
      change c1 • (bW 0).1 + (-c0) • (bW 1).1 = 0
      rw [neg_smul, ← sub_eq_add_neg]; exact h01)
    have hli := Fintype.linearIndependent_iff.mp bW.linearIndependent ![c1, -c0] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact h01')
    have hc1_0 : c1 = 0 := hli 0
    have hc0_0 : c0 = 0 := neg_eq_zero.mp (hli 1)
    rw [hc0_0, zero_smul] at hc0
    exact bW.ne_zero 0 (Subtype.ext hc0)
  obtain ⟨uvec, hu_vPerp, hu_not_w⟩ := hex_u
  have hli : LinearIndependent K ![v, w, uvec] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v + c 1 • w + c 2 • uvec = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc0 : c 0 = 0 := by
      have := congrArg (herm3 p v ·) hsum
      simp [herm3_add_r, herm3_smul_r, herm3_zero_r, hvw, show herm3 p v uvec = 0 from hu_vPerp] at this
      exact this.resolve_right hv_iso
    rw [hc0, zero_smul, zero_add] at hsum
    have hc2 : c 2 = 0 := by
      by_contra hne
      apply hu_not_w (-(c 2)⁻¹ * c 1)
      have h1 : c 2 • uvec = (-c 1) • w := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
      have := congrArg ((c 2)⁻¹ • ·) h1
      rw [inv_smul_smul₀ hne, smul_smul] at this
      simpa [neg_mul] using this
    have hc1 : c 1 = 0 := by
      rw [hc2, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hw_ne
    intro i; fin_cases i <;> simp [hc0, hc1, hc2]
  let b : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb_coe : ∀ k : Fin 3, b k = ![v, w, uvec] k := fun k => by simp [b]
  have hact_u : ∀ g : P, ∃ α : K, (matOf g).1.mulVec uvec = α • w + uvec := by
    intro g
    set du := b.repr ((matOf g).1.mulVec uvec)
    have hgu : (matOf g).1.mulVec uvec = du 0 • v + du 1 • w + du 2 • uvec := by
      have := (b.sum_repr ((matOf g).1.mulVec uvec)).symm
      simp only [Fin.sum_univ_three, hb_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
      exact this
    have hdu0 : du 0 = 0 := by
      have h1 : herm3 p v ((matOf g).1.mulVec uvec) = 0 := hvPerp_inv g uvec hu_vPerp
      rw [hgu] at h1
      simp [herm3_add_r, herm3_smul_r, hvw, show herm3 p v uvec = 0 from hu_vPerp] at h1
      exact h1.resolve_right hv_iso
    have hdu2 : du 2 = 1 := by
      have hpow_u : ∀ t : ℕ, ∃ β : K, ((matOf g).1 ^ t).mulVec uvec = β • w + (du 2 ^ t) • uvec := by
        intro t; induction t with
        | zero => exact ⟨0, by simp⟩
        | succ m ih =>
          obtain ⟨β, ihm⟩ := ih
          refine ⟨β + du 2 ^ m * du 1, ?_⟩
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hw_fix g, hgu, hdu0, zero_smul, zero_add, smul_add, smul_smul,
            smul_smul, pow_succ]
          ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      obtain ⟨β, hβ⟩ := hpow_u p
      rw [hP_powp g, Matrix.one_mulVec] at hβ
      have hdiff : (0 : K) • v + (-β) • w + (1 - du 2 ^ p) • uvec = 0 := by
        ext t
        have ht := congrFun hβ t
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at ht ⊢
        linear_combination ht
      have hcoeff := Fintype.linearIndependent_iff.mp hli ![0, -β, 1 - du 2 ^ p]
        (by simpa [Fin.sum_univ_three, add_assoc] using hdiff) 2
      exact char_powp_eq_one hp (du 2) (sub_eq_zero.mp hcoeff).symm
    rw [hdu0, hdu2, zero_smul, zero_add, one_smul] at hgu
    exact ⟨du 1, hgu⟩
  let αP : P → K := fun g => Classical.choose (hact_u g)
  have hαP : ∀ g : P, (matOf g).1.mulVec uvec = αP g • w + uvec := fun g => Classical.choose_spec (hact_u g)
  have hαP_inj : Function.Injective αP := by
    intro g1 g2 h12
    apply hmatOf_inj; apply Matrix.toLin'.injective; apply b.ext; intro j
    rw [hb_coe]
    fin_cases j
    · change (matOf g1).1.mulVec v = (matOf g2).1.mulVec v; rw [hv_fix g1, hv_fix g2]
    · change (matOf g1).1.mulVec w = (matOf g2).1.mulVec w; rw [hw_fix g1, hw_fix g2]
    · change (matOf g1).1.mulVec uvec = (matOf g2).1.mulVec uvec; rw [hαP g1, hαP g2, h12]
  have hα_le_p : (Finset.univ.image αP).card ≤ p := by
    by_cases hww : herm3 p w w = 0
    · have hwu_ne0 : herm3 p w uvec ≠ 0 := by
        intro h0
        obtain ⟨y, hy⟩ := herm3_nondeg (p := p) w hw_ne
        have hwy : herm3 p w y = 0 := by
          rw [← b.sum_repr y]
          simp only [Fin.sum_univ_three, hb_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, herm3_add_r, herm3_smul_r]
          have hwv : herm3 p w v = 0 := by
            have := herm3_conj hp hKcard v w; rw [hvw, zero_pow hp.ne_zero] at this; exact this.symm
          rw [hwv, hww, h0]; ring
        exact hy hwy
      have huw_ne0 : herm3 p uvec w ≠ 0 := by
        intro h0; have := herm3_conj hp hKcard uvec w; rw [h0, zero_pow hp.ne_zero] at this; exact hwu_ne0 this.symm
      let S := (Finset.univ.image αP).image (fun x => x * herm3 p uvec w)
      have hS_le : S.card ≤ p := card_frob_lin_le hp (-1) S (by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
        have huu' : herm3 p ((matOf g).1.mulVec uvec) ((matOf g).1.mulVec uvec) = herm3 p uvec uvec :=
          herm3_unit hp (hP_unit g) uvec uvec
        rw [hαP g] at huu'
        simp only [herm3_add_l hp hKcard, herm3_add_r, herm3_smul_l, herm3_smul_r, hww] at huu'
        have h1 : αP g ^ p * herm3 p w uvec + αP g * herm3 p uvec w = 0 := by linear_combination huu'
        have hconj := herm3_conj hp hKcard uvec w
        rw [mul_pow, hconj]; linear_combination h1)
      have hinj : Function.Injective (fun x : K => x * herm3 p uvec w) :=
        fun x y h => mul_right_cancel₀ huw_ne0 h
      rwa [Finset.card_image_of_injective _ hinj] at hS_le
    · have hall0 : ∀ g : P, αP g = 0 := by
        intro g
        have h1 : herm3 p w ((matOf g).1.mulVec uvec) = herm3 p w uvec := by
          calc herm3 p w ((matOf g).1.mulVec uvec)
              = herm3 p ((matOf g).1.mulVec w) ((matOf g).1.mulVec uvec) := by rw [hw_fix g]
            _ = herm3 p w uvec := herm3_unit hp (hP_unit g) w uvec
        rw [hαP g, herm3_add_r, herm3_smul_r] at h1
        have h2 : αP g * herm3 p w w = 0 := by linear_combination h1
        exact (mul_eq_zero.mp h2).resolve_right hww
      calc (Finset.univ.image αP).card ≤ ({(0 : K)} : Finset K).card :=
            Finset.card_le_card (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩; simp [hall0 g])
        _ = 1 := rfl
        _ ≤ p := hp.one_le
  change (Finset.univ : Finset P).card ≤ p ^ 2
  rw [← Finset.card_image_of_injective Finset.univ hαP_inj]
  calc (Finset.univ.image αP).card ≤ p := hα_le_p
    _ ≤ p ^ 2 := by nlinarith [hp.two_le]

/-- **Unconditional `m(PSU_3(𝔽_p)) ≤ 2` (`p` odd, `|K| = p²`)** (Theorem 1.6(3a) & Palomar Flagship 4). -/
theorem prank_psu3_le_two (p r : ℕ) (K : Type) [Field K] [Fintype K]
    (hp : Nat.Prime p) (hp_odd : Odd p) (hKcard : Fintype.card K = p ^ 2) (hr : Nat.Prime r)
    (E : Subgroup (PSL 3 K))
    (hE_unit : ∀ x ∈ E, ∃ A : Matrix.SpecialLinearGroup (Fin 3) K,
      toPSL 3 K A = x ∧ IsUnitaryJ3 p A)
    (hE : IsElemAbelian r E) :
    Nat.card E ≤ r ^ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  -- Deduce `CharP K p` from `Fintype.card K = p ^ 2`!
  have hchar : CharP K p := by
    have hch_ne0 : ringChar K ≠ 0 := CharP.ringChar_ne_zero_of_finite K
    have hch_prime : Nat.Prime (ringChar K) :=
      (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hch_ne0
    have hdvd : ringChar K ∣ p ^ 2 := by
      rw [← hKcard]
      have hadd := addOrderOf_dvd_card (x := (1 : K))
      have hord1 : addOrderOf (1 : K) = ringChar K := by
        rw [addOrderOf_eq_iff (Nat.pos_of_ne_zero hch_ne0)]
        refine ⟨by simp, fun m hm_lt hm_pos hm0 => ?_⟩
        have hd : ringChar K ∣ m := ringChar.dvd (by simpa using hm0 : ((m : ℕ) : K) = 0)
        exact absurd (Nat.le_of_dvd hm_pos hd) (by omega)
      rwa [hord1] at hadd
    have heq : ringChar K = p :=
      (hp.eq_one_or_self_of_dvd _ (hch_prime.dvd_of_dvd_pow hdvd)).resolve_left hch_prime.ne_one
    rw [← heq]
    exact ringChar.charP K
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    rcases hp_odd with ⟨t, ht⟩
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  by_cases hrp : r = p
  · -- Characteristic `p` case (`r = p`, `p` odd)!
    rw [hrp]
    have hE' : IsElemAbelian p E := hrp ▸ hE
    clear hrp hr hE; rename' hE' => hE
    -- Step 1: `p` is coprime to `|Z(SL_3(K))|` (order divides `3`; if `p = 3`, `Z = ⊥` since `(c-1)^3 = 0`!).
    -- Actually `E` lifts to an abelian `p`-subgroup `E' ≤ SU_3(p)` with `Nat.card E' = Nat.card E`!
    have hfrob_mat : ∀ X Y : Matrix (Fin 3) (Fin 3) K,
        (X * Y).map (fun x => x ^ p) = X.map (fun x => x ^ p) * Y.map (fun x => x ^ p) := by
      intro X Y; ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three, add_pow_char, mul_pow]
    set Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) K)
    set U : Subgroup (Matrix.SpecialLinearGroup (Fin 3) K) :=
      { carrier := { A | IsUnitaryJ3 p A }
        one_mem' := by
          change ((1 : Matrix (Fin 3) (Fin 3) K).map (fun x => x ^ p)).transpose *
            hermitianJ3 K * 1 = hermitianJ3 K
          have h1 : (1 : Matrix (Fin 3) (Fin 3) K).map (fun x => x ^ p) = 1 := by
            ext i j; simp only [Matrix.map_apply, Matrix.one_apply]
            split_ifs
            · exact one_pow p
            · exact zero_pow hp.ne_zero
          rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        mul_mem' := by
          intro A B hA hB
          change (((A.1 * B.1).map (fun x => x ^ p)).transpose * hermitianJ3 K * (A.1 * B.1)) = hermitianJ3 K
          have hA' : (A.1.map (fun x => x ^ p)).transpose * hermitianJ3 K * A.1 = hermitianJ3 K := hA
          have hB' : (B.1.map (fun x => x ^ p)).transpose * hermitianJ3 K * B.1 = hermitianJ3 K := hB
          rw [hfrob_mat A.1 B.1, Matrix.transpose_mul]
          calc ((B.1.map (fun x => x ^ p)).transpose * (A.1.map (fun x => x ^ p)).transpose) *
                hermitianJ3 K * (A.1 * B.1)
              = (B.1.map (fun x => x ^ p)).transpose *
                ((A.1.map (fun x => x ^ p)).transpose * hermitianJ3 K * A.1) * B.1 := by
                  simp only [Matrix.mul_assoc]
            _ = (B.1.map (fun x => x ^ p)).transpose * hermitianJ3 K * B.1 := by rw [hA']
            _ = hermitianJ3 K := hB'
        inv_mem' := by
          intro A hA
          change ((A⁻¹.1.map (fun x => x ^ p)).transpose * hermitianJ3 K * A⁻¹.1) = hermitianJ3 K
          have h1 : (1 : Matrix (Fin 3) (Fin 3) K).map (fun x => x ^ p) = 1 := by
            ext i j; simp only [Matrix.map_apply, Matrix.one_apply]
            split_ifs; exact one_pow p; exact zero_pow hp.ne_zero
          have hAinv : A.1 * A⁻¹.1 = 1 := by
            change A.1 * A.1.adjugate = 1; rw [Matrix.mul_adjugate, A.2, one_smul]
          have hAinv_frob : (A⁻¹.1.map (fun x => x ^ p)).transpose * (A.1.map (fun x => x ^ p)).transpose = 1 := by
            rw [← Matrix.transpose_mul, ← hfrob_mat, hAinv, h1, Matrix.transpose_one]
          calc (A⁻¹.1.map (fun x => x ^ p)).transpose * hermitianJ3 K * A⁻¹.1
              = (A⁻¹.1.map (fun x => x ^ p)).transpose *
                  ((A.1.map (fun x => x ^ p)).transpose * hermitianJ3 K * A.1) * A⁻¹.1 := by rw [hA]
            _ = ((A⁻¹.1.map (fun x => x ^ p)).transpose * (A.1.map (fun x => x ^ p)).transpose) *
                  hermitianJ3 K * (A.1 * A⁻¹.1) := by simp only [Matrix.mul_assoc]
            _ = hermitianJ3 K := by rw [hAinv_frob, hAinv, Matrix.one_mul, Matrix.mul_one] }
    -- Show every element of `E` lifts uniquely to a `p`-element of `U` (when `p ≠ 3`, take `A ^ 3`?
    -- Better: `E_U := (toPSL.restrict U).comap E`, take a Sylow `p`-subgroup `E' ≤ E_U`! Since `p ∤ |Z ∩ U|`,
    -- `E'` maps ISOMORPHICALLY onto `E`!)
    let toPU : U →* PSL 3 K := (toPSL 3 K).comp U.subtype
    let EU : Subgroup U := E.comap toPU
    have hEU_surj : ∀ x ∈ E, ∃ u : EU, toPU u.1 = x := by
      intro x hx
      obtain ⟨A, hA, hAu⟩ := hE_unit x hx
      exact ⟨⟨⟨A, hAu⟩, by change toPSL 3 K A ∈ E; rw [hA]; exact hx⟩, hA⟩
    -- Notice `p ∤ Nat.card (toPU.ker ∩ EU)` because `toPU.ker ≤ Z` has order `∣ 3`, and if `p = 3` then `Z = ⊥`!
    have hZ_coprime_p : Nat.Coprime p (Nat.card (toPU.ker.subgroupOf EU)) := by
      have hker_le3 : Nat.card (toPU.ker.subgroupOf EU) ≤ 3 := by
        let f : toPU.ker.subgroupOf EU → K := fun u => u.1.1.1.1 0 0
        have hf_inj : Function.Injective f := by
          intro u v huv
          have huZ : u.1.1.1 ∈ Z := (QuotientGroup.eq_one_iff _).mp u.2
          have hvZ : v.1.1.1 ∈ Z := (QuotientGroup.eq_one_iff _).mp v.2
          obtain ⟨cu, _, hcu⟩ := (mem_center_sl3_iff _).mp huZ
          obtain ⟨cv, _, hcv⟩ := (mem_center_sl3_iff _).mp hvZ
          have h1 : f u = cu := by simp [f, hcu, Matrix.scalar_apply]
          have h2 : f v = cv := by simp [f, hcv, Matrix.scalar_apply]
          have hceq : cu = cv := h1.symm.trans (huv.trans h2)
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          rw [hcu, hcv, hceq]
        have hf_pow : ∀ u : toPU.ker.subgroupOf EU, (f u) ^ 3 = 1 := by
          intro u
          obtain ⟨cu, hcu3, hcu⟩ := (mem_center_sl3_iff u.1.1.1).mp ((QuotientGroup.eq_one_iff _).mp u.2)
          have h1 : f u = cu := by
            change u.1.1.1.1 0 0 = cu
            rw [hcu]; simp [Matrix.scalar_apply]
          rwa [h1]
        have hle := card_finset_pow_eq_one_le (n := 3) (Finset.univ.image f) (by decide) (by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩; exact hf_pow u)
        rw [Nat.card_eq_fintype_card]
        calc Fintype.card (toPU.ker.subgroupOf EU) = (Finset.univ.image f).card :=
              (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ 3 := hle
      by_cases hp3 : p = 3
      · subst hp3
        -- In char 3, `c^3 = 1 ⇒ (c - 1)^3 = 0 ⇒ c = 1`, so `ker = ⊥` (`card = 1`)!
        have h1 : Nat.card (toPU.ker.subgroupOf EU) = 1 := by
          have hsub : Subsingleton (toPU.ker.subgroupOf EU) := ⟨fun u v => by
            have huZ : u.1.1.1 ∈ Z := (QuotientGroup.eq_one_iff _).mp u.2
            have hvZ : v.1.1.1 ∈ Z := (QuotientGroup.eq_one_iff _).mp v.2
            obtain ⟨cu, hcu3, hcu⟩ := (mem_center_sl3_iff _).mp huZ
            obtain ⟨cv, hcv3, hcv⟩ := (mem_center_sl3_iff _).mp hvZ
            have h3K : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
            have hcu1 : cu = 1 := by
              have : (cu - 1) ^ 3 = 0 := by
                have h3c : (3 : K) * cu = 0 := by rw [h3K, zero_mul]
                linear_combination hcu3 - cu * h3c + h3c
              exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero this)
            have hcv1 : cv = 1 := by
              have : (cv - 1) ^ 3 = 0 := by
                have h3c : (3 : K) * cv = 0 := by rw [h3K, zero_mul]
                linear_combination hcv3 - cv * h3c + h3c
              exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero this)
            apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
            rw [hcu, hcv, hcu1, hcv1]⟩
          exact Nat.card_unique
        rw [h1]; exact Nat.coprime_one_right 3
      · -- `p ≠ 3`, and `Nat.card ker ∣ 3`? Actually `Nat.card ker ≤ 3`, and `p ≥ 5` (since `p` odd prime `≠ 3`), so `Nat.card ker < p`!
        have hp5 : 5 ≤ p := by
          rcases hp_odd with ⟨t, ht⟩
          have := hp.two_le; omega
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have hle := Nat.le_of_dvd Nat.card_pos hd
        omega
    -- Take a Sylow `p`-subgroup `P ≤ EU`! Since `|EU| = |E| * |ker|` with `|E| = p^k` and `gcd(p, |ker|) = 1`,
    -- `|P| = |E|`, `P ∩ ker = ⊥`, so `P ≃* E` (abelian `p`-subgroup of `U` with `A^p = 1` for all `A ∈ P`)!
    obtain ⟨kE, hkE⟩ := isElemAbelian_card_eq_prime_pow hp hE
    obtain ⟨P⟩ : Nonempty (Sylow p EU) := inferInstance
    let φEU : EU →* E :=
      { toFun := fun u => ⟨toPU u.1, u.2⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun _ _ => by apply Subtype.ext; simp }
    have hφEU_surj : Function.Surjective φEU := fun ⟨x, hx⟩ => by
      obtain ⟨u, hu⟩ := hEU_surj x hx
      exact ⟨u, Subtype.ext hu⟩
    have hEU_card : Nat.card EU = p ^ kE * Nat.card (toPU.ker.subgroupOf EU) := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φEU.ker
      have eQ : (EU ⧸ φEU.ker) ≃* E := QuotientGroup.quotientKerEquivOfSurjective φEU hφEU_surj
      have hker_eq : φEU.ker = toPU.ker.subgroupOf EU := by
        ext u; simp [φEU, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      rw [Nat.card_congr eQ.toEquiv, hkE, hker_eq] at hlag
      exact hlag
    have hP_card : Nat.card P = p ^ kE := by
      rw [P.card_eq_multiplicity, hEU_card, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) Nat.card_pos.ne',
        Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
      have h0 : (Nat.card (toPU.ker.subgroupOf EU)).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd hp).mp hZ_coprime_p)
      rw [h0, add_zero]
    have hP_inj : Function.Injective (φEU.comp P.toSubgroup.subtype) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro u hu
      rw [Subgroup.mem_bot]
      have hu_ord_p : orderOf u ∣ p ^ kE := by
        rw [← hP_card, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      have hu_in_ker : u.1 ∈ toPU.ker.subgroupOf EU := by
        have h1 : φEU u.1 = 1 := MonoidHom.mem_ker.mp hu
        change toPU u.1.1 = 1
        exact congrArg Subtype.val h1
      have hu_ord_k : orderOf u ∣ Nat.card (toPU.ker.subgroupOf EU) := by
        have hord_eq : orderOf u = orderOf (⟨u.1, hu_in_ker⟩ : toPU.ker.subgroupOf EU) := by
          rw [← Subgroup.orderOf_coe u, ← Subgroup.orderOf_coe (⟨u.1, hu_in_ker⟩ : toPU.ker.subgroupOf EU)]
        rw [hord_eq, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      have hcop := Nat.Coprime.pow_left kE hZ_coprime_p
      have h1 : orderOf u = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hu_ord_p hu_ord_k)
      exact orderOf_eq_one_iff.mp h1
    have hP_bij : Function.Bijective (φEU.comp P.toSubgroup.subtype) :=
      ⟨hP_inj, (Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hP_card.trans hkE.symm))).mp hP_inj⟩
    let ePE : P ≃* E := MulEquiv.ofBijective (φEU.comp P.toSubgroup.subtype) hP_bij
    -- Extract the lifted abelian `p`-subgroup `P` of `U` (matrices `A ∈ SL_3(K)` with `IsUnitaryJ3 p A`, `A^p = 1`)!
    let matOf : P → Matrix.SpecialLinearGroup (Fin 3) K := fun u => u.1.1.1
    have hP_unit : ∀ u : P, IsUnitaryJ3 p (matOf u) := fun u => u.1.1.2
    have hP_comm : ∀ u v : P, (matOf u).1 * (matOf v).1 = (matOf v).1 * (matOf u).1 := by
      intro u v
      have h1 : u * v = v * u := ePE.injective (by
        rw [map_mul, map_mul]; exact Subtype.ext (hE.1 (ePE u).1 (ePE u).2 (ePE v).1 (ePE v).2))
      exact congrArg (fun z : P => (matOf z).1) h1
    have hP_powp : ∀ u : P, (matOf u).1 ^ p = 1 := by
      intro u
      have h1 : u ^ p = 1 := ePE.injective (by
        rw [map_pow, map_one]; exact Subtype.ext (by have := hE.2 (ePE u).1 (ePE u).2; simpa using this))
      have := congrArg (fun z : P => (matOf z).1) h1
      simpa [matOf] using this
    have hmatOf_inj : Function.Injective (fun u : P => (matOf u).1) :=
      fun u v h => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext h)))
    -- Step 2: `P` fixes a nonzero vector `v ∈ (Fin 3 → K) \ {0}` (by orbit-stabilizer, since `p ∤ p^6 - 1`)!
    have hex_fix : ∃ v : Fin 3 → K, v ≠ 0 ∧ ∀ u : P, (matOf u).1.mulVec v = v := by
      let V0 := { v : Fin 3 → K // v ≠ 0 }
      let _actV0 : MulAction P V0 :=
        { smul := fun u v => ⟨(matOf u).1.mulVec v.1, fun h0 => v.2 (by
            have hinv : (matOf u)⁻¹.1 * (matOf u).1 = 1 := by
              change (matOf u).1.adjugate * (matOf u).1 = 1
              rw [Matrix.adjugate_mul, (matOf u).2, one_smul]
            have := congrArg ((matOf u)⁻¹.1.mulVec ·) h0
            rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this)⟩
          one_smul := fun v => Subtype.ext (Matrix.one_mulVec v.1)
          mul_smul := fun u1 u2 v => Subtype.ext (by
            change ((matOf u1).1 * (matOf u2).1).mulVec v.1 = (matOf u1).1.mulVec ((matOf u2).1.mulVec v.1)
            exact (Matrix.mulVec_mulVec _ _ _).symm) }
      have hcard_V0 : Fintype.card V0 = p ^ 6 - 1 := by
        have htot : Fintype.card (Fin 3 → K) = p ^ 6 := by
          rw [Fintype.card_fun, hKcard, Fintype.card_fin]; ring
        have h1 : Fintype.card { v : Fin 3 → K // v = 0 } = 1 := Fintype.card_unique
        have hsub : Fintype.card V0 = Fintype.card (Fin 3 → K) - Fintype.card { v : Fin 3 → K // v = 0 } :=
          Fintype.card_subtype_compl (fun v : Fin 3 → K => v = 0)
        rw [hsub, htot, h1]
      have hnot_dvd : ¬ (p ∣ Fintype.card V0) := by
        rw [hcard_V0]
        intro hd
        have h1 : p ^ 6 - 1 + 1 = p ^ 6 := Nat.sub_add_cancel (one_le_pow₀ hp.one_le)
        have : p ∣ 1 := (Nat.dvd_add_right hd).mp (by rw [h1]; exact dvd_pow_self p (by decide))
        exact hp.not_dvd_one this
      have hmod := P.isPGroup'.card_modEq_card_fixedPoints V0
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmod
      have hfix_ne0 : Fintype.card (MulAction.fixedPoints P V0) ≠ 0 := by
        intro h0
        rw [h0] at hmod
        exact hnot_dvd (Nat.dvd_of_mod_eq_zero hmod)
      have : Nonempty (MulAction.fixedPoints P V0) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hfix_ne0)
      obtain ⟨⟨v, hv_ne0⟩, hv_fix⟩ := Classical.arbitrary (MulAction.fixedPoints P V0)
      exact ⟨v, hv_ne0, fun u => congrArg Subtype.val (hv_fix u)⟩
    obtain ⟨v, hv_ne0, hv_fix⟩ := hex_fix
    rw [← Nat.card_congr ePE.toEquiv, Nat.card_eq_fintype_card]
    by_cases hv_iso : herm3 p v v = 0
    · exact psu3_isotropic_card_le hp hp_odd hKcard h2K matOf hP_unit hP_comm hP_powp
        hmatOf_inj v hv_ne0 hv_fix hv_iso
    · exact psu3_nonisotropic_card_le hp hKcard P.isPGroup' matOf rfl (fun _ _ => rfl)
        hP_unit hP_powp hmatOf_inj v hv_ne0 hv_fix hv_iso
  · -- Coprime case `r ≠ p`: direct from `prank_psl3_coprime_le_two`!
    have hrK : (r : K) ≠ 0 := by
      intro h0
      have hdvd : p ∣ r := (CharP.cast_eq_zero_iff K p r).mp h0
      exact hrp ((hr.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one).symm
    exact prank_psl3_coprime_le_two r hr hrK E hE

end CharacteristicP

end Handlebody081.Algebra

end
