/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Handlebody081.Algebra.SAutPerfection
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Tactic.FinCases

/-!
# Low-Genus Minimal Finite Quotients (`g = 1, 2`) and Universal Group Bounds

Proves Theorem 2.3 (and Palomar Flagship 2 `thm_1_2_low_genus_minimal_quotients`) completely
unconditionally from Lean's three standard foundations alone:
1. Universal minimal finite group orders & uniqueness (`S_3` of order 6, `D_8`/`Q_8` of order 8,
   `A_5` of order 60);
2. Exact classification for `g = 1` (`ℤ × ℤ/2` abelian; `D_∞ × ℤ/2` solvable, surjects onto `S_3`
   and `D_8`, excludes `Q_8`);
3. Exact classification for `g = 2` (`PopescuG2` surjects onto `S_3`, `D_8`, `A_5`, and neither
   `PopescuG2` nor any `ℤ/2`-semidirect extension surjects onto `Q_8`).
-/

@[expose] public section

namespace Handlebody081.Algebra

open Handlebody081

/-! ### Part 1: Universal Minimal Finite Group Orders & Uniqueness (`6`, `8`, `60`) -/

section UniversalBounds

/-- Conjugation of permutations along an equivalence `α ≃ β` as a `MulEquiv`. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := by
    ext x
    simp [Equiv.permCongr_apply]

/-- Transfer solvability backwards along any injective homomorphism. -/
lemma isSolvable_of_injective_hom {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) [hH : Group.IsSolvable H] :
    Group.IsSolvable G := by
  have hmap : ∀ n : ℕ, (derivedSeries G n).map f ≤ derivedSeries H n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ k ih =>
      rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih ih
  obtain ⟨n, hn⟩ := hH.solvable
  refine ⟨⟨n, ?_⟩⟩
  rw [eq_bot_iff]
  intro x hx
  have hfx : f x ∈ derivedSeries H n := hmap n ⟨x, hx, rfl⟩
  rw [hn] at hfx
  exact hf (by simpa using hfx)

/-- Equality of two finite subgroups when `A ≤ B` and `Nat.card B ≤ Nat.card A`. -/
lemma subgroup_eq_of_le_of_natCard_ge {G : Type*} [Group G] [Fintype G]
    {A B : Subgroup G} (hle : A ≤ B) (hcard : Nat.card B ≤ Nat.card A) : A = B := by
  classical
  let sA : Finset G := Finset.univ.filter fun x => x ∈ A
  let sB : Finset G := Finset.univ.filter fun x => x ∈ B
  have hsub : sA ⊆ sB := fun x hx => by
    simp only [sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hle hx
  have hcA : sA.card = Nat.card A := by
    rw [Nat.card_eq_fintype_card]; simp [sA, Fintype.card_subtype]
  have hcB : sB.card = Nat.card B := by
    rw [Nat.card_eq_fintype_card]; simp [sB, Fintype.card_subtype]
  have heq : sA = sB := Finset.eq_of_subset_of_card_le hsub (by omega)
  ext x
  have := Finset.ext_iff.mp heq x
  simpa [sA, sB] using this

lemma abelian_of_card_le_one {Q : Type*} [Group Q] [Fintype Q] (h : Fintype.card Q ≤ 1) :
    IsAbelianGroup Q := by
  intro x y
  have h1 := Fintype.card_le_one_iff.mp h
  rw [h1 x 1, h1 y 1]

lemma abelian_of_prime_card {Q : Type*} [Group Q] [Fintype Q] {p : ℕ} (hp : Nat.Prime p)
    (hcard : Fintype.card Q = p) : IsAbelianGroup Q := by
  have : Fact p.Prime := ⟨hp⟩
  have hnat : Nat.card Q = p := by rw [Nat.card_eq_fintype_card]; exact hcard
  have hcyc : IsCyclic Q := isCyclic_of_prime_card hnat
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  intro x y
  obtain ⟨m, rfl⟩ := hg x
  obtain ⟨n, rfl⟩ := hg y
  rw [← zpow_add, add_comm, zpow_add]

lemma abelian_of_card_four {Q : Type*} [Group Q] [Fintype Q] (hcard : Fintype.card Q = 4) :
    IsAbelianGroup Q := by
  by_cases h4 : ∃ g : Q, orderOf g = 4
  · obtain ⟨g, hg⟩ := h4
    have hnat : orderOf g = Nat.card Q := by rw [Nat.card_eq_fintype_card, hg, hcard]
    have hcyc : IsCyclic Q := isCyclic_of_orderOf_eq_card g hnat
    obtain ⟨u, hu⟩ := hcyc.exists_generator
    intro x y
    obtain ⟨m, rfl⟩ := hu x
    obtain ⟨n, rfl⟩ := hu y
    rw [← zpow_add, add_comm, zpow_add]
  · push Not at h4
    have hsq : ∀ x : Q, x * x = 1 := by
      intro x
      have hdvd : orderOf x ∣ 4 := by rw [← hcard]; exact orderOf_dvd_card
      have hpos : 0 < orderOf x := orderOf_pos x
      have hne4 : orderOf x ≠ 4 := h4 x
      have hle2 : orderOf x = 1 ∨ orderOf x = 2 := by
        have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        interval_cases hox : orderOf x <;> simp_all
      rcases hle2 with h1 | h2'
      · have hx1 : x = 1 := orderOf_eq_one_iff.mp h1
        simp [hx1]
      · have hp := pow_orderOf_eq_one x
        rw [h2', sq] at hp
        exact hp
    intro x y
    have hinv : ∀ z : Q, z⁻¹ = z := fun z => (eq_inv_of_mul_eq_one_left (hsq z)).symm
    calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]

theorem min_nonabelian_order_and_S3 (Q : Type) [Group Q] [Fintype Q] (hna : ¬ IsAbelianGroup Q) :
    6 ≤ Fintype.card Q ∧ (Fintype.card Q = 6 → Nonempty (Q ≃* Equiv.Perm (Fin 3))) := by
  have hge6 : 6 ≤ Fintype.card Q := by
    by_contra hlt
    push Not at hlt
    have hab : IsAbelianGroup Q := by
      interval_cases hc : Fintype.card Q
      · exact abelian_of_card_le_one (by omega)
      · exact abelian_of_card_le_one (by omega)
      · exact abelian_of_prime_card Nat.prime_two hc
      · exact abelian_of_prime_card Nat.prime_three hc
      · exact abelian_of_card_four hc
      · exact abelian_of_prime_card Nat.prime_five hc
    exact hna hab
  refine ⟨hge6, ?_⟩
  intro hcard6
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card 2 (by rw [hcard6]; decide)
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hcard6]; decide)
  let H : Subgroup Q := Subgroup.zpowers s
  have hHcard : Nat.card H = 2 := by rw [Nat.card_zpowers, hs]
  have hQcard : Fintype.card (Q ⧸ H) = 3 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard6, hHcard] at hmul
    omega
  let e3 : (Q ⧸ H) ≃ Fin 3 := Fintype.equivFinOfCardEq hQcard
  let φ : Q →* Equiv.Perm (Fin 3) :=
    (permCongrMulEquiv e3).toMonoidHom.comp (MulAction.toPermHom Q (Q ⧸ H))
  have hker_le : φ.ker ≤ H := by
    intro g hg
    have hfix : (MulAction.toPermHom Q (Q ⧸ H) g) (QuotientGroup.mk (1 : Q)) =
        QuotientGroup.mk (1 : Q) := by
      have h1 : φ g (e3 (QuotientGroup.mk 1)) = e3 (QuotientGroup.mk 1) := by
        rw [MonoidHom.mem_ker.mp hg]; rfl
      simp only [φ, permCongrMulEquiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.coe_mk, Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
      exact e3.injective h1
    change QuotientGroup.mk (g * 1) = (QuotientGroup.mk (1 : Q) : Q ⧸ H) at hfix
    rw [mul_one, QuotientGroup.eq] at hfix
    simpa using hfix
  have hker_bot : φ.ker = ⊥ := by
    by_contra hne
    have hcard_dvd : Nat.card φ.ker ∣ 2 := by
      have := Subgroup.card_dvd_of_le hker_le
      rwa [hHcard] at this
    have hcard_gt1 : 1 < Nat.card φ.ker := by
      by_contra hle1
      apply hne
      rw [eq_bot_iff]
      intro x hx
      rw [Nat.card_eq_fintype_card] at hle1
      have := Fintype.card_le_one_iff.mp (by omega : Fintype.card φ.ker ≤ 1) ⟨x, hx⟩ 1
      exact congrArg Subtype.val this
    have hker2 : Nat.card φ.ker = 2 := by
      have hle2 := Nat.le_of_dvd (by decide) hcard_dvd
      omega
    have hker_eq_H : φ.ker = H := subgroup_eq_of_le_of_natCard_ge hker_le (by omega)
    have hHnorm : H.Normal := hker_eq_H ▸ φ.normal_ker
    have hs_central : ∀ x : Q, x * s = s * x := by
      intro x
      have hconj_mem : x * s * x⁻¹ ∈ H := hHnorm.conj_mem s (Subgroup.mem_zpowers s) x
      have hne1 : x * s * x⁻¹ ≠ 1 := by
        intro h1
        have : s = 1 := by calc s = x⁻¹ * (x * s * x⁻¹) * x := by group
          _ = x⁻¹ * 1 * x := by rw [h1]
          _ = 1 := by group
        have := orderOf_eq_one_iff.mpr this
        omega
      have hH_elems : ∀ y ∈ H, y = 1 ∨ y = s := by
        intro y hy
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        have hk : s ^ k = s ^ (k % 2) := by
          have := zpow_mod_orderOf s k
          simpa [hs] using this.symm
        rw [hk]
        have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · left; simp [h0]
        · right; simp [h1]
      rcases hH_elems _ hconj_mem with h1 | hs'
      · exact absurd h1 hne1
      · calc x * s = (x * s * x⁻¹) * x := by group
          _ = s * x := by rw [hs']
    have hsr_comm : Commute r s := hs_central r
    have horder_sr : orderOf (r * s) = 6 := by
      have hcop : Nat.Coprime (orderOf r) (orderOf s) := by rw [hr, hs]; decide
      rw [hsr_comm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hr, hs]
    have hnat_sr : orderOf (r * s) = Nat.card Q := by
      rw [Nat.card_eq_fintype_card, horder_sr, hcard6]
    have hcyc : IsCyclic Q := isCyclic_of_orderOf_eq_card (r * s) hnat_sr
    obtain ⟨u, hu⟩ := hcyc.exists_generator
    apply hna
    intro x y
    obtain ⟨m, rfl⟩ := hu x
    obtain ⟨n, rfl⟩ := hu y
    rw [← zpow_add, add_comm, zpow_add]
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  have hcard_S3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard6.trans hcard_S3.symm⟩
  exact ⟨MulEquiv.ofBijective φ hbij⟩

lemma perm_fin3_center_bot : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  have hcomm : ∀ τ : Equiv.Perm (Fin 3), τ * σ = σ * τ := Subgroup.mem_center_iff.mp hσ
  change σ = 1
  revert σ hcomm
  decide

lemma not_nilpotent_of_center_bot {Q : Type*} [Group Q] [Nontrivial Q]
    (hZ : Subgroup.center Q = ⊥) : ¬ Group.IsNilpotent Q := by
  intro hnil
  have hbot : ∀ n : ℕ, Subgroup.upperCentralSeries Q n = ⊥ := by
    intro n
    induction n with
    | zero => exact Subgroup.upperCentralSeries_zero Q
    | succ k ih =>
      rw [eq_bot_iff]
      intro x hx
      have hstep := (Subgroup.mem_upperCentralSeries_succ_iff (G := Q) (n := k) (x := x)).mp hx
      rw [ih] at hstep
      have hcent : x ∈ Subgroup.center Q := by
        rw [Subgroup.mem_center_iff]
        intro y
        have h1 : x * y * x⁻¹ * y⁻¹ = 1 := hstep y
        calc y * x = (x * y * x⁻¹ * y⁻¹)⁻¹ * (x * y) := by group
          _ = 1⁻¹ * (x * y) := by rw [h1]
          _ = x * y := by simp
      rw [hZ] at hcent
      exact hcent
  obtain ⟨n, hn⟩ := hnil.nilpotent'
  have htop_bot : (⊤ : Subgroup Q) = ⊥ := hn.symm.trans (hbot n)
  obtain ⟨a, b, hab⟩ := exists_pair_ne Q
  have ha : a = 1 := by
    have hmem : a ∈ (⊥ : Subgroup Q) := htop_bot ▸ Subgroup.mem_top a
    exact hmem
  have hb : b = 1 := by
    have hmem : b ∈ (⊥ : Subgroup Q) := htop_bot ▸ Subgroup.mem_top b
    exact hmem
  exact hab (ha.trans hb.symm)

theorem min_nonabelian_nilpotent_order_and_D8_Q8 (Q : Type) [Group Q] [Fintype Q]
    (hnil : Group.IsNilpotent Q) (hna : ¬ IsAbelianGroup Q) :
    8 ≤ Fintype.card Q ∧
    (Fintype.card Q = 8 →
      Nonempty (Q ≃* DihedralGroup 4) ∨ Nonempty (Q ≃* QuaternionGroup 2)) := by
  have hge6 := (min_nonabelian_order_and_S3 Q hna).1
  have hne6 : Fintype.card Q ≠ 6 := by
    intro h6
    obtain ⟨e⟩ := (min_nonabelian_order_and_S3 Q hna).2 h6
    have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hZQ : Subgroup.center Q = ⊥ := by
      rw [eq_bot_iff]
      intro q hq
      have hcomm : ∀ τ : Equiv.Perm (Fin 3), τ * e q = e q * τ := by
        intro τ
        obtain ⟨x, rfl⟩ := e.surjective τ
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hq x]
      have heq1 : e q = 1 := by
        have hmem : e q ∈ Subgroup.center (Equiv.Perm (Fin 3)) :=
          Subgroup.mem_center_iff.mpr hcomm
        rwa [perm_fin3_center_bot] at hmem
      exact e.injective (heq1.trans (map_one e).symm)
    exact not_nilpotent_of_center_bot hZQ hnil
  have hne7 : Fintype.card Q ≠ 7 := by
    intro h7
    exact hna (abelian_of_prime_card (by decide : Nat.Prime 7) h7)
  have hge8 : 8 ≤ Fintype.card Q := by omega
  refine ⟨hge8, ?_⟩
  intro hcard8
  classical
  have hex4 : ∃ a : Q, orderOf a = 4 := by
    by_contra hno4
    push Not at hno4
    have hno8 : ∀ g : Q, orderOf g ≠ 8 := by
      intro g hg8
      have hnat : orderOf g = Nat.card Q := by rw [Nat.card_eq_fintype_card, hg8, hcard8]
      have hcyc : IsCyclic Q := isCyclic_of_orderOf_eq_card g hnat
      obtain ⟨u, hu⟩ := hcyc.exists_generator
      apply hna; intro x y
      obtain ⟨m, rfl⟩ := hu x; obtain ⟨n, rfl⟩ := hu y
      rw [← zpow_add, add_comm, zpow_add]
    have hsq : ∀ x : Q, x * x = 1 := by
      intro x
      have hdvd : orderOf x ∣ 8 := hcard8 ▸ orderOf_dvd_card
      have hle : orderOf x ≤ 8 := Nat.le_of_dvd (by decide) hdvd
      have hpos : 0 < orderOf x := orderOf_pos x
      have hne4 := hno4 x
      have hne8 := hno8 x
      have h12 : orderOf x = 1 ∨ orderOf x = 2 := by
        interval_cases hox : orderOf x <;> simp_all
      rcases h12 with h1 | h2
      · simp [orderOf_eq_one_iff.mp h1]
      · have hp := pow_orderOf_eq_one x
        rw [h2, sq] at hp
        exact hp
    apply hna
    intro x y
    have hinv : ∀ z : Q, z⁻¹ = z := fun z => (eq_inv_of_mul_eq_one_left (hsq z)).symm
    calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]
  obtain ⟨a, ha4⟩ := hex4
  let H : Subgroup Q := Subgroup.zpowers a
  have hHcard : Nat.card H = 4 := by rw [Nat.card_zpowers, ha4]
  have hHindex : H.index = 2 := by
    have hmul := Subgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card (α := Q), hcard8, hHcard] at hmul
    omega
  have hHnorm : H.Normal := Subgroup.normal_of_index_eq_two hHindex
  obtain ⟨b, hbH⟩ : ∃ b : Q, b ∉ H := by
    by_contra h
    push Not at h
    have htop : H = ⊤ := eq_top_iff.mpr fun x _ => h x
    have hH8 : Nat.card H = 8 := by rw [htop]; simp [Nat.card_eq_fintype_card, hcard8]
    omega
  have ha_pow4 : a ^ (4 : ℕ) = 1 := ha4 ▸ pow_orderOf_eq_one a
  have hH_elems : ∀ x ∈ H, x = 1 ∨ x = a ∨ x = a ^ (2 : ℕ) ∨ x = a ^ (3 : ℕ) := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hk : a ^ k = a ^ (k % 4) := by
      have := zpow_mod_orderOf a k
      simpa [ha4] using this.symm
    rw [hk]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · left; simp [h0]
    · right; left; simp [h1]
    · right; right; left; simp [h2]
    · right; right; right; simp [h3]
  have ha_ne : a ≠ 1 ∧ a ^ (2 : ℕ) ≠ 1 ∧ a ^ (3 : ℕ) ≠ 1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := orderOf_eq_one_iff.mpr h; omega
    · intro h; have := orderOf_dvd_of_pow_eq_one h; rw [ha4] at this; omega
    · intro h; have := orderOf_dvd_of_pow_eq_one h; rw [ha4] at this; omega
  have hQ_coset : ∀ x : Q, x ∈ H ∨ ∃ h ∈ H, x = b * h := by
    intro x
    by_cases hx : x ∈ H
    · exact Or.inl hx
    · right
      have hcard_quot : Fintype.card (Q ⧸ H) = 2 := by
        rw [← Nat.card_eq_fintype_card]; exact hHindex
      have hne_q : (QuotientGroup.mk b : Q ⧸ H) ≠ 1 := fun h =>
        hbH ((QuotientGroup.eq_one_iff b).mp h)
      have hx_ne : (QuotientGroup.mk x : Q ⧸ H) ≠ 1 := fun h =>
        hx ((QuotientGroup.eq_one_iff x).mp h)
      have heq_q : (QuotientGroup.mk x : Q ⧸ H) = QuotientGroup.mk b := by
        have htwo : ∀ u : Q ⧸ H, u = 1 ∨ u = QuotientGroup.mk b := by
          intro u
          by_contra hu
          push Not at hu
          have h3 : 3 ≤ Fintype.card (Q ⧸ H) := by
            have hsub : ({1, QuotientGroup.mk b, u} : Finset (Q ⧸ H)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hu.2.symm]
              · simp [hne_q.symm, hu.1.symm]
            rw [← hsub]
            exact Finset.card_le_univ _
          omega
        rcases htwo (QuotientGroup.mk x) with h1 | h2
        · exact absurd h1 hx_ne
        · exact h2
      have hmem : b⁻¹ * x ∈ H := QuotientGroup.eq.mp heq_q.symm
      exact ⟨b⁻¹ * x, hmem, by group⟩
  have hconj_a : b * a * b⁻¹ = a ^ (3 : ℕ) := by
    have hmem : b * a * b⁻¹ ∈ H := hHnorm.conj_mem a (Subgroup.mem_zpowers a) b
    rcases hH_elems _ hmem with h1 | ha1 | ha2 | ha3
    · exfalso
      have : a = 1 := by calc a = b⁻¹ * (b * a * b⁻¹) * b := by group
        _ = 1 := by rw [h1]; group
      exact ha_ne.1 this
    · exfalso
      have hba : Commute b a := by
        show b * a = a * b
        calc b * a = (b * a * b⁻¹) * b := by group
          _ = a * b := by rw [ha1]
      have hcommH : ∀ h ∈ H, b * h = h * b := by
        intro h hh
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
        exact hba.zpow_right k
      have hHab : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ = h₂ * h₁ := by
        intro h₁ hh₁ h₂ hh₂
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh₁
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh₂
        rw [← zpow_add, add_comm, zpow_add]
      apply hna
      intro x y
      rcases hQ_coset x with hx | ⟨hx, hxh, rfl⟩ <;> rcases hQ_coset y with hy | ⟨hy, hyh, rfl⟩
      · exact hHab x hx y hy
      · calc x * (b * hy) = (x * b) * hy := by group
          _ = (b * x) * hy := by rw [hcommH x hx]
          _ = b * (x * hy) := by group
          _ = b * (hy * x) := by rw [hHab x hx hy hyh]
          _ = (b * hy) * x := by group
      · calc (b * hx) * y = b * (hx * y) := by group
          _ = b * (y * hx) := by rw [hHab hx hxh y hy]
          _ = (b * y) * hx := by group
          _ = (y * b) * hx := by rw [hcommH y hy]
          _ = y * (b * hx) := by group
      · calc (b * hx) * (b * hy) = b * (hx * b) * hy := by group
          _ = b * (b * hx) * hy := by rw [hcommH hx hxh]
          _ = b * b * (hx * hy) := by group
          _ = b * b * (hy * hx) := by rw [hHab hx hxh hy hyh]
          _ = b * (b * hy) * hx := by group
          _ = b * (hy * b) * hx := by rw [hcommH hy hyh]
          _ = (b * hy) * (b * hx) := by group
    · exfalso
      have hsq1 : (b * a * b⁻¹) ^ (2 : ℕ) = 1 := by
        rw [ha2, ← pow_mul]; exact ha_pow4
      have hsq2 : (b * a * b⁻¹) ^ (2 : ℕ) = b * a ^ (2 : ℕ) * b⁻¹ := by
        rw [sq, sq]; group
      rw [hsq2] at hsq1
      have : a ^ (2 : ℕ) = 1 := by calc a ^ (2 : ℕ) = b⁻¹ * (b * a ^ (2 : ℕ) * b⁻¹) * b := by group
        _ = 1 := by rw [hsq1]; group
      exact ha_ne.2.1 this
    · exact ha3
  have hba_rel : b * a = a ^ (3 : ℕ) * b := by
    calc b * a = (b * a * b⁻¹) * b := by group
      _ = a ^ (3 : ℕ) * b := by rw [hconj_a]
  have hpow_add : ∀ i j : ZMod 4, a ^ i.val * a ^ j.val = a ^ (i + j).val := by
    intro i j
    have hpow_mod : ∀ n : ℕ, a ^ n = a ^ (n % 4) := by
      intro n
      have h := pow_mod_orderOf a n
      rw [ha4] at h
      exact h.symm
    rw [← pow_add, hpow_mod (i.val + j.val)]
    have hval : (i + j).val = (i.val + j.val) % 4 := ZMod.val_add i j
    rw [hval]
  have hba_zmod : ∀ i : ZMod 4, b * a ^ i.val = a ^ (-i).val * b := by
    intro i
    have hba_inv : b * a = a⁻¹ * b := by
      have ha_inv : a ^ (3 : ℕ) = a⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        simpa [pow_succ] using ha_pow4
      rw [hba_rel, ha_inv]
    have hba_pow : ∀ n : ℕ, b * a ^ n = (a⁻¹) ^ n * b := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        calc b * a ^ (k + 1) = (b * a ^ k) * a := by rw [pow_succ, mul_assoc]
          _ = ((a⁻¹) ^ k * b) * a := by rw [ih]
          _ = (a⁻¹) ^ k * (b * a) := by rw [mul_assoc]
          _ = (a⁻¹) ^ k * (a⁻¹ * b) := by rw [hba_inv]
          _ = (a⁻¹) ^ (k + 1) * b := by rw [pow_succ, mul_assoc]
    rw [hba_pow i.val]
    congr 1
    have hinv_eq : (a⁻¹) ^ i.val = a ^ (-(i.val : ℤ)) := by rw [inv_pow, zpow_neg, zpow_natCast]
    rw [hinv_eq]
    have hmod := zpow_mod_orderOf a (-(i.val : ℤ))
    rw [ha4] at hmod
    rw [← hmod]
    have hz : (-(i.val : ℤ)) % ((4 : ℕ) : ℤ) = ((-i).val : ℤ) := by
      fin_cases i <;> decide
    rw [hz, zpow_natCast]
  have hb2_mem : b * b ∈ H := by
    have hq2 : (QuotientGroup.mk b : Q ⧸ H) ^ (2 : ℕ) = 1 := by
      have hcard_quot : Fintype.card (Q ⧸ H) = 2 := by
        rw [← Nat.card_eq_fintype_card]; exact hHindex
      simpa [hcard_quot] using pow_card_eq_one (x := (QuotientGroup.mk b : Q ⧸ H))
    rw [← QuotientGroup.eq_one_iff]
    simpa [sq] using hq2
  have hb2_cases : b * b = 1 ∨ b * b = a ^ (2 : ℕ) := by
    rcases hH_elems _ hb2_mem with h1 | ha1 | ha2 | ha3
    · exact Or.inl h1
    · exfalso
      have h1 : b * (b * b) = (b * b) * b := by group
      rw [ha1, hba_rel] at h1
      have h2 : a ^ (3 : ℕ) = a := mul_right_cancel h1
      have : a ^ (2 : ℕ) = 1 := by
        calc a ^ (2 : ℕ) = a ^ (3 : ℕ) * a⁻¹ := by rw [pow_succ]; group
          _ = a * a⁻¹ := by rw [h2]
          _ = 1 := mul_inv_cancel a
      exact ha_ne.2.1 this
    · exact Or.inr ha2
    · exfalso
      have h1 : b * (b * b) = (b * b) * b := by group
      rw [ha3] at h1
      have hba3 : b * a ^ (3 : ℕ) = a * b := by
        have h := hba_zmod (3 : ZMod 4)
        have hv3 : ((3 : ZMod 4).val) = 3 := by decide
        have hvm3 : ((-(3 : ZMod 4)).val) = 1 := by decide
        rw [hv3, hvm3, pow_one] at h
        exact h
      rw [hba3] at h1
      have h2 : a = a ^ (3 : ℕ) := mul_right_cancel h1
      have : a ^ (2 : ℕ) = 1 := by
        calc a ^ (2 : ℕ) = a ^ (3 : ℕ) * a⁻¹ := by rw [pow_succ]; group
          _ = a * a⁻¹ := by rw [← h2]
          _ = 1 := mul_inv_cancel a
      exact ha_ne.2.1 this
  have hpow_inj : ∀ i j : ZMod 4, a ^ i.val = a ^ j.val → i = j := by
    intro i j hij
    have hdiff : a ^ (i - j).val = 1 := by
      have h1 : a ^ i.val * (a ^ j.val)⁻¹ = 1 := by rw [hij, mul_inv_cancel]
      have h2 : a ^ (i - j).val * a ^ j.val = a ^ i.val := by
        rw [hpow_add, sub_add_cancel]
      calc a ^ (i - j).val = (a ^ (i - j).val * a ^ j.val) * (a ^ j.val)⁻¹ := by group
        _ = a ^ i.val * (a ^ j.val)⁻¹ := by rw [h2]
        _ = 1 := h1
    have hdvd : 4 ∣ (i - j).val := by
      have h := orderOf_dvd_of_pow_eq_one hdiff
      rwa [ha4] at h
    have hlt : (i - j).val < 4 := (i - j).val_lt
    have h0 : (i - j).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact sub_eq_zero.mp ((ZMod.val_eq_zero (i - j)).mp h0)
  rcases hb2_cases with hb2_1 | hb2_a2
  · left
    let φ : DihedralGroup 4 →* Q :=
      { toFun := fun g => match g with
          | DihedralGroup.r i => a ^ i.val
          | DihedralGroup.sr i => b * a ^ i.val
        map_one' := by change a ^ (0 : ZMod 4).val = 1; simp
        map_mul' := by
          intro x y
          cases x with
          | r i =>
            cases y with
            | r j => exact (hpow_add i j).symm
            | sr j =>
              change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
              have hinv_ba : a ^ i.val * b = b * a ^ (-i).val := by
                have := hba_zmod (-i)
                simp only [neg_neg] at this
                exact this.symm
              symm
              calc a ^ i.val * (b * a ^ j.val) = (a ^ i.val * b) * a ^ j.val := by group
                _ = b * (a ^ (-i).val * a ^ j.val) := by rw [hinv_ba]; group
                _ = b * a ^ (-i + j).val := by rw [hpow_add]
                _ = b * a ^ (j - i).val := by rw [sub_eq_add_neg, add_comm]
          | sr i =>
            cases y with
            | r j =>
              change b * a ^ (i + j).val = (b * a ^ i.val) * a ^ j.val
              rw [mul_assoc, hpow_add]
            | sr j =>
              change a ^ (j - i).val = (b * a ^ i.val) * (b * a ^ j.val)
              have hinv_ba : a ^ i.val * b = b * a ^ (-i).val := by
                have := hba_zmod (-i)
                simp only [neg_neg] at this
                exact this.symm
              symm
              calc (b * a ^ i.val) * (b * a ^ j.val)
                  = b * (a ^ i.val * b) * a ^ j.val := by group
                _ = (b * b) * (a ^ (-i).val * a ^ j.val) := by rw [hinv_ba]; group
                _ = 1 * a ^ (-i + j).val := by rw [hb2_1, hpow_add]
                _ = a ^ (j - i).val := by rw [one_mul, sub_eq_add_neg, add_comm] }
    have hinj : Function.Injective φ := by
      intro x y hxy
      cases x with
      | r i =>
        cases y with
        | r j => exact congrArg DihedralGroup.r (hpow_inj i j hxy)
        | sr j =>
          exfalso
          have hxy' : a ^ i.val = b * a ^ j.val := hxy
          have hb_mem : b ∈ H := by
            have : b = a ^ i.val * (a ^ j.val)⁻¹ := by
              calc b = (b * a ^ j.val) * (a ^ j.val)⁻¹ := by group
                _ = a ^ i.val * (a ^ j.val)⁻¹ := by rw [← hxy']
            rw [this]
            exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
              (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _))
          exact hbH hb_mem
      | sr i =>
        cases y with
        | r j =>
          exfalso
          have hxy' : b * a ^ i.val = a ^ j.val := hxy
          have hb_mem : b ∈ H := by
            have : b = a ^ j.val * (a ^ i.val)⁻¹ := by
              calc b = (b * a ^ i.val) * (a ^ i.val)⁻¹ := by group
                _ = a ^ j.val * (a ^ i.val)⁻¹ := by rw [hxy']
            rw [this]
            exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
              (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _))
          exact hbH hb_mem
        | sr j =>
          exact congrArg DihedralGroup.sr (hpow_inj i j (mul_left_cancel hxy))
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hinj, by rw [DihedralGroup.card, hcard8]⟩
    exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩
  · right
    let φ : QuaternionGroup 2 →* Q :=
      { toFun := fun g => match g with
          | QuaternionGroup.a i => a ^ i.val
          | QuaternionGroup.xa i => b * a ^ i.val
        map_one' := by change a ^ (0 : ZMod 4).val = 1; simp
        map_mul' := by
          intro x y
          cases x with
          | a i =>
            cases y with
            | a j => exact (hpow_add i j).symm
            | xa j =>
              change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
              have hinv_ba : a ^ i.val * b = b * a ^ (-i).val := by
                have := hba_zmod (-i)
                simp only [neg_neg] at this
                exact this.symm
              symm
              calc a ^ i.val * (b * a ^ j.val) = (a ^ i.val * b) * a ^ j.val := by group
                _ = b * (a ^ (-i).val * a ^ j.val) := by rw [hinv_ba]; group
                _ = b * a ^ (-i + j).val := by rw [hpow_add]
                _ = b * a ^ (j - i).val := by rw [sub_eq_add_neg, add_comm]
          | xa i =>
            cases y with
            | a j =>
              change b * a ^ (i + j).val = (b * a ^ i.val) * a ^ j.val
              rw [mul_assoc, hpow_add]
            | xa j =>
              change a ^ ((2 : ZMod 4) + j - i).val = (b * a ^ i.val) * (b * a ^ j.val)
              have hinv_ba : a ^ i.val * b = b * a ^ (-i).val := by
                have := hba_zmod (-i)
                simp only [neg_neg] at this
                exact this.symm
              symm
              calc (b * a ^ i.val) * (b * a ^ j.val)
                  = b * (a ^ i.val * b) * a ^ j.val := by group
                _ = (b * b) * (a ^ (-i).val * a ^ j.val) := by rw [hinv_ba]; group
                _ = a ^ (2 : ZMod 4).val * a ^ (-i + j).val := by
                  rw [hb2_a2, hpow_add]; rfl
                _ = a ^ ((2 : ZMod 4) + (-i + j)).val := by rw [hpow_add]
                _ = a ^ ((2 : ZMod 4) + j - i).val := by ring_nf }
    have hinj : Function.Injective φ := by
      intro x y hxy
      cases x with
      | a i =>
        cases y with
        | a j => exact congrArg QuaternionGroup.a (hpow_inj i j hxy)
        | xa j =>
          exfalso
          have hxy' : a ^ i.val = b * a ^ j.val := hxy
          have hb_mem : b ∈ H := by
            have : b = a ^ i.val * (a ^ j.val)⁻¹ := by
              calc b = (b * a ^ j.val) * (a ^ j.val)⁻¹ := by group
                _ = a ^ i.val * (a ^ j.val)⁻¹ := by rw [← hxy']
            rw [this]
            exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
              (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _))
          exact hbH hb_mem
      | xa i =>
        cases y with
        | a j =>
          exfalso
          have hxy' : b * a ^ i.val = a ^ j.val := hxy
          have hb_mem : b ∈ H := by
            have : b = a ^ j.val * (a ^ i.val)⁻¹ := by
              calc b = (b * a ^ i.val) * (a ^ i.val)⁻¹ := by group
                _ = a ^ j.val * (a ^ i.val)⁻¹ := by rw [hxy']
            rw [this]
            exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
              (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _))
          exact hbH hb_mem
        | xa j =>
          exact congrArg QuaternionGroup.xa (hpow_inj i j (mul_left_cancel hxy))
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hinj, by rw [QuaternionGroup.card, hcard8]⟩
    exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩

/-! #### Order 60 Non-Solvable Lower Bound & Uniqueness of `A_5` -/

lemma perm_fin4_solvable : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  have hS4 : derivedSeries (Equiv.Perm (Fin 4)) 3 = ⊥ := by
    let V4 : Subgroup (Equiv.Perm (Fin 4)) :=
      { carrier := {σ | σ = 1 ∨ σ = c[0, 1] * c[2, 3] ∨ σ = c[0, 2] * c[1, 3] ∨ σ = c[0, 3] * c[1, 2]}
        mul_mem' := by intro a b ha hb; revert a b ha hb; decide
        one_mem' := Or.inl rfl
        inv_mem' := by intro a ha; revert a ha; decide }
    have h1 : derivedSeries (Equiv.Perm (Fin 4)) 1 ≤ alternatingGroup (Fin 4) := by
      rw [derivedSeries_one, commutator, Subgroup.commutator_le]
      intro a _ b _
      change Equiv.Perm.sign (a * b * a⁻¹ * b⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [mul_comm (Equiv.Perm.sign a)]; group
    have h2 : derivedSeries (Equiv.Perm (Fin 4)) 2 ≤ V4 := by
      rw [derivedSeries_succ]
      refine le_trans (Subgroup.commutator_mono h1 h1) ?_
      rw [Subgroup.commutator_le]
      intro a ha b hb
      change (a * b * a⁻¹ * b⁻¹) ∈ V4
      have hdec : ∀ x y : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 → Equiv.Perm.sign y = 1 →
          x * y * x⁻¹ * y⁻¹ = 1 ∨ x * y * x⁻¹ * y⁻¹ = c[0, 1] * c[2, 3] ∨
          x * y * x⁻¹ * y⁻¹ = c[0, 2] * c[1, 3] ∨ x * y * x⁻¹ * y⁻¹ = c[0, 3] * c[1, 2] := by
        decide
      exact hdec a b (Equiv.Perm.mem_alternatingGroup.mp ha) (Equiv.Perm.mem_alternatingGroup.mp hb)
    have h3 : derivedSeries (Equiv.Perm (Fin 4)) 3 ≤ ⊥ := by
      rw [derivedSeries_succ]
      refine le_trans (Subgroup.commutator_mono h2 h2) ?_
      rw [Subgroup.commutator_le]
      intro a ha b hb
      change a * b * a⁻¹ * b⁻¹ = 1
      have hdec : ∀ x y : Equiv.Perm (Fin 4),
          (x = 1 ∨ x = c[0, 1] * c[2, 3] ∨ x = c[0, 2] * c[1, 3] ∨ x = c[0, 3] * c[1, 2]) →
          (y = 1 ∨ y = c[0, 1] * c[2, 3] ∨ y = c[0, 2] * c[1, 3] ∨ y = c[0, 3] * c[1, 2]) →
          x * y * x⁻¹ * y⁻¹ = 1 := by decide
      exact hdec a b ha hb
    exact le_bot_iff.mp h3
  exact ⟨⟨3, hS4⟩⟩

lemma simple_nonabelian_index_ge_five {S : Type*} [Group S] [Fintype S] [IsSimpleGroup S]
    (hna : ¬ IsAbelianGroup S) (H : Subgroup S) (hH : H ≠ ⊤) : 5 ≤ H.index := by
  classical
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card (S ⧸ H) ≤ 4 := by
    have : Nat.card (S ⧸ H) = H.index := rfl
    rw [Nat.card_eq_fintype_card] at this
    omega
  let φ := MulAction.toPermHom S (S ⧸ H)
  have hker_le : φ.ker ≤ H := by
    intro g hg
    have h1 : φ g (QuotientGroup.mk (1 : S)) = QuotientGroup.mk (1 : S) := by
      rw [MonoidHom.mem_ker.mp hg]; rfl
    change QuotientGroup.mk (g * 1) = (QuotientGroup.mk (1 : S) : S ⧸ H) at h1
    rw [mul_one, QuotientGroup.eq] at h1
    simpa using h1
  have hker_bot : φ.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with hb | ht
    · exact hb
    · exfalso; exact hH (top_unique (ht ▸ hker_le))
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  let e : (S ⧸ H) ↪ Fin 4 :=
    (Fintype.equivFin (S ⧸ H)).toEmbedding.trans (Fin.castLEEmb hcard)
  let ψ : Equiv.Perm (S ⧸ H) →* Equiv.Perm (Fin 4) := Equiv.Perm.viaEmbeddingHom e
  have hψ_inj : Function.Injective ψ := Equiv.Perm.viaEmbeddingHom_injective e
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) := perm_fin4_solvable
  have : Group.IsSolvable (Equiv.Perm (S ⧸ H)) := isSolvable_of_injective_hom ψ hψ_inj
  have hS_solv : Group.IsSolvable S := isSolvable_of_injective_hom φ hinj
  have hS_perf : commutator S = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator S) with hb | ht
    · exfalso; apply hna; intro x y
      have hmem : x * y * x⁻¹ * y⁻¹ ∈ (⊥ : Subgroup S) := hb ▸ comm_mem_commutator x y
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = 1 * (y * x) := by rw [hmem]
        _ = y * x := one_mul _
    · exact ht
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne S
  exact hne ((eq_one_of_perfect_solvable hS_perf hS_solv s₁).trans
    (eq_one_of_perfect_solvable hS_perf hS_solv s₂).symm)

lemma simple_nonabelian_index_five_iso_A5 {S : Type*} [Group S] [Fintype S] [IsSimpleGroup S]
    (hna : ¬ IsAbelianGroup S) (hcard60 : Fintype.card S = 60)
    (H : Subgroup S) (hidx5 : H.index = 5) : Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  classical
  have hHne : H ≠ ⊤ := by
    intro ht
    have := Subgroup.index_top (G := S)
    rw [ht] at hidx5
    omega
  have hcard5 : Fintype.card (S ⧸ H) = 5 := by
    have : Nat.card (S ⧸ H) = H.index := rfl
    rw [Nat.card_eq_fintype_card] at this
    omega
  let e5 : (S ⧸ H) ≃ Fin 5 := Fintype.equivFinOfCardEq hcard5
  let φ : S →* Equiv.Perm (Fin 5) :=
    (permCongrMulEquiv e5).toMonoidHom.comp (MulAction.toPermHom S (S ⧸ H))
  have hker_le : φ.ker ≤ H := by
    intro g hg
    have h1 : φ g (e5 (QuotientGroup.mk 1)) = e5 (QuotientGroup.mk 1) := by
      rw [MonoidHom.mem_ker.mp hg]; rfl
    simp only [φ, permCongrMulEquiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_mk, Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
    have h2 := e5.injective h1
    change QuotientGroup.mk (g * 1) = (QuotientGroup.mk (1 : S) : S ⧸ H) at h2
    rw [mul_one, QuotientGroup.eq] at h2
    simpa using h2
  have hker_bot : φ.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with hb | ht
    · exact hb
    · exfalso; exact hHne (top_unique (ht ▸ hker_le))
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  have hS_perf : commutator S = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator S) with hb | ht
    · exfalso; apply hna; intro x y
      have hmem : x * y * x⁻¹ * y⁻¹ ∈ (⊥ : Subgroup S) := hb ▸ comm_mem_commutator x y
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = 1 * (y * x) := by rw [hmem]
        _ = y * x := one_mul _
    · exact ht
  have hrange : ∀ s : S, φ s ∈ alternatingGroup (Fin 5) := by
    intro s
    have hs1 : Equiv.Perm.sign (φ s) = 1 :=
      hom_eq_one_of_perfect_abelian hS_perf (fun a b => mul_comm a b)
        (Equiv.Perm.sign.comp φ) s
    exact Equiv.Perm.mem_alternatingGroup.mpr hs1
  let ψ : S →* alternatingGroup (Fin 5) := φ.codRestrict (alternatingGroup (Fin 5)) hrange
  have hψ_inj : Function.Injective ψ := fun x y h => hinj (congrArg Subtype.val h)
  have hcard_A5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by decide
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard60.trans hcard_A5.symm⟩
  exact ⟨MulEquiv.ofBijective ψ hbij⟩

/-- Decidable prime-power check for `n < 60`. -/
def isPrimePowerLt60 (n : ℕ) : Bool :=
  (List.range 60).any fun p =>
    (Nat.Prime p) && (List.range 7).any fun k => n == p ^ k

/-- Decidable Sylow index-`≥ 5` check for `n < 60`. -/
def sylowFilterLt60 (n : ℕ) : Bool :=
  (List.range 60).all fun p =>
    !(Nat.Prime p && (p ∣ n)) ||
    (List.range (n + 1)).any fun d =>
      decide (5 ≤ d ∧ d ∣ n ∧ d % p = 1 ∧ Nat.Coprime d p)

lemma sylow_filter_lt_60_bool :
    ∀ n : Fin 60, 1 < n.val → sylowFilterLt60 n.val = true →
      isPrimePowerLt60 n.val = true ∨ n.val = 30 ∨ n.val = 56 := by
  decide

lemma sylow_filter_lt_60 {n : ℕ} (hn : n < 60) (h1 : 1 < n)
    (h : ∀ p : ℕ, p < 60 → Nat.Prime p → p ∣ n →
      ∃ d : ℕ, d ≤ n ∧ 5 ≤ d ∧ d ∣ n ∧ d % p = 1 ∧ Nat.Coprime d p) :
    (∃ p k : ℕ, Nat.Prime p ∧ n = p ^ k) ∨ n = 30 ∨ n = 56 := by
  have hok : sylowFilterLt60 n = true := by
    simp only [sylowFilterLt60, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq,
      List.any_eq_true]
    intro p hp
    by_cases hpd : Nat.Prime p ∧ p ∣ n
    · right
      obtain ⟨d, hdle, h5, hdn, hmod, hcop⟩ := h p hp hpd.1 hpd.2
      exact ⟨d, Nat.lt_succ_of_le hdle, h5, hdn, hmod, hcop⟩
    · left
      by_cases hpr : Nat.Prime p
      · right; exact fun hd => hpd ⟨hpr, hd⟩
      · left; exact hpr
  rcases sylow_filter_lt_60_bool ⟨n, hn⟩ h1 hok with hpp | h30 | h56
  · left
    simp only [isPrimePowerLt60, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hpp
    obtain ⟨p, _, hp, k, _, heq⟩ := hpp
    exact ⟨p, k, hp, heq⟩
  · exact Or.inr (Or.inl h30)
  · exact Or.inr (Or.inr h56)

/-- Count elements of prime order `p` across `n_p` distinct Sylow `p`-subgroups of prime order `p`. -/
lemma card_prime_sylow_elements {S : Type*} [Group S] [Fintype S] {p : ℕ} [Fact p.Prime]
    (hcard_P : ∀ P : Sylow p S, Nat.card P = p) :
    Nat.card (Sylow p S) * (p - 1) ≤ Nat.card { x : S // orderOf x = p } := by
  classical
  have hcard_P' : ∀ P : Sylow p S, Fintype.card P = p := fun P => by
    rw [← Nat.card_eq_fintype_card]; exact hcard_P P
  have hord : ∀ (P : Sylow p S) (x : P), x.1 ≠ 1 → orderOf x.1 = p := by
    intro P x hx1
    have hdvd : orderOf x.1 ∣ p := by
      have h1 : orderOf x ∣ Fintype.card P := orderOf_dvd_card
      rw [← Subgroup.orderOf_coe, hcard_P' P] at h1
      exact h1
    rcases (Nat.dvd_prime Fact.out).mp hdvd with h1 | hp
    · exact absurd (orderOf_eq_one_iff.mp h1) hx1
    · exact hp
  let f : (Σ P : Sylow p S, { x : P // x.1 ≠ 1 }) → { x : S // orderOf x = p } :=
    fun ⟨P, ⟨x, hx⟩⟩ => ⟨x.1, hord P x hx⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ hfeq
    have hval : x₁.1 = x₂.1 := congrArg Subtype.val hfeq
    have hPeq : P₁ = P₂ := by
      have hle1 : Subgroup.zpowers x₁.1 ≤ P₁.toSubgroup := Subgroup.zpowers_le.mpr x₁.2
      have hle2 : Subgroup.zpowers x₁.1 ≤ P₂.toSubgroup := Subgroup.zpowers_le.mpr (hval ▸ x₂.2)
      have hcz : Nat.card (Subgroup.zpowers x₁.1) = p := by
        rw [Nat.card_zpowers, hord P₁ x₁ hx₁]
      have h1 : Subgroup.zpowers x₁.1 = P₁.toSubgroup :=
        subgroup_eq_of_le_of_natCard_ge hle1 (by rw [hcz, hcard_P P₁])
      have h2 : Subgroup.zpowers x₁.1 = P₂.toSubgroup :=
        subgroup_eq_of_le_of_natCard_ge hle2 (by rw [hcz, hcard_P P₂])
      exact Sylow.ext (h1.symm.trans h2)
    subst hPeq
    congr 1
    exact Subtype.ext (Subtype.ext hval)
  have hle := Fintype.card_le_of_injective f hf_inj
  have hfib : ∀ P : Sylow p S, Fintype.card { x : P // x.1 ≠ 1 } = p - 1 := by
    intro P
    have h := Fintype.card_subtype_compl (fun x : P => x = 1)
    have h1 : Fintype.card { x : P // x = 1 } = 1 := Fintype.card_unique
    have h2 : Fintype.card { x : P // x.1 ≠ 1 } = Fintype.card { x : P // x ≠ 1 } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
        constructor <;> intro h hx <;> apply h <;> [exact congrArg Subtype.val hx; exact Subtype.ext hx])
    have hP : Fintype.card ↥P = p := by
      rw [← Nat.card_eq_fintype_card]; exact hcard_P P
    rw [h2, h, h1, hP]
  have hcard_dom : Fintype.card (Σ P : Sylow p S, { x : P // x.1 ≠ 1 }) =
      Fintype.card (Sylow p S) * (p - 1) := by
    rw [Fintype.card_sigma]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- Helper: exact prime-power multiplicity for concrete integers `30, 56, 60`. -/
lemma fact_30_5 : (30 : ℕ).factorization 5 = 1 := by
  rw [show (30 : ℕ) = 6 * 5 by norm_num, Nat.factorization_mul (by decide) (by decide)]
  simp [Nat.Prime.factorization_self Nat.prime_five,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 ∣ 6))]

lemma fact_30_3 : (30 : ℕ).factorization 3 = 1 := by
  rw [show (30 : ℕ) = 10 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide)]
  simp [Nat.Prime.factorization_self Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 10))]

lemma fact_56_7 : (56 : ℕ).factorization 7 = 1 := by
  have h7 : Nat.Prime 7 := by decide
  rw [show (56 : ℕ) = 8 * 7 by norm_num, Nat.factorization_mul (by decide) (by decide)]
  simp [Nat.Prime.factorization_self h7,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (7 ∣ 8))]

lemma fact_56_2 : (56 : ℕ).factorization 2 = 3 := by
  have h8 : (8 : ℕ).factorization 2 = 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  rw [show (56 : ℕ) = 8 * 7 by norm_num, Nat.factorization_mul (by decide) (by decide)]
  simp [h8, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 ∣ 7))]

lemma fact_60_2 : (60 : ℕ).factorization 2 = 2 := by
  have h4 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  rw [show (60 : ℕ) = 4 * 15 by norm_num, Nat.factorization_mul (by decide) (by decide)]
  simp [h4, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 ∣ 15))]

lemma fact_60_5 : (60 : ℕ).factorization 5 = 1 := by
  rw [show (60 : ℕ) = 12 * 5 by norm_num, Nat.factorization_mul (by decide) (by decide)]
  simp [Nat.Prime.factorization_self Nat.prime_five,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 ∣ 12))]

/-- Every non-abelian finite simple group has order `≥ 60`, and if `|S| = 60` then `S ≃* A_5`. -/
theorem simple_nonabelian_card_ge_60_and_A5 (S : Type) [Group S] [Fintype S] [IsSimpleGroup S]
    (hna : ¬ IsAbelianGroup S) :
    60 ≤ Fintype.card S ∧ (Fintype.card S = 60 → Nonempty (S ≃* alternatingGroup (Fin 5))) := by
  classical
  have hnot_pp : ∀ p k : ℕ, Nat.Prime p → Fintype.card S ≠ p ^ k := by
    intro p k hp hcard
    have : Fact p.Prime := ⟨hp⟩
    have hpg : IsPGroup p S := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card]; exact hcard)
    have hZne : Subgroup.center S ≠ ⊥ := by
      have hnt : Nontrivial (Subgroup.center S) := hpg.center_nontrivial
      intro hb
      obtain ⟨a, b, hab⟩ := exists_pair_ne (Subgroup.center S)
      have ha : a.1 = 1 := by simpa [hb] using a.2
      have hb' : b.1 = 1 := by simpa [hb] using b.2
      exact hab (Subtype.ext (ha.trans hb'.symm))
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with hb | ht
    · exact hZne hb
    · apply hna; intro x y
      have hx : x ∈ Subgroup.center S := by rw [ht]; trivial
      exact (Subgroup.mem_center_iff.mp hx y).symm
  have hsylow_ge5 : ∀ p : ℕ, (hp : Nat.Prime p) → p ∣ Fintype.card S →
      letI : Fact p.Prime := ⟨hp⟩
      5 ≤ Nat.card (Sylow p S) ∧
      Nat.card (Sylow p S) ∣ Fintype.card S ∧
      Nat.card (Sylow p S) % p = 1 ∧
      Nat.Coprime (Nat.card (Sylow p S)) p := by
    intro p hp hdvd
    let _ : Fact p.Prime := ⟨hp⟩
    let P : Sylow p S := Classical.arbitrary (Sylow p S)
    have hcard_idx : Nat.card (Sylow p S) = (Subgroup.normalizer (P : Set S)).index :=
      Sylow.card_eq_index_normalizer P
    have hnorm_ne : Subgroup.normalizer (P : Set S) ≠ ⊤ := by
      intro ht
      have : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp ht
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | hPt
      · have hPcard := P.card_eq_multiplicity
        have hpos : 0 < (Fintype.card S).factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp Fintype.card_ne_zero hdvd
        have hgt1 : 1 < Nat.card P := by
          rw [hPcard, Nat.card_eq_fintype_card]
          exact one_lt_pow₀ hp.one_lt (by omega)
        have hP1 : Nat.card P = 1 := by rw [hb]; simp
        omega
      · have hPcard := P.card_eq_multiplicity
        have hSeq : Nat.card P = Fintype.card S := by
          rw [hPt]; simp [Nat.card_eq_fintype_card]
        rw [Nat.card_eq_fintype_card (α := S)] at hPcard
        exact hnot_pp p ((Fintype.card S).factorization p) hp (hSeq.symm.trans hPcard)
    have hge5 : 5 ≤ Nat.card (Sylow p S) := by
      rw [hcard_idx]; exact simple_nonabelian_index_ge_five hna _ hnorm_ne
    have hmod1 : Nat.card (Sylow p S) % p = 1 := by
      have h := card_sylow_modEq_one p S
      rw [Nat.card_eq_fintype_card]
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using h
    have hdvdS : Nat.card (Sylow p S) ∣ Fintype.card S := by
      rw [hcard_idx]
      have h := Subgroup.index_dvd_card (Subgroup.normalizer (P : Set S))
      simpa [Nat.card_eq_fintype_card] using h
    have hcop : Nat.Coprime (Nat.card (Sylow p S)) p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have : Nat.card (Sylow p S) % p = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
    exact ⟨hge5, hdvdS, hmod1, hcop⟩
  have hge60 : 60 ≤ Fintype.card S := by
    by_contra hlt
    push Not at hlt
    have h1lt : 1 < Fintype.card S := by
      have := (min_nonabelian_order_and_S3 S hna).1; omega
    have hfilt := sylow_filter_lt_60 hlt h1lt (by
      intro p _ hp hdvd
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨h5, hd, hm, hc⟩ := hsylow_ge5 p hp hdvd
      exact ⟨Nat.card (Sylow p S), Nat.le_of_dvd Fintype.card_pos hd, h5, hd, hm, hc⟩)
    rcases hfilt with ⟨p, k, hp, hpk⟩ | h30 | h56
    · exact hnot_pp p k hp hpk
    · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨h5_ge, h5_dvd, h5_mod, _⟩ := hsylow_ge5 5 Nat.prime_five (by omega)
      obtain ⟨h3_ge, h3_dvd, h3_mod, _⟩ := hsylow_ge5 3 Nat.prime_three (by omega)
      have hn5 : 6 ≤ Nat.card (Sylow 5 S) := by
        have hle := Nat.le_of_dvd (by omega) (h30 ▸ h5_dvd); omega
      have hn3 : 10 ≤ Nat.card (Sylow 3 S) := by
        have hd30 : Nat.card (Sylow 3 S) ∣ 30 := h30 ▸ h3_dvd
        have hle := Nat.le_of_dvd (by decide) hd30
        interval_cases h : Nat.card (Sylow 3 S) <;> simp_all
      have hc5 : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P => by
        have h := P.card_eq_multiplicity
        rw [Nat.card_eq_fintype_card (α := S), h30, fact_30_5] at h
        simpa using h
      have hc3 : ∀ P : Sylow 3 S, Nat.card P = 3 := fun P => by
        have h := P.card_eq_multiplicity
        rw [Nat.card_eq_fintype_card (α := S), h30, fact_30_3] at h
        simpa using h
      have he5 := card_prime_sylow_elements (S := S) (p := 5) hc5
      have he3 := card_prime_sylow_elements (S := S) (p := 3) hc3
      let A5 : Finset S := Finset.univ.filter fun x => orderOf x = 5
      let A3 : Finset S := Finset.univ.filter fun x => orderOf x = 3
      have hdisj : Disjoint A5 A3 := by
        rw [Finset.disjoint_left]
        intro x hx5 hx3
        simp only [A5, A3, Finset.mem_filter, Finset.mem_univ, true_and] at hx5 hx3
        omega
      have hsum : A5.card + A3.card ≤ Fintype.card S := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hA5 : A5.card = Nat.card { x : S // orderOf x = 5 } := by
        rw [Nat.card_eq_fintype_card]; simp [A5, Fintype.card_subtype]
      have hA3 : A3.card = Nat.card { x : S // orderOf x = 3 } := by
        rw [Nat.card_eq_fintype_card]; simp [A3, Fintype.card_subtype]
      omega
    · have : Fact (Nat.Prime 7) := ⟨by decide⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨h7_ge, h7_dvd, h7_mod, _⟩ := hsylow_ge5 7 (by decide) (by omega)
      obtain ⟨h2_ge, _, _, _⟩ := hsylow_ge5 2 Nat.prime_two (by omega)
      have hn7 : 8 ≤ Nat.card (Sylow 7 S) := by
        have hle := Nat.le_of_dvd (by omega) (h56 ▸ h7_dvd); omega
      have hc7 : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P => by
        have h := P.card_eq_multiplicity
        rw [Nat.card_eq_fintype_card (α := S), h56, fact_56_7] at h
        simpa using h
      have he7 := card_prime_sylow_elements (S := S) (p := 7) hc7
      have htwo : 1 < Fintype.card (Sylow 2 S) := by rw [← Nat.card_eq_fintype_card]; omega
      obtain ⟨P₁, P₂, hneP⟩ := Fintype.exists_pair_of_one_lt_card htwo
      have hc2 : ∀ P : Sylow 2 S, Nat.card P = 8 := fun P => by
        have h0 := P.card_eq_multiplicity
        rw [Nat.card_eq_fintype_card (α := S), h56, fact_56_2] at h0
        simpa using h0
      have hc2' : ∀ P : Sylow 2 S, Fintype.card P = 8 := fun P => by
        rw [← Nat.card_eq_fintype_card]; exact hc2 P
      have hnot_sub : ∃ y : S, y ∈ P₂ ∧ y ∉ P₁ := by
        by_contra h
        push Not at h
        have hle : P₂.toSubgroup ≤ P₁.toSubgroup := fun y hy => h y hy
        exact hneP (Sylow.ext (subgroup_eq_of_le_of_natCard_ge hle (by rw [hc2 P₁, hc2 P₂])).symm)
      obtain ⟨y, hy2, hy1⟩ := hnot_sub
      let A7 : Finset S := Finset.univ.filter fun x => orderOf x = 7
      let B : Finset S := insert y (Finset.univ.filter fun x => x ∈ P₁)
      have hdisj : Disjoint A7 B := by
        rw [Finset.disjoint_left]
        intro x hx7 hxB
        simp only [A7, B, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and] at hx7 hxB
        rcases hxB with rfl | hx1
        · have hdvd : orderOf (⟨x, hy2⟩ : P₂) ∣ Fintype.card P₂ := orderOf_dvd_card
          rw [← Subgroup.orderOf_coe, hc2' P₂, hx7] at hdvd; omega
        · have hdvd : orderOf (⟨x, hx1⟩ : P₁) ∣ Fintype.card P₁ := orderOf_dvd_card
          rw [← Subgroup.orderOf_coe, hc2' P₁, hx7] at hdvd; omega
      have hBcard : B.card = 9 := by
        rw [Finset.card_insert_of_notMem (by simp [hy1])]
        have hf : (Finset.univ.filter fun x : S => x ∈ P₁).card = 8 := by
          rw [← Fintype.card_subtype]; exact hc2' P₁
        omega
      have hsum : A7.card + B.card ≤ Fintype.card S := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hA7 : A7.card = Nat.card { x : S // orderOf x = 7 } := by
        rw [Nat.card_eq_fintype_card]; simp [A7, Fintype.card_subtype]
      omega
  refine ⟨hge60, ?_⟩
  intro hcard60
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨h2_ge, h2_dvd, h2_mod, h2_cop⟩ := hsylow_ge5 2 Nat.prime_two (by omega)
  obtain ⟨h5_ge, h5_dvd, h5_mod, _⟩ := hsylow_ge5 5 Nat.prime_five (by omega)
  have h2_le15 : Nat.card (Sylow 2 S) ∣ 15 := by
    have h60 : Fintype.card S = 4 * 15 := by omega
    rw [h60] at h2_dvd
    have hcop4 : Nat.Coprime (Nat.card (Sylow 2 S)) 4 := h2_cop.pow_right 2
    exact hcop4.dvd_of_dvd_mul_left h2_dvd
  have hn2_cases : Nat.card (Sylow 2 S) = 5 ∨ Nat.card (Sylow 2 S) = 15 := by
    have hle := Nat.le_of_dvd (by decide) h2_le15
    interval_cases h : Nat.card (Sylow 2 S) <;> simp_all
  rcases hn2_cases with hn2_5 | hn2_15
  · let P : Sylow 2 S := Classical.arbitrary (Sylow 2 S)
    have hidx5 : (Subgroup.normalizer (P : Set S)).index = 5 := by
      rw [← Sylow.card_eq_index_normalizer, hn2_5]
    exact simple_nonabelian_index_five_iso_A5 hna hcard60 _ hidx5
  · have hc2 : ∀ P : Sylow 2 S, Nat.card P = 4 := fun P => by
      have h0 := P.card_eq_multiplicity
      rw [Nat.card_eq_fintype_card (α := S), hcard60, fact_60_2] at h0
      simpa using h0
    have hc2' : ∀ P : Sylow 2 S, Fintype.card P = 4 := fun P => by
      rw [← Nat.card_eq_fintype_card]; exact hc2 P
    have hc5 : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P => by
      have h0 := P.card_eq_multiplicity
      rw [Nat.card_eq_fintype_card (α := S), hcard60, fact_60_5] at h0
      simpa using h0
    have hn5 : 6 ≤ Nat.card (Sylow 5 S) := by
      have hle := Nat.le_of_dvd (by omega) (hcard60 ▸ h5_dvd); omega
    have hex_inter : ∃ P₁ P₂ : Sylow 2 S, P₁ ≠ P₂ ∧ ∃ z : S, z ≠ 1 ∧ z ∈ P₁ ∧ z ∈ P₂ := by
      by_contra htriv
      push Not at htriv
      let f2 : (Σ P : Sylow 2 S, { x : P // x.1 ≠ 1 }) → { x : S // orderOf x ≠ 5 } :=
        fun ⟨P, ⟨x, hx⟩⟩ => ⟨x.1, by
          intro h5
          have hdvd : orderOf x ∣ Fintype.card P := orderOf_dvd_card
          rw [← Subgroup.orderOf_coe, hc2' P, h5] at hdvd; omega⟩
      have hf2_inj : Function.Injective f2 := by
        rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ heq
        have hval : x₁.1 = x₂.1 := congrArg Subtype.val heq
        have hPeq : P₁ = P₂ := by
          by_contra hne
          exact htriv P₁ P₂ hne x₁.1 hx₁ x₁.2 (hval ▸ x₂.2)
        subst hPeq
        congr 1; exact Subtype.ext (Subtype.ext hval)
      have hle2 := Fintype.card_le_of_injective f2 hf2_inj
      have hfib : ∀ P : Sylow 2 S, Fintype.card { x : P // x.1 ≠ 1 } = 3 := by
        intro P
        have h := Fintype.card_subtype_compl (fun x : P => x = 1)
        have h1 : Fintype.card { x : P // x = 1 } = 1 := Fintype.card_unique
        have h2 : Fintype.card { x : P // x.1 ≠ 1 } = Fintype.card { x : P // x ≠ 1 } :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
            constructor <;> intro h hx <;> apply h <;> [exact congrArg Subtype.val hx; exact Subtype.ext hx])
        have hP : Fintype.card ↥P = 4 := by
          rw [← Nat.card_eq_fintype_card]; exact hc2 P
        rw [h2, h, h1, hP]
      have hdom2 : Fintype.card (Σ P : Sylow 2 S, { x : P // x.1 ≠ 1 }) = 45 := by
        rw [Fintype.card_sigma]
        simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Nat.card_eq_fintype_card, hn2_15]
      have he5 := card_prime_sylow_elements (S := S) (p := 5) hc5
      rw [Nat.card_eq_fintype_card (α := { x : S // orderOf x = 5 })] at he5
      have hcompl : Fintype.card { x : S // orderOf x ≠ 5 } =
          Fintype.card S - Fintype.card { x : S // orderOf x = 5 } :=
        Fintype.card_subtype_compl (fun x : S => orderOf x = 5)
      omega
    obtain ⟨P₁, P₂, hneP, z, hz1, hzP1, hzP2⟩ := hex_inter
    let C : Subgroup S := Subgroup.centralizer ({z} : Set S)
    have hP1_le_C : P₁.toSubgroup ≤ C := by
      have hP1_ab : IsAbelianGroup P₁ := abelian_of_card_four (hc2' P₁)
      intro x hx
      rw [Subgroup.mem_centralizer_iff]
      intro w hw; rcases Set.mem_singleton_iff.mp hw with rfl
      exact congrArg Subtype.val (hP1_ab ⟨w, hzP1⟩ ⟨x, hx⟩)
    have hP2_le_C : P₂.toSubgroup ≤ C := by
      have hP2_ab : IsAbelianGroup P₂ := abelian_of_card_four (hc2' P₂)
      intro x hx
      rw [Subgroup.mem_centralizer_iff]
      intro w hw; rcases Set.mem_singleton_iff.mp hw with rfl
      exact congrArg Subtype.val (hP2_ab ⟨w, hzP2⟩ ⟨x, hx⟩)
    have hCne : C ≠ ⊤ := by
      intro ht
      have hzZ : z ∈ Subgroup.center S := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hgC : g ∈ C := by rw [ht]; trivial
        exact (Subgroup.mem_centralizer_iff.mp hgC z rfl).symm
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with hb | hZt
      · exact hz1 (by simpa [hb] using hzZ)
      · apply hna; intro x y
        exact (Subgroup.mem_center_iff.mp (by rw [hZt]; trivial) y).symm
    have hC_gt4 : 4 < Nat.card C := by
      have hnot_sub : ∃ y : S, y ∈ P₂ ∧ y ∉ P₁ := by
        by_contra h; push Not at h
        have hle : P₂.toSubgroup ≤ P₁.toSubgroup := fun y hy => h y hy
        exact hneP (Sylow.ext (subgroup_eq_of_le_of_natCard_ge hle (by rw [hc2 P₁, hc2 P₂])).symm)
      obtain ⟨y, hy2, hy1⟩ := hnot_sub
      by_contra hle4
      have heq := subgroup_eq_of_le_of_natCard_ge hP1_le_C (by rw [hc2 P₁]; omega)
      have hyP1 : y ∈ P₁.toSubgroup := by rw [heq]; exact hP2_le_C hy2
      exact hy1 hyP1
    have h4_dvd_C : 4 ∣ Nat.card C := by
      have := Subgroup.card_dvd_of_le hP1_le_C
      rwa [hc2 P₁] at this
    have hC_dvd_60 : Nat.card C ∣ 60 := by
      have := Subgroup.card_subgroup_dvd_card C
      rwa [Nat.card_eq_fintype_card (α := S), hcard60] at this
    have hC_idx_ge5 : 5 ≤ C.index := simple_nonabelian_index_ge_five hna C hCne
    have hC_mul : Nat.card C * C.index = 60 := by
      have := Subgroup.card_mul_index C
      rw [Nat.card_eq_fintype_card (α := S), hcard60] at this
      exact this
    have hC_idx5 : C.index = 5 := by
      have hC_le12 : Nat.card C ≤ 12 := by nlinarith
      have hC_eq12 : Nat.card C = 12 := by
        interval_cases hc : Nat.card C <;> simp_all
      rw [hC_eq12] at hC_mul
      omega
    exact simple_nonabelian_index_five_iso_A5 hna hcard60 C hC_idx5

/-- **Universal Order-60 Non-Solvable Bound & Uniqueness of `A_5`** (for ANY finite group `Q`). -/
theorem min_nonsolvable_order_and_A5 (Q : Type) [Group Q] [Fintype Q] (hns : ¬ Group.IsSolvable Q) :
    60 ≤ Fintype.card Q ∧ (Fintype.card Q = 60 → Nonempty (Q ≃* alternatingGroup (Fin 5))) := by
  suffices h : ∀ n : ℕ, ∀ (G : Type) [Group G] [Fintype G],
      Fintype.card G = n → ¬ Group.IsSolvable G →
      60 ≤ n ∧ (n = 60 → Nonempty (G ≃* alternatingGroup (Fin 5))) from
    h (Fintype.card Q) Q rfl hns
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hGns
    classical
    by_cases hsimp : IsSimpleGroup G
    · have hGna : ¬ IsAbelianGroup G := by
        intro hab
        let _ : CommGroup G := { ‹Group G› with mul_comm := fun a b => hab a b }
        exact hGns inferInstance
      have ⟨h60, hiso⟩ := simple_nonabelian_card_ge_60_and_A5 G hGna
      rw [hcard] at h60 hiso
      exact ⟨h60, hiso⟩
    · have hnt : Nontrivial G := by
        by_contra htriv
        rw [not_nontrivial_iff_subsingleton] at htriv
        let _ : CommGroup G := { ‹Group G› with mul_comm := fun _ _ => Subsingleton.elim _ _ }
        exact hGns inferInstance
      obtain ⟨N, hNn, hNne_bot, hNne_top⟩ :
          ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra hall
        push Not at hall
        apply hsimp
        constructor
        intro N hNn
        by_cases hb : N = ⊥
        · exact Or.inl hb
        · exact Or.inr (hall N hNn hb)
      have : N.Normal := hNn
      have hmul : Fintype.card (G ⧸ N) * Fintype.card N = n := by
        have h0 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          hcard] at h0
        exact h0.symm
      have hN_gt1 : 1 < Fintype.card N := by
        by_contra hle1
        apply hNne_bot
        rw [eq_bot_iff]; intro x hx
        exact congrArg Subtype.val
          (Fintype.card_le_one_iff.mp (by omega : Fintype.card N ≤ 1) ⟨x, hx⟩ 1)
      have hQ_gt1 : 1 < Fintype.card (G ⧸ N) := by
        by_contra hle1
        apply hNne_top
        rw [eq_top_iff]; intro x _
        have hq1 : (QuotientGroup.mk x : G ⧸ N) = 1 :=
          Fintype.card_le_one_iff.mp (by omega : Fintype.card (G ⧸ N) ≤ 1) _ 1
        exact (QuotientGroup.eq_one_iff x).mp hq1
      have hN_lt : Fintype.card N < n := by nlinarith
      have hQ_lt : Fintype.card (G ⧸ N) < n := by nlinarith
      have hor : ¬ Group.IsSolvable N ∨ ¬ Group.IsSolvable (G ⧸ N) := by
        by_contra hboth
        push Not at hboth
        have : Group.IsSolvable N := hboth.1
        have : Group.IsSolvable (G ⧸ N) := hboth.2
        exact hGns (Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
          (by intro x hx; simpa using hx))
      rcases hor with hNns | hQns
      · have hN60 := (ih (Fintype.card N) hN_lt N rfl hNns).1
        have hgt60 : 60 < n := by nlinarith
        exact ⟨by omega, fun h => by omega⟩
      · have hQ60 := (ih (Fintype.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl hQns).1
        have hgt60 : 60 < n := by nlinarith
        exact ⟨by omega, fun h => by omega⟩

end UniversalBounds

/-! ### Part 2: Genus `g = 1` and Genus `g = 2` (`PopescuG2`) Realizations & `Q_8` Exclusion -/

section LowGenusRealizations

/-- Definitional view of `ZMod 0` as `ℤ`. -/
def z0Int : ZMod 0 ≃+ ℤ := AddEquiv.refl ℤ

lemma dihedral0_solvable : Group.IsSolvable (DihedralGroup 0) := by
  let R : Subgroup (DihedralGroup 0) :=
    { carrier := { x | ∃ i : ZMod 0, x = DihedralGroup.r i }
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
      one_mem' := ⟨0, rfl⟩
      inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩ }
  have hR_ab : ∀ x y : R, x * y = y * x := by
    rintro ⟨_, ⟨i, rfl⟩⟩ ⟨_, ⟨j, rfl⟩⟩
    apply Subtype.ext
    change DihedralGroup.r (i + j) = DihedralGroup.r (j + i)
    rw [add_comm]
  have hcomm_le : commutator (DihedralGroup 0) ≤ R := by
    rw [commutator, Subgroup.commutator_le]
    intro a _ b _
    change a * b * a⁻¹ * b⁻¹ ∈ R
    cases a with
    | r i =>
      cases b with
      | r j => exact ⟨i + j + (-i) + (-j), rfl⟩
      | sr j => exact ⟨j - (j - i + (-i)), rfl⟩
    | sr i =>
      cases b with
      | r j => exact ⟨i - (i + j) + (-j), rfl⟩
      | sr j => exact ⟨j - (i - (j - i)), rfl⟩
  have hder2 : derivedSeries (DihedralGroup 0) 2 = ⊥ := by
    rw [eq_bot_iff, derivedSeries_succ, derivedSeries_one]
    refine le_trans (Subgroup.commutator_mono hcomm_le hcomm_le) ?_
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have hab : a * b = b * a := congrArg Subtype.val (hR_ab ⟨a, ha⟩ ⟨b, hb⟩)
    simp [commutatorElement_def, hab]
  exact ⟨⟨2, hder2⟩⟩

lemma dihedral0_times_Z2_solvable :
    Group.IsSolvable (DihedralGroup 0 × Multiplicative (ZMod 2)) := by
  have : Group.IsSolvable (DihedralGroup 0) := dihedral0_solvable
  exact inferInstance

lemma dihedral0_times_Z2_surj_S3 :
    ∃ φ : DihedralGroup 0 × Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3),
      Function.Surjective φ := by
  let c : Equiv.Perm (Fin 3) := c[0, 1, 2]
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hs2 : s * s = 1 := by decide
  have hsc : s * c * s = c⁻¹ := by decide
  have hsc_zpow : ∀ k : ℤ, s * c ^ k = c ^ (-k) * s := by
    intro k
    have hconj : s * c * s⁻¹ = c⁻¹ := by
      have hs_inv : s⁻¹ = s := (eq_inv_of_mul_eq_one_left hs2).symm
      rw [hs_inv]; exact hsc
    have hz : s * c ^ k * s⁻¹ = (c⁻¹) ^ k := by
      rw [← conj_zpow, hconj]
    calc s * c ^ k = (s * c ^ k * s⁻¹) * s := by group
      _ = (c⁻¹) ^ k * s := by rw [hz]
      _ = c ^ (-k) * s := by rw [inv_zpow, zpow_neg]
  let f : DihedralGroup 0 →* Equiv.Perm (Fin 3) :=
    { toFun := fun g => match g with
        | DihedralGroup.r i => c ^ (z0Int i)
        | DihedralGroup.sr i => s * c ^ (z0Int i)
      map_one' := by change c ^ (0 : ℤ) = 1; simp
      map_mul' := by
        intro x y
        cases x with
        | r i =>
          cases y with
          | r j =>
            change c ^ (z0Int (i + j)) = c ^ (z0Int i) * c ^ (z0Int j)
            rw [map_add, zpow_add]
          | sr j =>
            change s * c ^ (z0Int (j - i)) = c ^ (z0Int i) * (s * c ^ (z0Int j))
            have hinv : c ^ (z0Int i) * s = s * c ^ (-z0Int i) := by
              have := hsc_zpow (-z0Int i); simp only [neg_neg] at this; exact this.symm
            symm
            calc c ^ (z0Int i) * (s * c ^ (z0Int j))
                = (c ^ (z0Int i) * s) * c ^ (z0Int j) := by group
              _ = s * (c ^ (-z0Int i) * c ^ (z0Int j)) := by rw [hinv]; group
              _ = s * c ^ (z0Int j - z0Int i) := by rw [← zpow_add, sub_eq_add_neg, add_comm]
              _ = s * c ^ (z0Int (j - i)) := by rw [map_sub]
        | sr i =>
          cases y with
          | r j =>
            change s * c ^ (z0Int (i + j)) = (s * c ^ (z0Int i)) * c ^ (z0Int j)
            rw [map_add, mul_assoc, ← zpow_add]
          | sr j =>
            change c ^ (z0Int (j - i)) = (s * c ^ (z0Int i)) * (s * c ^ (z0Int j))
            have hinv : c ^ (z0Int i) * s = s * c ^ (-z0Int i) := by
              have := hsc_zpow (-z0Int i); simp only [neg_neg] at this; exact this.symm
            symm
            calc (s * c ^ (z0Int i)) * (s * c ^ (z0Int j))
                = s * (c ^ (z0Int i) * s) * c ^ (z0Int j) := by group
              _ = (s * s) * (c ^ (-z0Int i) * c ^ (z0Int j)) := by rw [hinv]; group
              _ = c ^ (z0Int j - z0Int i) := by rw [hs2, one_mul, ← zpow_add, sub_eq_add_neg, add_comm]
              _ = c ^ (z0Int (j - i)) := by rw [map_sub] }
  refine ⟨f.comp (MonoidHom.fst _ _), ?_⟩
  intro σ
  have hmem : ∀ τ : Equiv.Perm (Fin 3),
      τ = 1 ∨ τ = c ∨ τ = c ^ (2 : ℤ) ∨ τ = s ∨ τ = s * c ∨ τ = s * c ^ (2 : ℤ) := by
    decide
  rcases hmem σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(DihedralGroup.r (z0Int.symm 0), 1), by change c ^ (0 : ℤ) = 1; simp⟩
  · exact ⟨(DihedralGroup.r (z0Int.symm 1), 1), by change c ^ (1 : ℤ) = c; simp⟩
  · exact ⟨(DihedralGroup.r (z0Int.symm 2), 1), by change c ^ (2 : ℤ) = c ^ (2 : ℤ); rfl⟩
  · exact ⟨(DihedralGroup.sr (z0Int.symm 0), 1), by change s * c ^ (0 : ℤ) = s; simp⟩
  · exact ⟨(DihedralGroup.sr (z0Int.symm 1), 1), by change s * c ^ (1 : ℤ) = s * c; simp⟩
  · exact ⟨(DihedralGroup.sr (z0Int.symm 2), 1), by change s * c ^ (2 : ℤ) = s * c ^ (2 : ℤ); rfl⟩

lemma dihedral0_times_Z2_surj_D8 :
    ∃ φ : DihedralGroup 0 × Multiplicative (ZMod 2) →* DihedralGroup 4,
      Function.Surjective φ := by
  let f : DihedralGroup 0 →* DihedralGroup 4 :=
    { toFun := fun g => match g with
        | DihedralGroup.r i => DihedralGroup.r (Int.cast (z0Int i))
        | DihedralGroup.sr i => DihedralGroup.sr (Int.cast (z0Int i))
      map_one' := by change DihedralGroup.r ((0 : ℤ) : ZMod 4) = 1; simp
      map_mul' := by
        intro x y
        cases x with
        | r i =>
          cases y with
          | r j =>
            change DihedralGroup.r ((z0Int (i + j) : ℤ) : ZMod 4) =
              DihedralGroup.r ((z0Int i : ℤ) : ZMod 4) * DihedralGroup.r ((z0Int j : ℤ) : ZMod 4)
            simp [map_add, Int.cast_add]
          | sr j =>
            change DihedralGroup.sr ((z0Int (j - i) : ℤ) : ZMod 4) =
              DihedralGroup.r ((z0Int i : ℤ) : ZMod 4) * DihedralGroup.sr ((z0Int j : ℤ) : ZMod 4)
            simp [map_sub, Int.cast_sub]
        | sr i =>
          cases y with
          | r j =>
            change DihedralGroup.sr ((z0Int (i + j) : ℤ) : ZMod 4) =
              DihedralGroup.sr ((z0Int i : ℤ) : ZMod 4) * DihedralGroup.r ((z0Int j : ℤ) : ZMod 4)
            simp [map_add, Int.cast_add]
          | sr j =>
            change DihedralGroup.r ((z0Int (j - i) : ℤ) : ZMod 4) =
              DihedralGroup.sr ((z0Int i : ℤ) : ZMod 4) * DihedralGroup.sr ((z0Int j : ℤ) : ZMod 4)
            simp [map_sub, Int.cast_sub] }
  refine ⟨f.comp (MonoidHom.fst _ _), ?_⟩
  intro y
  cases y with
  | r i =>
    exact ⟨(DihedralGroup.r (z0Int.symm (i.val : ℤ)), 1),
      by change DihedralGroup.r ((i.val : ℤ) : ZMod 4) = DihedralGroup.r i; simp⟩
  | sr i =>
    exact ⟨(DihedralGroup.sr (z0Int.symm (i.val : ℤ)), 1),
      by change DihedralGroup.sr ((i.val : ℤ) : ZMod 4) = DihedralGroup.sr i; simp⟩

lemma q8_involution_central :
    ∀ x : QuaternionGroup 2, x * x = 1 → ∀ y : QuaternionGroup 2, x * y = y * x := by
  decide

lemma dihedral0_times_Z2_no_Q8 (φ : DihedralGroup 0 × Multiplicative (ZMod 2) →* QuaternionGroup 2) :
    ¬ Function.Surjective φ := by
  intro hsurj
  have hs0 : φ (DihedralGroup.sr (0 : ZMod 0), 1) * φ (DihedralGroup.sr (0 : ZMod 0), 1) = 1 := by
    rw [← map_mul]
    have h1 : ((DihedralGroup.sr (0 : ZMod 0), (1 : Multiplicative (ZMod 2))) *
        (DihedralGroup.sr (0 : ZMod 0), (1 : Multiplicative (ZMod 2)))) = 1 := by
      ext <;> simp
    rw [h1, map_one]
  have hs1 : φ (DihedralGroup.sr (1 : ZMod 0), 1) * φ (DihedralGroup.sr (1 : ZMod 0), 1) = 1 := by
    rw [← map_mul]
    have h1 : ((DihedralGroup.sr (1 : ZMod 0), (1 : Multiplicative (ZMod 2))) *
        (DihedralGroup.sr (1 : ZMod 0), (1 : Multiplicative (ZMod 2)))) = 1 := by
      ext <;> simp
    rw [h1, map_one]
  have hz : φ (1, Multiplicative.ofAdd 1) * φ (1, Multiplicative.ofAdd 1) = 1 := by
    rw [← map_mul]
    have h1 : (((1 : DihedralGroup 0), Multiplicative.ofAdd (1 : ZMod 2)) *
        ((1 : DihedralGroup 0), Multiplicative.ofAdd (1 : ZMod 2))) = 1 := by
      ext
      · simp
      · change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = 1
        have : (1 : ZMod 2) + 1 = 0 := by decide
        rw [this]; rfl
    rw [h1, map_one]
  have hc0 := q8_involution_central _ hs0
  have hc1 := q8_involution_central _ hs1
  have hcz := q8_involution_central _ hz
  have hq8_ab : ∀ u v : QuaternionGroup 2, u * v = v * u := by
    intro u v
    obtain ⟨⟨g, z⟩, rfl⟩ := hsurj u
    have hcomm_g : ∀ d : DihedralGroup 0, φ (d, 1) * v = v * φ (d, 1) := by
      have hr1 : (DihedralGroup.r (1 : ZMod 0) : DihedralGroup 0) =
          DihedralGroup.sr (0 : ZMod 0) * DihedralGroup.sr (1 : ZMod 0) := by
        change DihedralGroup.r (1 : ZMod 0) = DihedralGroup.r ((1 : ZMod 0) - 0)
        simp
      have hcr1 : Commute (φ (DihedralGroup.r (1 : ZMod 0), 1)) v := by
        show φ (DihedralGroup.r (1 : ZMod 0), 1) * v = v * φ (DihedralGroup.r (1 : ZMod 0), 1)
        have hmul : (DihedralGroup.r (1 : ZMod 0), (1 : Multiplicative (ZMod 2))) =
            (DihedralGroup.sr (0 : ZMod 0), 1) * (DihedralGroup.sr (1 : ZMod 0), 1) := by
          ext; exact hr1; simp
        rw [hmul, map_mul]
        calc φ (DihedralGroup.sr 0, 1) * φ (DihedralGroup.sr 1, 1) * v
            = φ (DihedralGroup.sr 0, 1) * (v * φ (DihedralGroup.sr 1, 1)) := by
              rw [mul_assoc, hc1 v]
          _ = v * (φ (DihedralGroup.sr 0, 1) * φ (DihedralGroup.sr 1, 1)) := by
              rw [← mul_assoc, hc0 v, mul_assoc]
      have hcrk : ∀ k : ZMod 0, φ (DihedralGroup.r k, 1) * v = v * φ (DihedralGroup.r k, 1) := by
        intro k
        have hpow : (DihedralGroup.r k, (1 : Multiplicative (ZMod 2))) =
            (DihedralGroup.r (1 : ZMod 0), 1) ^ (z0Int k) := by
          ext
          · change DihedralGroup.r k = (DihedralGroup.r (1 : ZMod 0)) ^ (z0Int k)
            have hpow_z : ∀ m : ℤ,
                (DihedralGroup.r (1 : ZMod 0) : DihedralGroup 0) ^ m = DihedralGroup.r (z0Int.symm m) := by
              intro m; induction m using Int.induction_on with
              | zero => rfl
              | succ n ih =>
                rw [zpow_add, ih, zpow_one]
                change DihedralGroup.r (z0Int.symm (n : ℤ) + 1) = DihedralGroup.r (z0Int.symm ((n : ℤ) + 1))
                rfl
              | pred n ih =>
                rw [zpow_sub, ih, zpow_one]
                change DihedralGroup.r (z0Int.symm (-n : ℤ) + (-1)) =
                  DihedralGroup.r (z0Int.symm ((-n : ℤ) - 1))
                congr 1
            rw [hpow_z (z0Int k)]; rfl
          · simp
        rw [hpow, map_zpow]
        exact hcr1.zpow_left (z0Int k)
      intro d
      cases d with
      | r k => exact hcrk k
      | sr k =>
        have hmul : (DihedralGroup.sr k, (1 : Multiplicative (ZMod 2))) =
            (DihedralGroup.sr (0 : ZMod 0), 1) * (DihedralGroup.r k, 1) := by
          ext
          · change DihedralGroup.sr k = DihedralGroup.sr ((0 : ZMod 0) + k); simp
          · simp
        rw [hmul, map_mul]
        calc φ (DihedralGroup.sr 0, 1) * φ (DihedralGroup.r k, 1) * v
            = φ (DihedralGroup.sr 0, 1) * (v * φ (DihedralGroup.r k, 1)) := by
              rw [mul_assoc, hcrk k]
          _ = v * (φ (DihedralGroup.sr 0, 1) * φ (DihedralGroup.r k, 1)) := by
              rw [← mul_assoc, hc0 v, mul_assoc]
    have hsplit : (g, z) = (g, 1) * (1, z) := by ext <;> simp
    have hcomm_z : φ (1, z) * v = v * φ (1, z) := by
      have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases h2 (Multiplicative.toAdd z) with h0 | h1
      · have hz1 : z = 1 := Multiplicative.toAdd.injective (by simpa using h0)
        rw [hz1, show ((1 : DihedralGroup 0), (1 : Multiplicative (ZMod 2))) = 1 from rfl, map_one]
        simp
      · have hz1 : z = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective (by simpa using h1)
        rw [hz1]; exact hcz v
    rw [hsplit, map_mul]
    calc φ (g, 1) * φ (1, z) * v = φ (g, 1) * (v * φ (1, z)) := by rw [mul_assoc, hcomm_z]
      _ = v * (φ (g, 1) * φ (1, z)) := by rw [← mul_assoc, hcomm_g g, mul_assoc]
  exact (by decide : ¬ ∀ u v : QuaternionGroup 2, u * v = v * u) hq8_ab

/-- Helper to build homomorphisms out of `PopescuG2` that kill `a1, a2, d`. -/
def popescuLiftTwistTrivial {G : Type*} [Group G] (vo vt vr : G)
    (ho2 : vo ^ 2 = 1) (ht2 : vt ^ 2 = 1) (hr2 : vr ^ 2 = 1)
    (hot : vo * vt * vo * vt = vt * vo * vt * vo)
    (hre : vr * (vo * (vo * vt * vo) * vo⁻¹ * (vo * vt * vo)) =
      (vo * (vo * vt * vo) * vo⁻¹ * (vo * vt * vo)) * vr)
    (hbraid : vr * vt * vr = vt * vr * vt) :
    PopescuG2 →* G :=
  PresentedGroup.toGroup (f := fun g => match g with
    | .a1 => 1 | .a2 => 1 | .d => 1 | .o => vo | .t => vt | .r => vr) (by
    intro w hw
    change w ∈ popescuRelList at hw
    simp only [popescuRelList, popescuEWord, popescuZWord, fg, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    have ho2' : vo * vo = 1 := by simpa [sq] using ho2
    let f : PopescuGen → G := fun g => match g with
      | .a1 => 1 | .a2 => 1 | .d => 1 | .o => vo | .t => vt | .r => vr
    have hof : ∀ g : PopescuGen, FreeGroup.lift f (FreeGroup.of g) = f g := fun _ => by simp
    have ho2' : vo * vo = 1 := by simpa [sq] using ho2
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_mul, map_inv, map_pow, hof, f, one_mul, mul_one, inv_one, one_pow]
    all_goals first
      | exact ho2'
      | exact ht2
      | exact hr2
      | (rw [ho2]; group)
      | (rw [hot]; group)
      | (rw [hre]; group)
      | (rw [hbraid]; group)
      | group)

lemma popescu_surj_S3 :
    ∃ φ : PopescuG2 →* Equiv.Perm (Fin 3), Function.Surjective φ := by
  let vt : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let vr : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let φ : PopescuG2 →* Equiv.Perm (Fin 3) :=
    popescuLiftTwistTrivial (1 : Equiv.Perm (Fin 3)) vt vr
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨φ, ?_⟩
  have hgen : ∀ σ : Equiv.Perm (Fin 3),
      σ = 1 ∨ σ = vt ∨ σ = vr ∨ σ = vt * vr ∨ σ = vr * vt ∨ σ = vt * vr * vt := by decide
  intro σ
  rcases hgen σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨popescuGen .t, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  · exact ⟨popescuGen .r, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  · exact ⟨popescuGen .t * popescuGen .r, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  · exact ⟨popescuGen .r * popescuGen .t, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  · exact ⟨popescuGen .t * popescuGen .r * popescuGen .t,
      by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩

lemma popescu_surj_D8 :
    ∃ φ : PopescuG2 →* DihedralGroup 4, Function.Surjective φ := by
  let vo : DihedralGroup 4 := DihedralGroup.sr 1
  let vt : DihedralGroup 4 := DihedralGroup.sr 0
  let φ : PopescuG2 →* DihedralGroup 4 :=
    popescuLiftTwistTrivial vo vt vt
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨φ, ?_⟩
  have hgen : ∀ g : DihedralGroup 4,
      g = 1 ∨ g = vo ∨ g = vt ∨ g = vo * vt ∨ g = vt * vo ∨
      g = vo * vt * vo ∨ g = vt * vo * vt ∨ g = vo * vt * vo * vt := by decide
  intro g
  rcases hgen g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨popescuGen .o, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  · exact ⟨popescuGen .t, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  · exact ⟨popescuGen .o * popescuGen .t, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  · exact ⟨popescuGen .t * popescuGen .o, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  · exact ⟨popescuGen .o * popescuGen .t * popescuGen .o,
      by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  · exact ⟨popescuGen .t * popescuGen .o * popescuGen .t,
      by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  · exact ⟨popescuGen .o * popescuGen .t * popescuGen .o * popescuGen .t,
      by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩

lemma popescu_surj_A5 :
    ∃ φ : PopescuG2 →* alternatingGroup (Fin 5), Function.Surjective φ := by
  classical
  let vo : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let vt : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let vr : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 1 4 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let φ : PopescuG2 →* alternatingGroup (Fin 5) :=
    popescuLiftTwistTrivial vo vt vr
      (by apply Subtype.ext; decide) (by apply Subtype.ext; decide)
      (by apply Subtype.ext; decide) (by apply Subtype.ext; decide)
      (by apply Subtype.ext; decide) (by apply Subtype.ext; decide)
  refine ⟨φ, ?_⟩
  have hvo : vo ∈ φ.range := ⟨popescuGen .o, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  have hvt : vt ∈ φ.range := ⟨popescuGen .t, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  have hvr : vr ∈ φ.range := ⟨popescuGen .r, by simp [φ, popescuLiftTwistTrivial, popescuGen]⟩
  have h4 : 4 ∣ Nat.card φ.range := by
    let V : Subgroup (alternatingGroup (Fin 5)) := Subgroup.closure ({vo, vt} : Set _)
    have hV_le : V ≤ φ.range := by
      rw [Subgroup.closure_le]
      intro x hx; rcases hx with rfl | rfl <;> assumption
    have hV4 : Nat.card V = 4 := by
      have hmem : ∀ x : alternatingGroup (Fin 5),
          x ∈ V ↔ x = 1 ∨ x = vo ∨ x = vt ∨ x = vo * vt := by
        intro x
        constructor
        · intro hx
          refine Subgroup.closure_induction (p := fun y _ => y = 1 ∨ y = vo ∨ y = vt ∨ y = vo * vt)
            ?_ ?_ ?_ ?_ hx
          · rintro y (rfl | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · rintro a b _ _ ha hb
            rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
              first | (left; apply Subtype.ext; decide)
                    | (right; left; apply Subtype.ext; decide)
                    | (right; right; left; apply Subtype.ext; decide)
                    | (right; right; right; apply Subtype.ext; decide)
          · rintro a _ ha
            rcases ha with rfl | rfl | rfl | rfl <;>
              first | (left; apply Subtype.ext; decide)
                    | (right; left; apply Subtype.ext; decide)
                    | (right; right; left; apply Subtype.ext; decide)
                    | (right; right; right; apply Subtype.ext; decide)
        · rintro (rfl | rfl | rfl | rfl)
          · exact V.one_mem
          · exact Subgroup.subset_closure (Or.inl rfl)
          · exact Subgroup.subset_closure (Or.inr rfl)
          · exact V.mul_mem (Subgroup.subset_closure (Or.inl rfl))
              (Subgroup.subset_closure (Or.inr rfl))
      rw [Nat.card_eq_fintype_card]
      have hcard_eq : Fintype.card V =
          ({(1 : alternatingGroup (Fin 5)), vo, vt, vo * vt} : Finset _).card := by
        rw [Fintype.card_of_subtype ({1, vo, vt, vo * vt} : Finset _) (fun x => by
          simp [hmem x])]
      rw [hcard_eq]
      have h1 : (1 : alternatingGroup (Fin 5)) ≠ vo := fun h =>
        (by decide : (1 : Equiv.Perm (Fin 5)) ≠ vo.1) (congrArg Subtype.val h)
      have h2 : (1 : alternatingGroup (Fin 5)) ≠ vt := fun h =>
        (by decide : (1 : Equiv.Perm (Fin 5)) ≠ vt.1) (congrArg Subtype.val h)
      have h3 : (1 : alternatingGroup (Fin 5)) ≠ vo * vt := fun h =>
        (by decide : (1 : Equiv.Perm (Fin 5)) ≠ (vo * vt).1) (congrArg Subtype.val h)
      have h4' : vo ≠ vt := fun h =>
        (by decide : vo.1 ≠ vt.1) (congrArg Subtype.val h)
      have h5' : vo ≠ vo * vt := fun h =>
        (by decide : vo.1 ≠ (vo * vt).1) (congrArg Subtype.val h)
      have h6' : vt ≠ vo * vt := fun h =>
        (by decide : vt.1 ≠ (vo * vt).1) (congrArg Subtype.val h)
      simp [Finset.card_insert_of_notMem, h1, h2, h3, h4', h5', h6']
    have hdvd := Subgroup.card_dvd_of_le hV_le
    rwa [hV4] at hdvd
  have h3 : 3 ∣ Nat.card φ.range := by
    have hrt : vr * vt ∈ φ.range := φ.range.mul_mem hvr hvt
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hord3 : orderOf (⟨vr * vt, hrt⟩ : φ.range) = 3 := by
      rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe]
      exact orderOf_eq_prime (by decide : ((vr * vt).1 : Equiv.Perm (Fin 5)) ^ 3 = 1)
        (by decide : ((vr * vt).1 : Equiv.Perm (Fin 5)) ≠ 1)
    rw [Nat.card_eq_fintype_card, ← hord3]
    exact orderOf_dvd_card
  have h5 : 5 ∣ Nat.card φ.range := by
    have hor : vo * vr ∈ φ.range := φ.range.mul_mem hvo hvr
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hord5 : orderOf (⟨vo * vr, hor⟩ : φ.range) = 5 := by
      rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe]
      exact orderOf_eq_prime (by decide : ((vo * vr).1 : Equiv.Perm (Fin 5)) ^ 5 = 1)
        (by decide : ((vo * vr).1 : Equiv.Perm (Fin 5)) ≠ 1)
    have hdvd : orderOf (⟨vo * vr, hor⟩ : φ.range) ∣ Fintype.card φ.range := orderOf_dvd_card
    rw [hord5] at hdvd
    rwa [Nat.card_eq_fintype_card]
  have h60 : 60 ∣ Nat.card φ.range := by
    have h12 : 12 ∣ Nat.card φ.range :=
      (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4 h3
    exact (by decide : Nat.Coprime 12 5).mul_dvd_of_dvd_of_dvd h12 h5
  have hA5_60 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by decide
  rw [Nat.card_eq_fintype_card] at h60
  have hle60 : Fintype.card φ.range ≤ 60 := by
    rw [← hA5_60]; exact Fintype.card_subtype_le _
  have hpos : 0 < Fintype.card φ.range := Fintype.card_pos_iff.mpr ⟨1⟩
  have heq60 : Fintype.card φ.range = 60 := le_antisymm hle60 (Nat.le_of_dvd hpos h60)
  intro y
  have hbij : Function.Bijective (Subtype.val : φ.range → alternatingGroup (Fin 5)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, heq60.trans hA5_60.symm⟩
  obtain ⟨⟨z, hz⟩, hzy⟩ := hbij.2 y
  obtain ⟨g, rfl⟩ := hz
  exact ⟨g, hzy⟩

/-- Helper: every homomorphism `PopescuG2 →* Q_8` has image of size `≤ 4` (abelian). -/
lemma popescu_hom_Q8_range_le_four (φ : PopescuG2 →* QuaternionGroup 2) :
    Nat.card φ.range ≤ 4 := by
  classical
  have hrel : ∀ w ∈ popescuRelList,
      FreeGroup.lift (fun g => φ (popescuGen g)) w = 1 := by
    intro w hw
    have hw0 : PresentedGroup.mk popescuRels w = 1 := by
      rw [PresentedGroup.mk_eq_one_iff]
      exact Subgroup.subset_normalClosure hw
    have hlift : FreeGroup.lift (fun g => φ (popescuGen g)) =
        φ.comp (PresentedGroup.mk popescuRels) := by
      ext g
      simp [popescuGen, PresentedGroup.of]
    rw [hlift, MonoidHom.comp_apply, hw0, map_one]
  set ba1 := φ (popescuGen .a1)
  set ba2 := φ (popescuGen .a2)
  set bd := φ (popescuGen .d)
  set bo := φ (popescuGen .o)
  set bt := φ (popescuGen .t)
  set br := φ (popescuGen .r)
  have h_braid : br * bt * br = bt * br * bt := by
    have h := hrel (fg .r * fg .t * fg .r * (fg .t * fg .r * fg .t)⁻¹) (by simp [popescuRelList])
    simp only [fg, map_mul, map_inv] at h
    exact mul_inv_eq_one.mp (by simpa [br, bt] using h)
  have h_ra1 : br * ba1 = ba1 * br := by
    have h := hrel (fg .r * fg .a1 * (fg .a1 * fg .r)⁻¹) (by simp [popescuRelList])
    simp only [fg, map_mul, map_inv] at h
    exact mul_inv_eq_one.mp (by simpa [br, ba1] using h)
  have h_ta1 : bt * ba1 * bt⁻¹ = ba2 := by
    have h := hrel (fg .t * fg .a1 * (fg .t)⁻¹ * (fg .a2)⁻¹) (by simp [popescuRelList])
    simp only [fg, map_mul, map_inv] at h
    exact mul_inv_eq_one.mp (by simpa [bt, ba1, ba2] using h)
  have h_ra2 : br * ba2 * br⁻¹ = bd := by
    have h := hrel (fg .r * fg .a2 * (fg .r)⁻¹ * (fg .d)⁻¹) (by simp [popescuRelList])
    simp only [fg, map_mul, map_inv] at h
    exact mul_inv_eq_one.mp (by simpa [br, ba2, bd] using h)
  have h_oa1 : bo * ba1 = ba1 * bo := by
    have h := hrel (fg .o * fg .a1 * (fg .a1 * fg .o)⁻¹) (by simp [popescuRelList])
    simp only [fg, map_mul, map_inv] at h
    exact mul_inv_eq_one.mp (by simpa [bo, ba1] using h)
  have h_t2 : bt ^ 2 = bd ^ 2 * (ba1 ^ 2)⁻¹ * (ba2 ^ 2)⁻¹ := by
    have h := hrel (fg .t ^ 2 * (fg .d ^ 2 * (fg .a1 ^ 2)⁻¹ * (fg .a2 ^ 2)⁻¹)⁻¹)
      (by simp [popescuRelList])
    simp only [fg, map_mul, map_inv, map_pow] at h
    exact mul_inv_eq_one.mp (by simpa [bt, bd, ba1, ba2] using h)
  have h_reqt : br = bt := by
    have hq : ∀ x y : QuaternionGroup 2, x * y * x = y * x * y → x = y := by decide
    exact hq br bt h_braid
  have h_a2 : ba2 = ba1 := by rw [← h_ta1, ← h_reqt, h_ra1]; group
  have h_d : bd = ba1 := by rw [← h_ra2, h_a2, h_ra1]; group
  have hall_comm : ba1 * bo = bo * ba1 ∧ ba1 * br = br * ba1 ∧ bo * br = br * bo := by
    have ht2' : br ^ 2 = (ba1 ^ 2)⁻¹ := by rw [h_reqt, h_t2, h_d, h_a2]; group
    have hdec : ∀ a o r : QuaternionGroup 2,
        r * a = a * r → o * a = a * o → r ^ 2 = (a ^ 2)⁻¹ →
        a * o = o * a ∧ a * r = r * a ∧ o * r = r * o := by decide
    exact hdec ba1 bo br h_ra1 h_oa1 ht2'
  have hrange_ab : ∀ x y : φ.range, x * y = y * x := by
    have hcomm_gens : ∀ g₁ g₂ : PopescuGen,
        φ (popescuGen g₁) * φ (popescuGen g₂) = φ (popescuGen g₂) * φ (popescuGen g₁) := by
      intro g₁ g₂
      cases g₁ <;> cases g₂
      all_goals try rw [show φ (popescuGen .a2) = ba1 from h_a2]
      all_goals try rw [show φ (popescuGen .d) = ba1 from h_d]
      all_goals try rw [show φ (popescuGen .t) = br from h_reqt.symm]
      all_goals first | rfl | exact hall_comm.1 | exact hall_comm.1.symm |
        exact hall_comm.2.1 | exact hall_comm.2.1.symm |
        exact hall_comm.2.2 | exact hall_comm.2.2.symm
    have hrange_eq : φ.range ≤ Subgroup.closure (Set.range fun g : PopescuGen => φ (popescuGen g)) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
      change φ (PresentedGroup.mk popescuRels w) ∈ _
      induction w using FreeGroup.induction_on with
      | one => rw [map_one, map_one]; exact Subgroup.one_mem _
      | of g => exact Subgroup.subset_closure ⟨g, rfl⟩
      | inv_of g _ =>
        rw [map_inv, map_inv]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨g, rfl⟩)
      | mul u v ihu ihv =>
        rw [map_mul, map_mul]
        exact Subgroup.mul_mem _ ihu ihv
    intro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    have hx' := hrange_eq hx
    have hy' := hrange_eq hy
    refine Subgroup.closure_induction (p := fun a _ => a * y = y * a) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨g₁, rfl⟩
      refine Subgroup.closure_induction (p := fun b _ => φ (popescuGen g₁) * b = b * φ (popescuGen g₁))
        ?_ ?_ ?_ ?_ hy'
      · rintro _ ⟨g₂, rfl⟩; exact hcomm_gens g₁ g₂
      · simp
      · intro a b _ _ ha hb
        calc φ (popescuGen g₁) * (a * b) = (φ (popescuGen g₁) * a) * b := by group
          _ = (a * φ (popescuGen g₁)) * b := by rw [ha]
          _ = a * (φ (popescuGen g₁) * b) := by group
          _ = a * (b * φ (popescuGen g₁)) := by rw [hb]
          _ = (a * b) * φ (popescuGen g₁) := by group
      · intro a _ ha
        calc φ (popescuGen g₁) * a⁻¹ = a⁻¹ * (a * φ (popescuGen g₁)) * a⁻¹ := by group
          _ = a⁻¹ * (φ (popescuGen g₁) * a) * a⁻¹ := by rw [← ha]
          _ = a⁻¹ * φ (popescuGen g₁) := by group
    · simp
    · intro a b _ _ ha hb
      calc (a * b) * y = a * (b * y) := by group
        _ = a * (y * b) := by rw [hb]
        _ = (a * y) * b := by group
        _ = (y * a) * b := by rw [ha]
        _ = y * (a * b) := by group
    · intro a _ ha
      calc a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * y) * a⁻¹ := by rw [← ha]
        _ = y * a⁻¹ := by group
  have hdvd : Fintype.card φ.range ∣ 8 := by
    have h := Subgroup.card_subgroup_dvd_card φ.range
    simpa [Nat.card_eq_fintype_card, QuaternionGroup.card] using h
  have hne8 : Fintype.card φ.range ≠ 8 := by
    intro h8
    have hbij : Function.Bijective (Subtype.val : φ.range → QuaternionGroup 2) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, by rw [h8]; decide⟩
    have hq8_ab : ∀ u v : QuaternionGroup 2, u * v = v * u := by
      intro u v
      obtain ⟨x, rfl⟩ := hbij.2 u
      obtain ⟨y, rfl⟩ := hbij.2 v
      exact congrArg Subtype.val (hrange_ab x y)
    exact (by decide : ¬ ∀ u v : QuaternionGroup 2, u * v = v * u) hq8_ab
  have hle : Fintype.card φ.range ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  rw [Nat.card_eq_fintype_card]
  interval_cases hc : Fintype.card φ.range <;> simp_all

lemma popescu_no_surj_Q8 (φ : PopescuG2 →* QuaternionGroup 2) : ¬ Function.Surjective φ := by
  intro hsurj
  have h8 : Nat.card φ.range = 8 := by
    have htop : φ.range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
    have h1 : Nat.card φ.range = Nat.card (QuaternionGroup 2) := by rw [htop]; simp
    rw [Nat.card_eq_fintype_card (α := QuaternionGroup 2), QuaternionGroup.card] at h1
    exact h1
  have hle4 := popescu_hom_Q8_range_le_four φ
  omega

lemma popescu_ext_no_surj_Q8 (α : Multiplicative (ZMod 2) →* MulAut PopescuG2)
    (φ : PopescuG2 ⋊[α] Multiplicative (ZMod 2) →* QuaternionGroup 2) :
    ¬ Function.Surjective φ := by
  classical
  intro hsurj
  let φ₀ : PopescuG2 →* QuaternionGroup 2 := φ.comp SemidirectProduct.inl
  have hle4 : Fintype.card φ₀.range ≤ 4 := by
    have h := popescu_hom_Q8_range_le_four φ₀
    rwa [Nat.card_eq_fintype_card] at h
  let ρ : QuaternionGroup 2 := φ (SemidirectProduct.inr (Multiplicative.ofAdd 1))
  have hρ2 : ρ * ρ = 1 := by
    rw [← map_mul]
    have h1 : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)) :
        PopescuG2 ⋊[α] Multiplicative (ZMod 2)) *
        SemidirectProduct.inr (Multiplicative.ofAdd 1) = 1 := by
      rw [← map_mul]
      have : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
        change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = 1
        have h0 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h0]; rfl
      rw [this, map_one]
    rw [h1, map_one]
  have hρ_cent : ∀ y : QuaternionGroup 2, ρ * y = y * ρ := q8_involution_central ρ hρ2
  have hφ0_ab : ∀ x y : φ₀.range, x * y = y * x := by
    intro x y
    have h4 : Fintype.card φ₀.range ≤ 4 := hle4
    interval_cases hc : Fintype.card φ₀.range
    · exact abelian_of_card_le_one (by omega) x y
    · exact abelian_of_card_le_one (by omega) x y
    · exact abelian_of_prime_card Nat.prime_two hc x y
    · exact abelian_of_prime_card Nat.prime_three hc x y
    · exact abelian_of_card_four hc x y
  have hq8_ab : ∀ u v : QuaternionGroup 2, u * v = v * u := by
    intro u v
    obtain ⟨a, rfl⟩ := hsurj u
    obtain ⟨b, rfl⟩ := hsurj v
    have hsplit : ∀ p : PopescuG2 ⋊[α] Multiplicative (ZMod 2),
        φ p = φ₀ p.left ∨ φ p = φ₀ p.left * ρ := by
      intro p
      have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h2 (Multiplicative.toAdd p.right) with h0 | h1
      · left
        have hp : p = SemidirectProduct.inl p.left := by
          ext
          · rfl
          · exact Multiplicative.toAdd.injective (h0.trans (rfl : (0 : ZMod 2) = Multiplicative.toAdd 1))
        conv_lhs => rw [hp]
        rfl
      · right
        have hp : p = SemidirectProduct.inl p.left * SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
          ext
          · simp
          · change p.right = 1 * Multiplicative.ofAdd 1
            rw [one_mul]
            exact Multiplicative.toAdd.injective (by simpa using h1)
        conv_lhs => rw [hp]
        rw [map_mul]; rfl
    have hab : φ₀ a.left * φ₀ b.left = φ₀ b.left * φ₀ a.left :=
      congrArg Subtype.val (hφ0_ab ⟨φ₀ a.left, ⟨a.left, rfl⟩⟩ ⟨φ₀ b.left, ⟨b.left, rfl⟩⟩)
    rcases hsplit a with ha | ha <;> rcases hsplit b with hb | hb <;> rw [ha, hb]
    · exact hab
    · calc φ₀ a.left * (φ₀ b.left * ρ) = (φ₀ a.left * φ₀ b.left) * ρ := by group
        _ = (φ₀ b.left * φ₀ a.left) * ρ := by rw [hab]
        _ = φ₀ b.left * (φ₀ a.left * ρ) := by group
        _ = φ₀ b.left * (ρ * φ₀ a.left) := by rw [hρ_cent]
        _ = (φ₀ b.left * ρ) * φ₀ a.left := by group
    · calc (φ₀ a.left * ρ) * φ₀ b.left = φ₀ a.left * (ρ * φ₀ b.left) := by group
        _ = φ₀ a.left * (φ₀ b.left * ρ) := by rw [hρ_cent]
        _ = (φ₀ a.left * φ₀ b.left) * ρ := by group
        _ = (φ₀ b.left * φ₀ a.left) * ρ := by rw [hab]
        _ = φ₀ b.left * (φ₀ a.left * ρ) := by group
    · calc (φ₀ a.left * ρ) * (φ₀ b.left * ρ)
          = φ₀ a.left * (ρ * φ₀ b.left) * ρ := by group
        _ = (φ₀ a.left * φ₀ b.left) * (ρ * ρ) := by rw [hρ_cent]; group
        _ = (φ₀ b.left * φ₀ a.left) * (ρ * ρ) := by rw [hab]
        _ = φ₀ b.left * (φ₀ a.left * ρ) * ρ := by group
        _ = φ₀ b.left * (ρ * φ₀ a.left) * ρ := by rw [hρ_cent]
        _ = (φ₀ b.left * ρ) * (φ₀ a.left * ρ) := by group
  exact (by decide : ¬ ∀ u v : QuaternionGroup 2, u * v = v * u) hq8_ab

/-- **Theorem 2.3 proved** (unconditionally from Lean's three standard foundations alone). -/
theorem thm_2_3_low_genus_proved :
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
    (IsAbelianGroup (Multiplicative ℤ × Multiplicative (ZMod 2)) ∧
      Group.IsSolvable (DihedralGroup 0 × Multiplicative (ZMod 2)) ∧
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
        ¬ Function.Surjective φ)) :=
  ⟨fun Q _ _ =>
    ⟨min_nonabelian_order_and_S3 Q,
     min_nonabelian_nilpotent_order_and_D8_Q8 Q,
     min_nonsolvable_order_and_A5 Q⟩,
   ⟨fun a b => mul_comm a b,
    dihedral0_times_Z2_solvable,
    dihedral0_times_Z2_surj_S3,
    dihedral0_times_Z2_surj_D8,
    dihedral0_times_Z2_no_Q8⟩,
   ⟨popescu_surj_S3,
    popescu_surj_D8,
    popescu_surj_A5,
    popescu_no_surj_Q8,
    popescu_ext_no_surj_Q8⟩⟩

end LowGenusRealizations

end Handlebody081.Algebra

end
