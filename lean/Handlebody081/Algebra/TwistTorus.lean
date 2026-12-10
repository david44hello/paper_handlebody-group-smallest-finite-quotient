/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Handlebody081.Defs.ExternalHypotheses
public import Handlebody081.Algebra.CentralizerEngine
public import Handlebody081.Algebra.PRanks

/-!
# Universal Twist-Torus and `p`-Rank Obstructions (Section 7, Theorem 1.6)

Proves `thm_1_6_obstructions_proved`:
- Step 1: No power coincidence (`x_1^k = x_2^k → m ∣ k`) via `graph_connected` + `conj_twist`;
- Step 2: Full rank-`g` twist torus `⟨x_1, ..., x_g⟩ ≃* (ℤ/mℤ)^g` via `cut_swap` + `cut_replace`,
  yielding an elementary abelian `r`-subgroup of order `r^g` (`m(Q) ≥ g`);
- Part (2): `3g - 3` commuting conjugates and non-abelian/non-dihedral centralizer (`lem_3_1_parts123`);
- Part (3a): Unconditional `p`-rank bounds `m(PSL_3(𝔽_p)) ≤ 2`, `m(PSU_3(𝔽_p)) ≤ 2` (`p` odd),
  and `m(A_n) ≤ ⌊n / 2⌋` (from `PRanks.lean`);
- Part (3b): All four direct twist-nontrivial exclusion corollaries (`m(Q) < g`, `PSL_2(𝔽_q)`,
  `PSL_3(𝔽_p)`, `A_n` for `n < 2g`).
-/

@[expose] public section

namespace Handlebody081.Algebra

open Handlebody081

section TwistTorusProof

private lemma closure_comm_isAbelian' {G : Type*} [Group G] {S : Set G}
    (hcomm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    IsAbelianGroup (Subgroup.closure S) := by
  have h1 : ∀ a ∈ S, ∀ y ∈ Subgroup.closure S, a * y = y * a := by
    intro a ha y hy
    refine Subgroup.closure_induction (p := fun y _ => a * y = y * a)
      (fun b hb => hcomm a ha b hb) (by simp)
      (fun b c _ _ hb hc => by rw [← mul_assoc, hb, mul_assoc, hc, ← mul_assoc])
      (fun b _ hb => by
        calc a * b⁻¹ = b⁻¹ * (b * a) * b⁻¹ := by group
          _ = b⁻¹ * (a * b) * b⁻¹ := by rw [hb]
          _ = b⁻¹ * a := by group) hy
  intro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  change x * y = y * x
  refine Subgroup.closure_induction (p := fun x _ => x * y = y * x)
    (fun a ha => h1 a ha y hy) (by simp)
    (fun a b _ _ ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
    (fun a _ ha => by
      calc a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * y) * a⁻¹ := by rw [ha]
        _ = y * a⁻¹ := by group) hx

/-- **Theorem 1.6 proved**: full rank-`g` twist torus, `3g - 3` commuting conjugates, unconditional
`p`-rank bounds, and all four twist-nontrivial exclusion corollaries. -/
theorem thm_1_6_obstructions_proved :
    (∀ g (hg : 3 ≤ g) (b : Bool) (H : HandlebodyDatum g b)
      (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.K →* Q, Function.Surjective φ →
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
      let x1 := φ (H.twist (H.cutDisk i0))
      x1 ≠ 1 →
        let m := orderOf x1
        2 ≤ m ∧
        (∃ (f : (Fin g → Multiplicative (ZMod m)) →* Q),
          Function.Injective f ∧
          ∀ i : Fin g, f (Pi.mulSingle i (Multiplicative.ofAdd 1)) = φ (H.twist (H.cutDisk i))) ∧
        (∃ (r : ℕ) (E : Subgroup Q), Nat.Prime r ∧ IsElemAbelian r E ∧ Nat.card E = r ^ g) ∧
        (∃ A : Subgroup (Subgroup.centralizer ({x1} : Set Q)),
          IsAbelianGroup A ∧
          3 * g - 3 ≤ Nat.card { a : A // IsConj x1 a.1.1 }) ∧
        ¬ IsAbelianOrDihedral (Subgroup.centralizer ({x1} : Set Q))) ∧
    (∀ p r : ℕ, Nat.Prime p → Nat.Prime r →
      ∀ E : Subgroup (PSL 3 (ZMod p)), IsElemAbelian r E → Nat.card E ≤ r ^ 2) ∧
    (∀ (p r : ℕ) (K : Type) [Field K] [Fintype K],
      Nat.Prime p → Odd p → Fintype.card K = p ^ 2 → Nat.Prime r →
      ∀ E : Subgroup (PSL 3 K),
        (∀ x ∈ E, ∃ A : Matrix.SpecialLinearGroup (Fin 3) K,
          toPSL 3 K A = x ∧ IsUnitaryJ3 p A) →
        IsElemAbelian r E → Nat.card E ≤ r ^ 2) ∧
    (∀ n r : ℕ, Nat.Prime r →
      ∀ E : Subgroup (alternatingGroup (Fin n)), IsElemAbelian r E → Nat.card E ≤ r ^ (n / 2)) ∧
    (∀ g (hg : 3 ≤ g) (b : Bool) (H : HandlebodyDatum g b),
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
      (∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
        (∀ (r : ℕ) (E : Subgroup Q), Nat.Prime r → IsElemAbelian r E → Nat.card E < r ^ g) →
        ∀ φ : H.K →* Q, Function.Surjective φ → φ (H.twist (H.cutDisk i0)) = 1) ∧
      (∀ (K : Type) [Field K] [Fintype K], 4 ≤ Fintype.card K →
        ∀ [IsSimpleGroup (PSL 2 K)], ¬ IsAbelianGroup (PSL 2 K) →
        ∀ φ : H.K →* PSL 2 K, Function.Surjective φ → φ (H.twist (H.cutDisk i0)) = 1) ∧
      (∀ p : ℕ, Nat.Prime p →
        ∀ [IsSimpleGroup (PSL 3 (ZMod p))], ¬ IsAbelianGroup (PSL 3 (ZMod p)) →
        ∀ φ : H.K →* PSL 3 (ZMod p), Function.Surjective φ → φ (H.twist (H.cutDisk i0)) = 1) ∧
      (∀ n : ℕ, n < 2 * g →
        ∀ [IsSimpleGroup (alternatingGroup (Fin n))], ¬ IsAbelianGroup (alternatingGroup (Fin n)) →
        ∀ φ : H.K →* alternatingGroup (Fin n), Function.Surjective φ →
          φ (H.twist (H.cutDisk i0)) = 1)) := by
  -- Part 1 + Part 2 (twist torus + centralizer engine)
  have hPart12 : ∀ g (hg : 3 ≤ g) (b : Bool) (H : HandlebodyDatum g b)
      (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.K →* Q, Function.Surjective φ →
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
      let x1 := φ (H.twist (H.cutDisk i0))
      x1 ≠ 1 →
        let m := orderOf x1
        2 ≤ m ∧
        (∃ (f : (Fin g → Multiplicative (ZMod m)) →* Q),
          Function.Injective f ∧
          ∀ i : Fin g, f (Pi.mulSingle i (Multiplicative.ofAdd 1)) = φ (H.twist (H.cutDisk i))) ∧
        (∃ (r : ℕ) (E : Subgroup Q), Nat.Prime r ∧ IsElemAbelian r E ∧ Nat.card E = r ^ g) ∧
        (∃ A : Subgroup (Subgroup.centralizer ({x1} : Set Q)),
          IsAbelianGroup A ∧
          3 * g - 3 ≤ Nat.card { a : A // IsConj x1 a.1.1 }) ∧
        ¬ IsAbelianOrDihedral (Subgroup.centralizer ({x1} : Set Q)) := by
    classical
    intro g hg b H Q _ _ _ hQ φ hsurj
    dsimp only
    intro hx1
    set i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
    set i1 : Fin g := ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hg⟩
    set x : Fin g → Q := fun i => φ (H.twist (H.cutDisk i))
    set x1 : Q := x i0
    set m : ℕ := orderOf x1
    have hm_pos : 0 < m := orderOf_pos x1
    have hm_ne1 : m ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
    have hm2 : 2 ≤ m := by omega
    have : NeZero m := ⟨by omega⟩
    have hxm : ∀ D : H.Disk, φ (H.twist D) ^ m = 1 := by
      intro D
      obtain ⟨k, hk⟩ := H.trans_disk (H.cutDisk i0) D
      have hconj : φ (H.twist D) = φ k * x1 * (φ k)⁻¹ := by
        rw [← map_inv, ← map_mul, ← map_mul, hk]
      rw [hconj, conj_pow, pow_orderOf_eq_one]; group
    have hx_comm : ∀ i j : Fin g, x i * x j = x j * x i := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · simpa [x, map_mul] using congrArg φ (H.connPair_comm _ _ (H.cutDisk_conn i j hij))
    -- Step 1: No power coincidence (`x i0 ^ k = x i1 ^ k → m ∣ k`)!
    have hStep1 : ∀ k : ℕ, x i0 ^ k = x i1 ^ k → m ∣ k := by
      intro k hk
      have hedge : ∀ D D' : H.Disk, H.ConnPair D D' → φ (H.twist D) ^ k = φ (H.twist D') ^ k := by
        intro D D' hDD'
        obtain ⟨u, hu1, hu2⟩ := H.trans_pair (H.cutDisk i0) (H.cutDisk i1) D D'
          (H.cutDisk_conn i0 i1 (by intro h; exact Nat.zero_ne_one (congrArg Fin.val h))) hDD'
        have h1 : φ (H.twist D) = φ u * x i0 * (φ u)⁻¹ := by
          rw [← map_inv, ← map_mul, ← map_mul, hu1]
        have h2 : φ (H.twist D') = φ u * x i1 * (φ u)⁻¹ := by
          rw [← map_inv, ← map_mul, ← map_mul, hu2]
        rw [h1, h2, conj_pow, conj_pow, hk]
      have hall_D : ∀ D : H.Disk, φ (H.twist D) ^ k = x1 ^ k := by
        intro D
        have hpath := H.graph_connected (H.cutDisk i0) D
        induction hpath with
        | refl => rfl
        | tail _ hstep ih => rw [← hedge _ _ hstep, ih]
      -- `x1 ^ k` is fixed by conjugation by EVERY `q ∈ Q`, hence lies in `center Q = ⊥`!
      have hcent : x1 ^ k ∈ Subgroup.center Q := by
        rw [Subgroup.mem_center_iff]
        intro q
        obtain ⟨u, rfl⟩ := hsurj q
        obtain ⟨D', hD'⟩ := H.conj_twist u (H.cutDisk i0)
        have hconj : φ u * x1 ^ k * (φ u)⁻¹ = x1 ^ k := by
          calc φ u * x1 ^ k * (φ u)⁻¹ = (φ u * x1 * (φ u)⁻¹) ^ k := conj_pow.symm
            _ = φ (u * H.twist (H.cutDisk i0) * u⁻¹) ^ k := by simp [x1, x]
            _ = φ (H.twist D') ^ k := by rw [hD']
            _ = x1 ^ k := hall_D D'
        exact eq_mul_of_mul_inv_eq hconj
      have hcenter_bot : Subgroup.center Q = ⊥ := by
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with hbot | htop
        · exact hbot
        · exfalso; apply hQ; intro a b
          exact Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top b) a
      rw [hcenter_bot, Subgroup.mem_bot] at hcent
      exact orderOf_dvd_of_pow_eq_one hcent
    -- Build the homomorphism `f : (Fin g → Multiplicative (ZMod m)) →* Q`!
    have hpow_zmod : ∀ (i : Fin g) (a b : ZMod m),
        x i ^ (a + b).val = x i ^ a.val * x i ^ b.val := by
      intro i a b
      rw [← pow_add, ZMod.val_add]
      have hdiv := Nat.div_add_mod (a.val + b.val) m
      conv_rhs => rw [← hdiv, pow_add, pow_mul, hxm (H.cutDisk i), one_pow, one_mul]
    -- Work inside the abelian subgroup `T := closure (range x) ≤ Q` (so `CommGroup T` exists)!
    let T : Subgroup Q := Subgroup.closure (Set.range x)
    have hT_ab : IsAbelianGroup T :=
      closure_comm_isAbelian' (by rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩; exact hx_comm a c)
    let _instCommT : CommGroup T := { mul_comm := fun a b => hT_ab a b }
    let xT : Fin g → T := fun l => ⟨x l, Subgroup.subset_closure ⟨l, rfl⟩⟩
    have hpow_zmod_T : ∀ (i : Fin g) (a b : ZMod m),
        xT i ^ (a + b).val = xT i ^ a.val * xT i ^ b.val := fun i a b => Subtype.ext (hpow_zmod i a b)
    let fT : (Fin g → Multiplicative (ZMod m)) →* T :=
      { toFun := fun v => ∏ i : Fin g, xT i ^ (Multiplicative.toAdd (v i)).val
        map_one' := by simp
        map_mul' := fun v w => by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          simp only [Pi.mul_apply, toAdd_mul]
          exact hpow_zmod_T i _ _ }
    let f : (Fin g → Multiplicative (ZMod m)) →* Q := T.subtype.comp fT
    have hf_single : ∀ i : Fin g, f (Pi.mulSingle i (Multiplicative.ofAdd 1)) = x i := by
      intro i
      have : Fact (1 < m) := ⟨by omega⟩
      let v0 : Fin g → Multiplicative (ZMod m) := Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod m))
      change (∏ j : Fin g, xT j ^ (Multiplicative.toAdd (v0 j)).val).1 = x i
      rw [Finset.prod_eq_single i]
      · simp [v0, Pi.mulSingle_eq_same, ZMod.val_one, xT]
      · intro j _ hji; simp [v0, Pi.mulSingle_eq_of_ne hji]
      · simp
    -- Step 2: `f` is INJECTIVE!
    have hf_inj : Function.Injective f := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro v hv
      rw [Subgroup.mem_bot]
      have hfv : f v = 1 := MonoidHom.mem_ker.mp hv
      have hfvT : fT v = 1 := Subtype.ext hfv
      -- First: for any `i ≠ j`, `v i = v j` (via `H.cut_swap i j hij`)!
      have heq_coords : ∀ i j : Fin g, v i = v j := by
        intro i j
        by_cases hij : i = j
        · subst hij; rfl
        · obtain ⟨u, hui, huj, hul⟩ := H.cut_swap i j hij
          have hconj_l : ∀ l : Fin g, φ u * x l * (φ u)⁻¹ = x (Equiv.swap i j l) := by
            intro l
            have : φ u * x l * (φ u)⁻¹ = φ (u * H.twist (H.cutDisk l) * u⁻¹) := by simp [x]
            rw [this]
            by_cases hli : l = i
            · subst hli; simp [hui, x]
            · by_cases hlj : l = j
              · subst hlj; simp [huj, x]
              · simp [hul l hli hlj, x, Equiv.swap_apply_of_ne_of_ne hli hlj]
          have hconj_T : ∀ t : T, φ u * t.1 * (φ u)⁻¹ ∈ T := by
            intro t
            refine Subgroup.closure_induction (p := fun y _ => φ u * y * (φ u)⁻¹ ∈ T) ?_ ?_ ?_ ?_ t.2
            · rintro _ ⟨l, rfl⟩; rw [hconj_l l]; exact Subgroup.subset_closure ⟨Equiv.swap i j l, rfl⟩
            · simp
            · intro a b _ _ ha hb
              rw [show φ u * (a * b) * (φ u)⁻¹ = (φ u * a * (φ u)⁻¹) * (φ u * b * (φ u)⁻¹) by group]
              exact T.mul_mem ha hb
            · intro a _ ha
              rw [show φ u * a⁻¹ * (φ u)⁻¹ = (φ u * a * (φ u)⁻¹)⁻¹ by group]
              exact T.inv_mem ha
          let conjT : T →* T :=
            { toFun := fun t => ⟨φ u * t.1 * (φ u)⁻¹, hconj_T t⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun a b => Subtype.ext (by
                change φ u * (a.1 * b.1) * (φ u)⁻¹ = (φ u * a.1 * (φ u)⁻¹) * (φ u * b.1 * (φ u)⁻¹)
                group) }
          -- Conjugate `fT v = 1` by `conjT`: `fT (v ∘ swap i j) = 1`!
          let v' : Fin g → Multiplicative (ZMod m) := fun l => v (Equiv.swap i j l)
          have hfv' : f v' = 1 := by
            have h1 : conjT (fT v) = 1 := by rw [hfvT, map_one]
            have h2 : conjT (fT v) = fT v' := by
              change conjT (∏ l : Fin g, xT l ^ (Multiplicative.toAdd (v l)).val) =
                ∏ l : Fin g, xT l ^ (Multiplicative.toAdd (v' l)).val
              rw [map_prod]
              refine Fintype.prod_equiv (Equiv.swap i j) _ _ (fun l => ?_)
              rw [map_pow]
              congr 1
              · exact Subtype.ext (hconj_l l)
              · simp [v']
            rw [h2] at h1
            exact congrArg Subtype.val h1
          -- Now `f (v * v'⁻¹) = 1`, and `v * v'⁻¹` is supported ONLY at `i` and `j`!
          have hdiff1 : f (v * v'⁻¹) = 1 := by rw [map_mul, map_inv, hfv, hfv']; simp
          set d : ZMod m := Multiplicative.toAdd (v i) - Multiplicative.toAdd (v j)
          have hprod_ij : x i ^ d.val * x j ^ (-d).val = 1 := by
            have h1 : ∀ l : Fin g, (v * v'⁻¹) l =
                if l = i then Multiplicative.ofAdd d
                else if l = j then Multiplicative.ofAdd (-d) else 1 := by
              intro l
              simp only [Pi.mul_apply, Pi.inv_apply, v', d]
              by_cases hli : l = i
              · subst hli; simp [sub_eq_add_neg]
              · by_cases hlj : l = j
                · subst hlj; simp [hli, sub_eq_add_neg]
                · simp [hli, hlj, Equiv.swap_apply_of_ne_of_ne hli hlj]
            have h2 : f (v * v'⁻¹) = x i ^ d.val * x j ^ (-d).val := by
              change (∏ l : Fin g, xT l ^ (Multiplicative.toAdd ((v * v'⁻¹) l)).val).1 = _
              have hsupp : (∏ l : Fin g, xT l ^ (Multiplicative.toAdd ((v * v'⁻¹) l)).val) =
                  ∏ l ∈ ({i, j} : Finset (Fin g)), xT l ^ (Multiplicative.toAdd ((v * v'⁻¹) l)).val := by
                symm; apply Finset.prod_subset (Finset.subset_univ _)
                intro l _ hl
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                rw [h1 l]; simp [hl.1, hl.2]
              rw [hsupp, Finset.prod_pair hij, h1 i, h1 j]
              simp [Ne.symm hij, xT]
            rw [← h2]; exact hdiff1
          have hxij_eq : x i ^ d.val = x j ^ d.val := by
            have hneg : x j ^ (-d).val = (x j ^ d.val)⁻¹ := by
              apply eq_inv_of_mul_eq_one_left
              rw [← hpow_zmod j (-d) d, neg_add_cancel, ZMod.val_zero, pow_zero]
            rw [hneg] at hprod_ij
            exact eq_of_mul_inv_eq_one hprod_ij
          -- Conjugate `(cutDisk i, cutDisk j)` to `(cutDisk i0, cutDisk i1)` via `H.trans_pair`!
          obtain ⟨w, hw1, hw2⟩ := H.trans_pair (H.cutDisk i) (H.cutDisk j) (H.cutDisk i0) (H.cutDisk i1)
            (H.cutDisk_conn i j hij)
            (H.cutDisk_conn i0 i1 (by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)))
          have hx01_eq : x i0 ^ d.val = x i1 ^ d.val := by
            have e1 : x i0 = φ w * x i * (φ w)⁻¹ := by rw [← map_inv, ← map_mul, ← map_mul, hw1]
            have e2 : x i1 = φ w * x j * (φ w)⁻¹ := by rw [← map_inv, ← map_mul, ← map_mul, hw2]
            rw [e1, e2, conj_pow, conj_pow, hxij_eq]
          have hdvd : m ∣ d.val := hStep1 d.val hx01_eq
          have hd0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt d)
          have hd_zero : d = 0 := (ZMod.val_eq_zero d).mp hd0
          have hsub0 : Multiplicative.toAdd (v i) = Multiplicative.toAdd (v j) := sub_eq_zero.mp hd_zero
          exact Multiplicative.toAdd.injective hsub0
      -- Now all coordinates equal `a := Multiplicative.toAdd (v i0)`! Use `H.cut_replace hg` to force `a = 0`!
      set a : ZMod m := Multiplicative.toAdd (v i0)
      have hv_const : ∀ l : Fin g, Multiplicative.toAdd (v l) = a := fun l =>
        congrArg Multiplicative.toAdd (heq_coords l i0)
      obtain ⟨D1', u₁, u₂, hc0, hc1, ⟨hu1_0, hu1_rest⟩, ⟨hu2_1, hu2_rest⟩⟩ := H.cut_replace hg
      set x' : Q := φ (H.twist D1')
      -- Note `x'` commutes with every `x l` (for `l ≠ i0` by conjugating `hx_comm i0 l` by `u₁`, for `l = i0` by `hc0`)!
      have hx'_comm : ∀ l : Fin g, x' * x l = x l * x' := by
        intro l
        by_cases hli0 : l = i0
        · subst hli0
          simpa [x', x, map_mul] using (congrArg φ (H.connPair_comm _ _ hc0)).symm
        · have hc := hx_comm i0 l
          have h1 : φ u₁ * x i0 * (φ u₁)⁻¹ = x' := by
            rw [← map_inv, ← map_mul, ← map_mul, hu1_0]
          have h2 : φ u₁ * x l * (φ u₁)⁻¹ = x l := by
            rw [← map_inv, ← map_mul, ← map_mul, hu1_rest l hli0]
          calc x' * x l = (φ u₁ * x i0 * (φ u₁)⁻¹) * (φ u₁ * x l * (φ u₁)⁻¹) := by rw [h1, h2]
            _ = φ u₁ * (x i0 * x l) * (φ u₁)⁻¹ := by group
            _ = φ u₁ * (x l * x i0) * (φ u₁)⁻¹ := by rw [hc]
            _ = (φ u₁ * x l * (φ u₁)⁻¹) * (φ u₁ * x i0 * (φ u₁)⁻¹) := by group
            _ = x l * x' := by rw [h1, h2]
      -- Work in the abelian subgroup `T' := closure (insert x' (range x))`!
      let T' : Subgroup Q := Subgroup.closure (insert x' (Set.range x))
      have hT'_ab : IsAbelianGroup T' := closure_comm_isAbelian' (by
        rintro b1 (rfl | ⟨i, rfl⟩) b2 (rfl | ⟨j, rfl⟩)
        · rfl
        · exact hx'_comm j
        · exact (hx'_comm i).symm
        · exact hx_comm i j)
      let _instCommT' : CommGroup T' := { mul_comm := fun b1 b2 => hT'_ab b1 b2 }
      let xT' : Fin g → T' := fun l => ⟨x l, Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨l, rfl⟩)⟩
      let x'T : T' := ⟨x', Subgroup.subset_closure (Set.mem_insert _ _)⟩
      have hT_le_T' : T ≤ T' := Subgroup.closure_mono (Set.subset_insert _ _)
      have hconj_T' : ∀ (u : H.K), (∀ l : Fin g, φ u * x l * (φ u)⁻¹ ∈ T') →
          ∀ t : T, φ u * t.1 * (φ u)⁻¹ ∈ T' := by
        intro u hu t
        refine Subgroup.closure_induction (p := fun y _ => φ u * y * (φ u)⁻¹ ∈ T') ?_ ?_ ?_ ?_ t.2
        · rintro _ ⟨l, rfl⟩; exact hu l
        · simp
        · intro b1 b2 _ _ hb1 hb2
          rw [show φ u * (b1 * b2) * (φ u)⁻¹ = (φ u * b1 * (φ u)⁻¹) * (φ u * b2 * (φ u)⁻¹) by group]
          exact T'.mul_mem hb1 hb2
        · intro b1 _ hb1
          rw [show φ u * b1⁻¹ * (φ u)⁻¹ = (φ u * b1 * (φ u)⁻¹)⁻¹ by group]
          exact T'.inv_mem hb1
      have hprod_orig : ∏ l : Fin g, xT' l ^ a.val = 1 := by
        have h1 : (Subgroup.inclusion hT_le_T') (fT v) = 1 := by rw [hfvT, map_one]
        change (Subgroup.inclusion hT_le_T') (∏ l : Fin g, xT l ^ (Multiplicative.toAdd (v l)).val) = 1 at h1
        rw [map_prod] at h1
        refine Eq.trans ?_ h1
        refine Finset.prod_congr rfl (fun l _ => ?_)
        apply Subtype.ext; simp [hv_const l, xT, xT']
      have hprod_u1 : x'T ^ a.val * ∏ l ∈ Finset.univ.erase i0, xT' l ^ a.val = 1 := by
        have hu1_mem : ∀ l : Fin g, φ u₁ * x l * (φ u₁)⁻¹ ∈ T' := by
          intro l
          by_cases hli0 : l = i0
          · subst hli0
            rw [show φ u₁ * x i0 * (φ u₁)⁻¹ = x' by rw [← map_inv, ← map_mul, ← map_mul, hu1_0]]
            exact x'T.2
          · rw [show φ u₁ * x l * (φ u₁)⁻¹ = x l by rw [← map_inv, ← map_mul, ← map_mul, hu1_rest l hli0]]
            exact (xT' l).2
        let conj1 : T →* T' :=
          { toFun := fun t => ⟨φ u₁ * t.1 * (φ u₁)⁻¹, hconj_T' u₁ hu1_mem t⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun b1 b2 => Subtype.ext (by
              change φ u₁ * (b1.1 * b2.1) * (φ u₁)⁻¹ = (φ u₁ * b1.1 * (φ u₁)⁻¹) * (φ u₁ * b2.1 * (φ u₁)⁻¹)
              group) }
        have h1 : conj1 (fT v) = 1 := by rw [hfvT, map_one]
        change conj1 (∏ l : Fin g, xT l ^ (Multiplicative.toAdd (v l)).val) = 1 at h1
        rw [map_prod] at h1
        have hrew : (∏ l : Fin g, conj1 (xT l ^ (Multiplicative.toAdd (v l)).val)) =
            ∏ l : Fin g, (if l = i0 then x'T else xT' l) ^ a.val := by
          refine Finset.prod_congr rfl (fun l _ => ?_)
          rw [map_pow, hv_const l]
          congr 1; apply Subtype.ext
          by_cases hli0 : l = i0
          · subst hli0
            change φ u₁ * x i0 * (φ u₁)⁻¹ = x'
            rw [← map_inv, ← map_mul, ← map_mul, hu1_0]
          · change φ u₁ * x l * (φ u₁)⁻¹ = (if l = i0 then x'T else xT' l).1
            simp only [hli0, ↓reduceIte]
            change φ u₁ * x l * (φ u₁)⁻¹ = x l
            rw [← map_inv, ← map_mul, ← map_mul, hu1_rest l hli0]
        rw [hrew, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)] at h1
        simp only [↓reduceIte] at h1
        rw [← h1]; congr 1
        refine Finset.prod_congr rfl (fun l hl => ?_)
        simp [(Finset.mem_erase.mp hl).1]
      have hprod_u2 : x'T ^ a.val * ∏ l ∈ Finset.univ.erase i1, xT' l ^ a.val = 1 := by
        have hu2_mem : ∀ l : Fin g, φ u₂ * x l * (φ u₂)⁻¹ ∈ T' := by
          intro l
          by_cases hli1 : l = i1
          · subst hli1
            rw [show φ u₂ * x i1 * (φ u₂)⁻¹ = x' by rw [← map_inv, ← map_mul, ← map_mul, hu2_1]]
            exact x'T.2
          · rw [show φ u₂ * x l * (φ u₂)⁻¹ = x l by rw [← map_inv, ← map_mul, ← map_mul, hu2_rest l hli1]]
            exact (xT' l).2
        let conj2 : T →* T' :=
          { toFun := fun t => ⟨φ u₂ * t.1 * (φ u₂)⁻¹, hconj_T' u₂ hu2_mem t⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun b1 b2 => Subtype.ext (by
              change φ u₂ * (b1.1 * b2.1) * (φ u₂)⁻¹ = (φ u₂ * b1.1 * (φ u₂)⁻¹) * (φ u₂ * b2.1 * (φ u₂)⁻¹)
              group) }
        have h1 : conj2 (fT v) = 1 := by rw [hfvT, map_one]
        change conj2 (∏ l : Fin g, xT l ^ (Multiplicative.toAdd (v l)).val) = 1 at h1
        rw [map_prod] at h1
        have hrew : (∏ l : Fin g, conj2 (xT l ^ (Multiplicative.toAdd (v l)).val)) =
            ∏ l : Fin g, (if l = i1 then x'T else xT' l) ^ a.val := by
          refine Finset.prod_congr rfl (fun l _ => ?_)
          rw [map_pow, hv_const l]
          congr 1; apply Subtype.ext
          by_cases hli1 : l = i1
          · subst hli1
            change φ u₂ * x i1 * (φ u₂)⁻¹ = x'
            rw [← map_inv, ← map_mul, ← map_mul, hu2_1]
          · change φ u₂ * x l * (φ u₂)⁻¹ = (if l = i1 then x'T else xT' l).1
            simp only [hli1, ↓reduceIte]
            change φ u₂ * x l * (φ u₂)⁻¹ = x l
            rw [← map_inv, ← map_mul, ← map_mul, hu2_rest l hli1]
        rw [hrew, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)] at h1
        simp only [↓reduceIte] at h1
        rw [← h1]; congr 1
        refine Finset.prod_congr rfl (fun l hl => ?_)
        simp [(Finset.mem_erase.mp hl).1]
      have hx'0 : x'T ^ a.val = xT' i0 ^ a.val := by
        have h0 := hprod_orig
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)] at h0
        exact mul_right_cancel (hprod_u1.trans h0.symm)
      have hx'1 : x'T ^ a.val = xT' i1 ^ a.val := by
        have h1 := hprod_orig
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)] at h1
        exact mul_right_cancel (hprod_u2.trans h1.symm)
      have hx01 : x i0 ^ a.val = x i1 ^ a.val := congrArg Subtype.val (hx'0.symm.trans hx'1)
      have ha_dvd : m ∣ a.val := hStep1 a.val hx01
      have ha_val0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt ha_dvd (ZMod.val_lt a)
      have ha0 : a = 0 := (ZMod.val_eq_zero a).mp ha_val0
      ext l
      have hl : Multiplicative.toAdd (v l) = 0 := (hv_const l).trans ha0
      exact Multiplicative.toAdd.injective hl
    -- Elementary abelian `r`-subgroup of order `r^g` (take `r := m.minFac`, `m = r * q`)!
    have hElemAb : ∃ (r : ℕ) (E : Subgroup Q), Nat.Prime r ∧ IsElemAbelian r E ∧ Nat.card E = r ^ g := by
      set r := m.minFac
      have hr : Nat.Prime r := Nat.minFac_prime (by omega)
      have hr_dvd : r ∣ m := Nat.minFac_dvd m
      obtain ⟨q, hq⟩ := hr_dvd
      have hq_pos : 0 < q := by
        by_contra h0; push Not at h0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      have : NeZero r := ⟨hr.ne_zero⟩
      -- Map `ιr : (Fin g → Multiplicative (ZMod r)) →* (Fin g → Multiplicative (ZMod m))` by `t ↦ q * t.val`!
      let mulQ : Multiplicative (ZMod r) →* Multiplicative (ZMod m) :=
        { toFun := fun t => Multiplicative.ofAdd ((q * (Multiplicative.toAdd t).val : ℕ) : ZMod m)
          map_one' := by simp
          map_mul' := fun a b' => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_mul, toAdd_ofAdd]
            rw [ZMod.val_add]
            have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val) r
            have hmod_eq : ((q * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val) % r) : ℕ) : ZMod m) =
                ((q * ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val) : ℕ) : ZMod m) := by
              have h1 : q * ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val) =
                  q * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val) % r) +
                  m * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val) / r) := by
                calc q * ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val)
                    = q * (r * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val) / r) +
                        ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val) % r) := by rw [hdiv]
                  _ = q * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val) % r) +
                      (r * q) * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b').val) / r) := by ring
                  _ = _ := by rw [← hq]
              rw [h1]; push_cast; simp
            rw [hmod_eq, mul_add]; push_cast; rfl }
      have hmulQ_inj : Function.Injective mulQ := by
        intro a b' hab
        have h1 : ((q * (Multiplicative.toAdd a).val : ℕ) : ZMod m) =
            ((q * (Multiplicative.toAdd b').val : ℕ) : ZMod m) :=
          congrArg Multiplicative.toAdd hab
        have hlt_a : q * (Multiplicative.toAdd a).val < m := by
          rw [hq, mul_comm]; exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hq_pos
        have hlt_b : q * (Multiplicative.toAdd b').val < m := by
          rw [hq, mul_comm]; exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hq_pos
        have hval_eq : q * (Multiplicative.toAdd a).val = q * (Multiplicative.toAdd b').val := by
          have ha := ZMod.val_natCast_of_lt hlt_a
          have hb := ZMod.val_natCast_of_lt hlt_b
          rw [← ha, ← hb, h1]
        have heq := Nat.eq_of_mul_eq_mul_left hq_pos hval_eq
        exact Multiplicative.toAdd.injective (ZMod.val_injective r heq)
      let f_r : (Fin g → Multiplicative (ZMod r)) →* Q :=
        f.comp (MonoidHom.pi (fun i => mulQ.comp (Pi.evalMonoidHom (fun _ : Fin g => Multiplicative (ZMod r)) i)))
      have hf_r_inj : Function.Injective f_r := by
        intro v w hvw
        have h1 := hf_inj hvw
        funext i
        exact hmulQ_inj (congrFun h1 i)
      refine ⟨r, f_r.range, hr, ⟨?_, ?_⟩, ?_⟩
      · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
        rw [← map_mul, ← map_mul, mul_comm]
      · rintro _ ⟨v, rfl⟩
        rw [← map_pow]
        have hvr : v ^ r = 1 := by
          funext i
          apply Multiplicative.toAdd.injective
          simp only [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one, nsmul_eq_mul,
            CharP.cast_eq_zero, zero_mul]
        rw [hvr, map_one]
      · have hcard := Nat.card_congr (Equiv.ofBijective f_r.rangeRestrict
          ⟨fun a c h => hf_r_inj (congrArg (Subtype.val : f_r.range → Q) h), f_r.rangeRestrict_surjective⟩)
        rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
        simp [ZMod.card]
    have hEng := lem_3_1_parts123 hg H Q hQ φ hsurj hx1
    exact ⟨hm2, ⟨f, hf_inj, hf_single⟩, hElemAb, hEng.2.1, hEng.2.2⟩
  -- Assemble all parts + all 4 Part (3b) exclusion corollaries!
  refine ⟨hPart12, prank_psl3_le_two, prank_psu3_le_two, prank_alternating_le_half, ?_⟩
  intro g hg b H
  dsimp only
  set i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
  have hGenExcl : ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      (∀ (r : ℕ) (E : Subgroup Q), Nat.Prime r → IsElemAbelian r E → Nat.card E < r ^ g) →
      ∀ φ : H.K →* Q, Function.Surjective φ → φ (H.twist (H.cutDisk i0)) = 1 := by
    intro Q _ _ _ hQ hrank φ hsurj
    by_contra hx1
    obtain ⟨r, E, hr, hE, hcard⟩ := (hPart12 g hg b H Q hQ φ hsurj hx1).2.2.1
    have hlt := hrank r E hr hE
    omega
  refine ⟨hGenExcl, ?_, ?_, ?_⟩
  · -- `PSL_2(𝔽_q)` (`q ≥ 4`) exclusion via `lem_3_1_parts123` + `psl2_centralizer_abelian_or_dihedral`
    intro K _ _ _ _ hnab φ hsurj
    classical
    by_contra hx1
    have hnot := (lem_3_1_parts123 hg H (PSL 2 K) hnab φ hsurj hx1).2.2
    exact hnot (psl2_centralizer_abelian_or_dihedral K _ hx1)
  · -- `PSL_3(𝔽_p)` exclusion via `prank_psl3_le_two` (`r^2 < r^g` for `g ≥ 3`)
    intro p hp _ hnab φ hsurj
    classical
    have : Fact p.Prime := ⟨hp⟩
    refine hGenExcl (PSL 3 (ZMod p)) hnab (fun r E hr hE => ?_) φ hsurj
    calc Nat.card E ≤ r ^ 2 := prank_psl3_le_two p r hp hr E hE
      _ < r ^ g := Nat.pow_lt_pow_right hr.one_lt (by omega)
  · -- `A_n` (`n < 2 * g`) exclusion via `prank_alternating_le_half` (`r^(n/2) < r^g`)
    intro n hn _ hnab φ hsurj
    refine hGenExcl (alternatingGroup (Fin n)) hnab (fun r E hr hE => ?_) φ hsurj
    calc Nat.card E ≤ r ^ (n / 2) := prank_alternating_le_half n r hr E hE
      _ < r ^ g := Nat.pow_lt_pow_right hr.one_lt (by omega)

end TwistTorusProof

end Handlebody081.Algebra

end
