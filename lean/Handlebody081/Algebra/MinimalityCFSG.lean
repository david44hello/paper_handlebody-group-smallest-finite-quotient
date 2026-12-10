/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic
public import Handlebody081.Defs.ExternalHypotheses
public import Handlebody081.Algebra.SAutPerfection
public import Handlebody081.Algebra.LowGenus
public import Handlebody081.Algebra.CentralizerEngine
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Unique Minimality of `PSL_g(2)` for All `g ≥ 3` (Section 4 & Appendix A)

Proves:
- Exact pure-`ℕ` order envelopes `(4.2)–(4.3)` for `pslOrder` and `psuOrder`, plus `Fintype.card (PSL g (ZMod 2)) = pslOrder g 2`;
- Elimination of all four CFSG families (alternating, all 26 sporadic groups, all 5 classical families
  including the codimension-1 odd orthogonal reflection kill via Lemma 3.3, and all 10 exceptional
  families);
- Theorem 4.1 (`thm_4_1_main_minimality_proved`) and Theorem 1.2 Part 1 (`thm_1_2_part1_proved`).
-/

@[expose] public section

namespace Handlebody081.Algebra

open Handlebody081

/-! ## Section 1: Exact Order Envelopes and Monotonicity -/

section OrderEnvelopes

private lemma prod_Icc_succ (a b : ℕ) (h : a ≤ b + 1) (f : ℕ → ℕ) :
    ∏ j ∈ Finset.Icc a (b + 1), f j = (∏ j ∈ Finset.Icc a b, f j) * f (b + 1) := by
  have hmem : b + 1 ∉ Finset.Icc a b := by simp
  have heq : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [heq, Finset.prod_insert hmem, mul_comm]

private lemma slOrder_succ (k r : ℕ) (hk : 1 ≤ k) :
    slOrder (k + 1) r = r ^ k * (r ^ (k + 1) - 1) * slOrder k r := by
  unfold slOrder
  rw [prod_Icc_succ 2 k (by omega)]
  have hexp : (k + 1) * (k + 1 - 1) / 2 = k + k * (k - 1) / 2 := by
    have h1 : (k + 1) * k = 2 * k + k * (k - 1) := by
      cases k with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    have h2 : k + 1 - 1 = k := by omega
    rw [h2, h1, Nat.mul_add_div (by decide : 0 < 2)]
  rw [hexp, pow_add]
  ring

private lemma pslOrder_two_eq_slOrder (k : ℕ) : pslOrder k 2 = slOrder k 2 := by
  simp [pslOrder]

private lemma pslOrder_two_succ (k : ℕ) (hk : 1 ≤ k) :
    pslOrder (k + 1) 2 = 2 ^ k * (2 ^ (k + 1) - 1) * pslOrder k 2 := by
  rw [pslOrder_two_eq_slOrder, pslOrder_two_eq_slOrder, slOrder_succ k 2 hk]

private lemma pslOrder_two_pos (k : ℕ) : 0 < pslOrder k 2 := by
  rw [pslOrder_two_eq_slOrder]
  unfold slOrder
  apply Nat.mul_pos (pow_pos (by decide) _)
  apply Finset.prod_pos
  intro j hj
  rw [Finset.mem_Icc] at hj
  have : 4 ≤ 2 ^ j := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hj.1)
  omega

private lemma pslOrder_two_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    pslOrder a 2 < pslOrder b 2 := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [pslOrder_two_succ a ha]
    have hpos := pslOrder_two_pos a
    have hfac : 2 ≤ 2 ^ a * (2 ^ (a + 1) - 1) := by
      have h1 : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
      have h2 : 3 ≤ 2 ^ (a + 1) - 1 := by
        have : 4 ≤ 2 ^ (a + 1) := le_trans (by decide : 4 ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      nlinarith
    nlinarith
  | succ k hk ih =>
    have hstep : pslOrder k 2 < pslOrder (k + 1) 2 := by
      rw [pslOrder_two_succ k (by omega)]
      have hpos := pslOrder_two_pos k
      have hfac : 2 ≤ 2 ^ k * (2 ^ (k + 1) - 1) := by
        have h1 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : 3 ≤ 2 ^ (k + 1) - 1 := by
          have : 4 ≤ 2 ^ (k + 1) := le_trans (by decide : 4 ≤ 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        nlinarith
      nlinarith
    exact lt_trans ih hstep

private lemma pslOrder_two_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    pslOrder a 2 ≤ pslOrder b 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (pslOrder_two_strictMono ha hlt)

/-- Exact equality `Fintype.card (PSL g (ZMod 2)) = pslOrder g 2` for `g ≥ 1`. -/
lemma card_psl_zmod2_eq_pslOrder (g : ℕ) (hg : 1 ≤ g) :
    Fintype.card (PSL g (ZMod 2)) = pslOrder g 2 := by
  have : NeZero g := ⟨by omega⟩
  have h1 : Nat.card (PSL g (ZMod 2)) = Nat.card (Matrix.SpecialLinearGroup (Fin g) (ZMod 2)) := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin g) (ZMod 2)))
    have hbot : Subgroup.center (Matrix.SpecialLinearGroup (Fin g) (ZMod 2)) = ⊥ :=
      center_sl_zmod2_bot g
    have hbot1 : Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin g) (ZMod 2))) = 1 := by
      rw [hbot]; exact Nat.card_unique
    rw [hbot1, mul_one] at this
    exact this.symm
  rw [← Nat.card_eq_fintype_card, h1, Matrix.card_SL_field]
  simp only [ZMod.card, pslOrder_two_eq_slOrder]
  have hsub21 : (2 : ℕ) - 1 = 1 := rfl
  rw [hsub21, Nat.div_one]
  -- Prove `∏ i : Fin g, (2 ^ g - 2 ^ i) = slOrder g 2` by induction on `g ≥ 1`.
  clear h1 hsub21 this
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have : NeZero k := ⟨by omega⟩
    rw [slOrder_succ k 2 hk, ← ih]
    rw [Fin.prod_univ_succ]
    have h0 : 2 ^ (k + 1) - 2 ^ (0 : ℕ) = 2 ^ (k + 1) - 1 := rfl
    have hshift : ∏ i : Fin k, (2 ^ (k + 1) - 2 ^ (i.1 + 1)) =
        2 ^ k * ∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) := by
      have hterm : ∀ i : Fin k, 2 ^ (k + 1) - 2 ^ (i.1 + 1) = 2 * (2 ^ k - 2 ^ i.1) := by
        intro i
        rw [pow_succ, pow_succ, mul_comm (2 ^ k) 2, mul_comm (2 ^ i.1) 2, ← Nat.mul_sub]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (2 ^ (k + 1) - 2 ^ (0 : ℕ)) * ∏ i : Fin k, (2 ^ (k + 1) - 2 ^ (i.1 + 1)) = _
    rw [h0, hshift]
    ring

/-- Core Weierstrass lower bound for `∏_{j=2}^k (r^j - 1)`:
`(r^k + 2) * r^(k*(k+1)/2 - 1) ≤ 2 * r^k * ∏_{j=2}^k (r^j - 1)` for all `k ≥ 1, r ≥ 2`. -/
private lemma prod_sub_one_lower (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    (r ^ k + 2) * r ^ (k * (k + 1) / 2 - 1) ≤ 2 * r ^ k * ∏ j ∈ Finset.Icc 2 k, (r ^ j - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 2 1 = ∅ := by decide
    rw [hIcc, Finset.prod_empty, mul_one]
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one]
    omega
  | succ m hm ih =>
    rw [prod_Icc_succ 2 m (by omega)]
    have hexp : (m + 1) * (m + 1 + 1) / 2 - 1 = (m * (m + 1) / 2 - 1) + (m + 1) := by
      have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
      have hge1 : 1 ≤ m * (m + 1) / 2 := by
        have : 2 ≤ m * (m + 1) := by nlinarith
        omega
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      omega
    conv_lhs => arg 2; rw [hexp, pow_add]
    have hstep_fac : (r ^ (m + 1) + 2) * r ^ (m + 1) ≤ r * (r ^ m + 2) * (r ^ (m + 1) - 1) := by
      have hpow : r ^ (m + 1) = r * r ^ m := by rw [pow_succ, mul_comm]
      have hr2 : 2 * r ≤ r ^ (m + 1) := by
        have hrm : r ≤ r ^ m := by
          calc r = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ m := Nat.pow_le_pow_right (by omega) hm
        rw [hpow]; nlinarith
      have hpos : 1 ≤ r ^ (m + 1) := by omega
      zify [hpos]
      have hpowZ : (r : ℤ) ^ (m + 1) = (r : ℤ) * (r : ℤ) ^ m := by rw [pow_succ, mul_comm]
      rw [hpowZ]
      nlinarith [show (r : ℤ) ^ m ≥ 2 by exact_mod_cast le_trans hr (by
        calc r = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ m := Nat.pow_le_pow_right (by omega) hm)]
    calc (r ^ (m + 1) + 2) * (r ^ (m * (m + 1) / 2 - 1) * r ^ (m + 1))
        = ((r ^ (m + 1) + 2) * r ^ (m + 1)) * r ^ (m * (m + 1) / 2 - 1) := by ring
      _ ≤ (r * (r ^ m + 2) * (r ^ (m + 1) - 1)) * r ^ (m * (m + 1) / 2 - 1) :=
          Nat.mul_le_mul_right _ hstep_fac
      _ = r * ((r ^ m + 2) * r ^ (m * (m + 1) / 2 - 1)) * (r ^ (m + 1) - 1) := by ring
      _ ≤ r * (2 * r ^ m * ∏ j ∈ Finset.Icc 2 m, (r ^ j - 1)) * (r ^ (m + 1) - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r ih)
      _ = 2 * r ^ (m + 1) * ((∏ j ∈ Finset.Icc 2 m, (r ^ j - 1)) * (r ^ (m + 1) - 1)) := by
          rw [pow_succ]; ring

private lemma sum_Icc_two (k : ℕ) (hk : 1 ≤ k) :
    k * (k - 1) / 2 + (k * (k + 1) / 2 - 1) = k ^ 2 - 1 := by
  have hev1 : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
  have hev2 : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (k + 1), by rw [ht]; ring⟩
    · exact ⟨k * (t + 1), by rw [ht]; ring⟩
  have hsum : k * (k - 1) + k * (k + 1) = 2 * k ^ 2 := by
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  have hge1 : 1 ≤ k * (k + 1) / 2 := by
    have : 2 ≤ k * (k + 1) := by nlinarith
    omega
  omega

/-- Lower bound `2 ^ (k^2 - 2) < pslOrder k 2` for all `k ≥ 2`. -/
lemma pslOrder_two_gt_pow (k : ℕ) (hk : 2 ≤ k) :
    2 ^ (k ^ 2 - 2) < pslOrder k 2 := by
  rw [pslOrder_two_eq_slOrder]
  have h := prod_sub_one_lower k 2 (by omega) (le_refl 2)
  have hmul : (2 ^ k + 2) * 2 ^ (k ^ 2 - 1) ≤ 2 * 2 ^ k * slOrder k 2 := by
    unfold slOrder
    rw [← sum_Icc_two k (by omega), pow_add]
    calc (2 ^ k + 2) * (2 ^ (k * (k - 1) / 2) * 2 ^ (k * (k + 1) / 2 - 1))
        = 2 ^ (k * (k - 1) / 2) * ((2 ^ k + 2) * 2 ^ (k * (k + 1) / 2 - 1)) := by ring
      _ ≤ 2 ^ (k * (k - 1) / 2) * (2 * 2 ^ k * ∏ j ∈ Finset.Icc 2 k, (2 ^ j - 1)) :=
          Nat.mul_le_mul_left _ h
      _ = 2 * 2 ^ k * (2 ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.Icc 2 k, (2 ^ j - 1)) := by ring
  have hstrict : 2 ^ k * 2 ^ (k ^ 2 - 1) < 2 * 2 ^ k * slOrder k 2 := by
    have hpos : 0 < 2 * 2 ^ (k ^ 2 - 1) := by positivity
    nlinarith
  have hpow : 2 ^ (k ^ 2 - 1) = 2 * 2 ^ (k ^ 2 - 2) := by
    have : k ^ 2 - 1 = (k ^ 2 - 2) + 1 := by
      have : 4 ≤ k ^ 2 := by nlinarith
      omega
    rw [this, pow_succ, mul_comm]
  rw [hpow] at hstrict
  have h2k : 0 < 2 ^ k := by positivity
  nlinarith

/-- Strict upper bound `pslOrder k r < r ^ (k^2 - 1)` for all `k ≥ 2, r ≥ 2`. -/
lemma pslOrder_lt_pow (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    pslOrder k r < r ^ (k ^ 2 - 1) := by
  calc pslOrder k r ≤ slOrder k r := Nat.div_le_self _ _
    _ < r ^ (k ^ 2 - 1) := by
      unfold slOrder
      rw [← sum_Icc_two k (by omega), pow_add]
      have hpos : 0 < r ^ (k * (k - 1) / 2) := by positivity
      apply Nat.mul_lt_mul_of_pos_left _ hpos
      have hprod_lt : ∏ j ∈ Finset.Icc 2 k, (r ^ j - 1) < ∏ j ∈ Finset.Icc 2 k, r ^ j := by
        clear hpos
        induction k, hk using Nat.le_induction with
        | base =>
          have : 1 ≤ r ^ 2 := one_le_pow₀ (by omega)
          simp; omega
        | succ m hm ih =>
          rw [prod_Icc_succ 2 m (by omega), prod_Icc_succ 2 m (by omega)]
          have h1 : r ^ (m + 1) - 1 < r ^ (m + 1) := Nat.sub_lt (by positivity) (by decide)
          have hpos2 : 0 < r ^ (m + 1) - 1 := by
            have : 4 ≤ r ^ (m + 1) := le_trans (by decide : 4 ≤ 2 ^ 2)
              (le_trans (Nat.pow_le_pow_left hr 2) (Nat.pow_le_pow_right (by omega) (by omega)))
            omega
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih hpos2)
            (Nat.mul_le_mul_left _ (le_of_lt h1))
      have hprod_eq : ∏ j ∈ Finset.Icc 2 k, r ^ j = r ^ (k * (k + 1) / 2 - 1) := by
        clear hprod_lt hpos
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [prod_Icc_succ 2 m (by omega), ih, ← pow_add]
          congr 1
          have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
          have hge1 : 1 ≤ m * (m + 1) / 2 := by
            have : 2 ≤ m * (m + 1) := by nlinarith
            omega
          rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
          omega
      rwa [hprod_eq] at hprod_lt

/-- Tight upper bound `4 * pslOrder k 2 < 3 * 2 ^ (k^2 - 1)` for all `k ≥ 3`. -/
lemma four_mul_pslOrder_two_lt (k : ℕ) (hk : 3 ≤ k) :
    4 * pslOrder k 2 < 3 * 2 ^ (k ^ 2 - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pslOrder_two_succ m (by omega)]
    have hpow : 2 ^ ((m + 1) ^ 2 - 1) = 2 ^ m * 2 ^ (m + 1) * 2 ^ (m ^ 2 - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have : 9 ≤ m ^ 2 := by nlinarith
      have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      omega
    rw [hpow]
    have hlt1 : 2 ^ (m + 1) - 1 < 2 ^ (m + 1) := Nat.sub_lt (by positivity) (by decide)
    calc 4 * (2 ^ m * (2 ^ (m + 1) - 1) * pslOrder m 2)
        = 2 ^ m * (2 ^ (m + 1) - 1) * (4 * pslOrder m 2) := by ring
      _ < 2 ^ m * (2 ^ (m + 1) - 1) * (3 * 2 ^ (m ^ 2 - 1)) :=
          Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos (by positivity) (by
            have : 4 ≤ 2 ^ (m + 1) := le_trans (by decide : 4 ≤ 2 ^ 2)
              (Nat.pow_le_pow_right (by decide) (by omega))
            omega))
      _ ≤ 2 ^ m * 2 ^ (m + 1) * (3 * 2 ^ (m ^ 2 - 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_of_lt hlt1))
      _ = 3 * (2 ^ m * 2 ^ (m + 1) * 2 ^ (m ^ 2 - 1)) := by ring

/-- Strict upper bound `psuOrder k r < r ^ (k^2 - 1)` for all `k ≥ 2, r ≥ 2`. -/
lemma psuOrder_lt_pow (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    psuOrder k r < r ^ (k ^ 2 - 1) := by
  calc psuOrder k r ≤ suOrder k r := Nat.div_le_self _ _
    _ < r ^ (k ^ 2 - 1) := by
      unfold suOrder
      rw [← sum_Icc_two k (by omega), pow_add]
      apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
      -- Prove `∏_{j=2}^k (r^j - (-1)^j) < r^(k*(k+1)/2 - 1)` by 2-step strong induction!
      have hprod : ∀ m : ℕ, 2 ≤ m →
          ∏ j ∈ Finset.Icc 2 m, (if j % 2 = 0 then r ^ j - 1 else r ^ j + 1) <
            r ^ (m * (m + 1) / 2 - 1) := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm
          by_cases hm2 : m = 2
          · subst hm2
            have : 1 ≤ r ^ 2 := one_le_pow₀ (by omega)
            simp; omega
          · by_cases hm3 : m = 3
            · subst hm3
              have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
              rw [hIcc, Finset.prod_pair (by decide)]
              simp only [Nat.reduceMod, ↓reduceIte, Nat.one_ne_zero]
              have hexp : 3 * (3 + 1) / 2 - 1 = 5 := by decide
              rw [hexp]
              have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ (by omega)
              have hr3 : r ^ 2 < r ^ 3 := Nat.pow_lt_pow_right (by omega) (by decide)
              zify [hr2]
              have : (r : ℤ) ^ 5 = (r : ℤ) ^ 2 * (r : ℤ) ^ 3 := by ring
              nlinarith
            · have hm4 : 4 ≤ m := by omega
              by_cases hev : m % 2 = 0
              · -- Even `m ≥ 4`: peel off `m` (`r^m - 1 < r^m`) and use `ih (m - 1)`!
                have hprev := ih (m - 1) (by omega) (by omega)
                have hsplit : m = (m - 1) + 1 := by omega
                conv_lhs => rw [hsplit]
                rw [prod_Icc_succ 2 (m - 1) (by omega), ← hsplit]
                simp only [hev, ↓reduceIte]
                have hexp : m * (m + 1) / 2 - 1 = ((m - 1) * ((m - 1) + 1) / 2 - 1) + m := by
                  have h1 : m * (m + 1) = (m - 1) * m + 2 * m := by
                    cases m with | zero => omega | succ n => simp only [Nat.add_sub_cancel]; ring
                  have h2 : (m - 1) + 1 = m := by omega
                  have hge1 : 1 ≤ (m - 1) * m / 2 := by
                    have : 2 ≤ (m - 1) * m := by nlinarith
                    omega
                  rw [h2, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
                  omega
                rw [hexp, pow_add]
                have hlt1 : r ^ m - 1 < r ^ m := Nat.sub_lt (by positivity) (by decide)
                calc (∏ j ∈ Finset.Icc 2 (m - 1), (if j % 2 = 0 then r ^ j - 1 else r ^ j + 1)) *
                      (r ^ m - 1)
                    < r ^ ((m - 1) * ((m - 1) + 1) / 2 - 1) * (r ^ m - 1) :=
                      Nat.mul_lt_mul_of_pos_right hprev (by
                        have : 4 ≤ r ^ m := le_trans (by decide : 4 ≤ 2 ^ 2)
                          (le_trans (Nat.pow_le_pow_left hr 2) (Nat.pow_le_pow_right (by omega) (by omega)))
                        omega)
                  _ ≤ r ^ ((m - 1) * ((m - 1) + 1) / 2 - 1) * r ^ m :=
                      Nat.mul_le_mul_left _ (le_of_lt hlt1)
              · -- Odd `m ≥ 5`: peel off `(m - 1, m)` pair with `(r^(m-1) - 1)*(r^m + 1) < r^(2m-1)`!
                have hprev := ih (m - 2) (by omega) (by omega)
                have hsplit1 : m = (m - 1) + 1 := by omega
                have hsplit2 : m - 1 = (m - 2) + 1 := by omega
                have hev1 : (m - 1) % 2 = 0 := by omega
                conv_lhs => rw [hsplit1]
                rw [prod_Icc_succ 2 (m - 1) (by omega), ← hsplit1]
                simp only [hev, ↓reduceIte]
                conv_lhs => arg 1; rw [hsplit2]
                rw [prod_Icc_succ 2 (m - 2) (by omega), ← hsplit2, mul_assoc]
                simp only [hev1, ↓reduceIte]
                have hpair : (r ^ (m - 1) - 1) * (r ^ m + 1) < r ^ (m - 1) * r ^ m := by
                  have hge1 : 1 ≤ r ^ (m - 1) := one_le_pow₀ (by omega)
                  have hlt : r ^ (m - 1) < r ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
                  zify [hge1]
                  nlinarith
                have hexp : m * (m + 1) / 2 - 1 =
                    ((m - 2) * ((m - 2) + 1) / 2 - 1) + ((m - 1) + m) := by
                  have h1 : m * (m + 1) = (m - 2) * (m - 1) + 2 * (2 * m - 1) := by
                    obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
                    have ha : t + 2 - 2 = t := by omega
                    have hb : t + 2 - 1 = t + 1 := by omega
                    have hc : 2 * (t + 2) - 1 = 2 * t + 3 := by omega
                    rw [ha, hb, hc]; ring
                  have h2 : (m - 2) + 1 = m - 1 := by omega
                  have hge1 : 1 ≤ (m - 2) * (m - 1) / 2 := by
                    have : 2 ≤ (m - 2) * (m - 1) := by nlinarith
                    omega
                  rw [h2, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
                  omega
                rw [hexp, pow_add, pow_add]
                calc (∏ j ∈ Finset.Icc 2 (m - 2), (if j % 2 = 0 then r ^ j - 1 else r ^ j + 1)) *
                      ((r ^ (m - 1) - 1) * (r ^ m + 1))
                    < r ^ ((m - 2) * ((m - 2) + 1) / 2 - 1) * ((r ^ (m - 1) - 1) * (r ^ m + 1)) :=
                      Nat.mul_lt_mul_of_pos_right hprev (Nat.mul_pos (by
                        have : 2 ≤ r ^ (m - 1) := le_trans hr (by
                          calc r = r ^ 1 := (pow_one r).symm
                            _ ≤ r ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega))
                        omega) (by positivity))
                  _ ≤ r ^ ((m - 2) * ((m - 2) + 1) / 2 - 1) * (r ^ (m - 1) * r ^ m) :=
                      Nat.mul_le_mul_left _ (le_of_lt hpair)
      exact hprod k hk

/-- Ratio lower bound `pslOrder (g + 1) 2 < 2 ^ (2 * g + 1) * pslOrder g 2` for `g ≥ 1`. -/
private lemma pslOrder_two_ratio_lt (g : ℕ) (hg : 1 ≤ g) :
    pslOrder (g + 1) 2 < 2 ^ (2 * g + 1) * pslOrder g 2 := by
  rw [pslOrder_two_succ g hg]
  have h1 : 2 ^ g * (2 ^ (g + 1) - 1) < 2 ^ (2 * g + 1) := by
    have hlt : 2 ^ (g + 1) - 1 < 2 ^ (g + 1) := Nat.sub_lt (by positivity) (by decide)
    calc 2 ^ g * (2 ^ (g + 1) - 1) < 2 ^ g * 2 ^ (g + 1) :=
          Nat.mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; congr 1; omega
  exact Nat.mul_lt_mul_of_pos_right h1 (pslOrder_two_pos g)

private lemma card_section_le {S T : Type*} [Group S] [Group T] [Fintype S] [Fintype T]
    (hsec : IsSection S T) : Fintype.card S ≤ Fintype.card T := by
  rcases hsec with ⟨H, f, hf⟩
  have h1 : Nat.card S ≤ Nat.card H := Nat.card_le_card_of_surjective f hf
  have h2 : Nat.card H ≤ Nat.card T := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  simpa [Nat.card_eq_fintype_card] using le_trans h1 h2

end OrderEnvelopes

/-! ## Section 2: CFSG Family Elimination Helpers -/

section FamilyElimination

/-- Alternating elimination: `2 * pslOrder g 2 < (g.choose 2).factorial` for all `g ≥ 7`. -/
private lemma two_mul_pslOrder_lt_choose2_fact (g : ℕ) (hg : 7 ≤ g) :
    2 * pslOrder g 2 < (g.choose 2).factorial := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep_psl := pslOrder_two_ratio_lt k (by omega)
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hge21 : 21 ≤ k.choose 2 := by
      calc 21 = (7 : ℕ).choose 2 := by decide
        _ ≤ k.choose 2 := Nat.choose_le_choose 2 hk
    -- Stepping `n! → (n + k)!` multiplies by `≥ n^k ≥ 21^k > 16^k = 2^(4*k) ≥ 2^(2*k + 1)`!
    have hfact_mul : ∀ n t : ℕ, n ^ t * n.factorial ≤ (n + t).factorial := by
      intro n t
      induction t with
      | zero => simp
      | succ s ihs =>
        rw [← add_assoc, Nat.factorial_succ, pow_succ]
        calc n ^ s * n * n.factorial = n * (n ^ s * n.factorial) := by ring
          _ ≤ (n + s + 1) * (n + s).factorial := Nat.mul_le_mul (by omega) ihs
    have hpow_gt : 2 ^ (2 * k + 1) ≤ (k.choose 2) ^ k := by
      calc 2 ^ (2 * k + 1) ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ 4) ^ k := by rw [← pow_mul]
        _ ≤ (k.choose 2) ^ k := Nat.pow_le_pow_left (by omega) k
    rw [hch]
    calc 2 * pslOrder (k + 1) 2
        < 2 * (2 ^ (2 * k + 1) * pslOrder k 2) := Nat.mul_lt_mul_of_pos_left hstep_psl (by decide)
      _ = 2 ^ (2 * k + 1) * (2 * pslOrder k 2) := by ring
      _ < 2 ^ (2 * k + 1) * (k.choose 2).factorial := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ ≤ (k.choose 2) ^ k * (k.choose 2).factorial := Nat.mul_le_mul_right _ hpow_gt
      _ ≤ (k.choose 2 + k).factorial := hfact_mul _ _

private lemma two_bBound_pred_ge_choose2 (g : ℕ) (hg : 8 ≤ g) :
    g.choose 2 ≤ 2 * bBound (g - 1) := by
  by_cases h10 : g ≤ 10
  · interval_cases g <;> decide
  · have hg11 : 11 ≤ g := by omega
    have hb : bBound (g - 1) = (g - 1).choose 2 := by
      match g, hg11 with
      | n + 11, _ => rfl
    rw [hb, Nat.choose_two_right, Nat.choose_two_right]
    have h1 : g - 1 - 1 = g - 2 := by omega
    rw [h1]
    have hev : 2 ∣ (g - 1) * (g - 2) := by
      rcases Nat.even_or_odd (g - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (g - 2), by rw [ht]; ring⟩
      · have : g - 2 = 2 * t := by omega
        exact ⟨(g - 1) * t, by rw [this]; ring⟩
    have hmul : g * (g - 1) ≤ 2 * ((g - 1) * (g - 2)) := by
      obtain ⟨u, rfl⟩ : ∃ u, g = u + 11 := ⟨g - 11, by omega⟩
      have ha : u + 11 - 1 = u + 10 := by omega
      have hb : u + 11 - 2 = u + 9 := by omega
      rw [ha, hb]; nlinarith
    omega

/-- Minimal genus `g_0(s)` for each of the 26 sporadic simple groups (Table 2, Appendix A). -/
private def sporadicG0 : SporadicGroup → ℕ
  | .M11 => 4
  | .M12 | .J1 | .M22 | .J2 => 5
  | .M23 | .HS | .J3 | .M24 | .McL | .He => 6
  | .Ru | .Suz | .ON | .Co3 | .Co2 | .Fi22 => 7
  | .HN | .Ly | .Th | .Fi23 | .Co1 => 8
  | .J4 => 9
  | .Fi24' => 10
  | .B => 11
  | .M => 14

private lemma sporadic_table_check (s : SporadicGroup) :
    4 ≤ sporadicG0 s ∧
    pslOrder (sporadicG0 s - 1) 2 < sporadicOrder s ∧
    sporadicMaxCent s < 2 * pslOrder (sporadicG0 s - 1) 2 := by
  cases s <;> decide

/-- `pslOrder m q > q^(2m-2) * pslOrder (m - 1) q` for `m ≥ 3, q ≥ 3`. -/
private lemma pslOrder_ratio_gt (m q : ℕ) (hm : 3 ≤ m) (hq : 3 ≤ q) :
    q ^ (2 * m - 2) * pslOrder (m - 1) q < pslOrder m q := by
  have hm1 : m = (m - 1) + 1 := by omega
  have hsl : slOrder m q = q ^ (m - 1) * (q ^ m - 1) * slOrder (m - 1) q := by
    conv_lhs => rw [hm1]
    rw [slOrder_succ (m - 1) q (by omega), ← hm1]
  set dm := Nat.gcd m (q - 1)
  have hdm_pos : 0 < dm := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdm_le : dm ≤ q - 1 := Nat.gcd_le_right m (by omega)
  -- Need `dm * q^(2m-2) * pslOrder (m-1) q + dm ≤ slOrder m q` (so integer division keeps `<`)!
  have hstep : dm * (q ^ (2 * m - 2) * slOrder (m - 1) q) + dm ≤ slOrder m q := by
    rw [hsl]
    have hcoef : dm * q ^ (2 * m - 2) + 1 ≤ q ^ (m - 1) * (q ^ m - 1) := by
      have h1 : q ^ (m - 1) < q ^ (2 * m - 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : q ^ (m - 1) * q ^ m = q * q ^ (2 * m - 2) := by
        rw [← pow_add, ← pow_succ']
        congr 1; omega
      have hsub : q ^ (m - 1) * (q ^ m - 1) = q * q ^ (2 * m - 2) - q ^ (m - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, h2]
      rw [hsub]
      have hdm' : dm * q ^ (2 * m - 2) ≤ (q - 1) * q ^ (2 * m - 2) :=
        Nat.mul_le_mul_right _ hdm_le
      have hmul_sub : (q - 1) * q ^ (2 * m - 2) + q ^ (2 * m - 2) = q * q ^ (2 * m - 2) := by
        cases q with | zero => omega | succ n => simp [add_mul, mul_comm]
      omega
    have hsl_pos : 1 ≤ slOrder (m - 1) q := by
      unfold slOrder
      apply Nat.mul_pos (pow_pos (by omega) _)
      apply Finset.prod_pos
      intro j hj
      rw [Finset.mem_Icc] at hj
      have : 9 ≤ q ^ j := le_trans (by decide : 9 ≤ 3 ^ 2)
        (le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) hj.1))
      omega
    have hdm_le_sl : dm ≤ slOrder (m - 1) q := by
      have h2 : q ^ 2 - 1 ≤ slOrder (m - 1) q := by
        unfold slOrder
        have h1 : 1 ≤ q ^ ((m - 1) * (m - 1 - 1) / 2) := one_le_pow₀ (by omega)
        have hmem2 : 2 ∈ Finset.Icc 2 (m - 1) := by simp; omega
        have hprod_ge : q ^ 2 - 1 ≤ ∏ j ∈ Finset.Icc 2 (m - 1), (q ^ j - 1) := by
          calc q ^ 2 - 1 = ∏ j ∈ ({2} : Finset ℕ), (q ^ j - 1) := by simp
            _ ≤ ∏ j ∈ Finset.Icc 2 (m - 1), (q ^ j - 1) :=
              Finset.prod_le_prod_of_subset_of_one_le (by simpa using hmem2) (fun j hj _ => by
                rw [Finset.mem_Icc] at hj
                have : 9 ≤ q ^ j := le_trans (by decide : 9 ≤ 3 ^ 2)
                  (le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) hj.1))
                omega)
        nlinarith
      have : q - 1 ≤ q ^ 2 - 1 := Nat.sub_le_sub_right (by nlinarith) 1
      omega
    nlinarith
  have hpsl_le : pslOrder (m - 1) q ≤ slOrder (m - 1) q := Nat.div_le_self _ _
  have hmul_le : dm * (q ^ (2 * m - 2) * pslOrder (m - 1) q + 1) ≤ slOrder m q := by
    have h1 : dm * (q ^ (2 * m - 2) * pslOrder (m - 1) q) ≤ dm * (q ^ (2 * m - 2) * slOrder (m - 1) q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpsl_le)
    rw [mul_add, mul_one]; omega
  have hdiv : q ^ (2 * m - 2) * pslOrder (m - 1) q + 1 ≤ slOrder m q / dm :=
    (Nat.le_div_iff_mul_le hdm_pos).mpr (by simpa [mul_comm] using hmul_le)
  exact lt_of_lt_of_le (Nat.lt_succ_self _) hdiv

/-- `2 * psuOrder m q > q^(2m-2) * psuOrder (m - 1) q` for `m ≥ 3, q ≥ 3`. -/
private lemma psuOrder_ratio_gt (m q : ℕ) (hm : 3 ≤ m) (hq : 3 ≤ q) :
    q ^ (2 * m - 2) * psuOrder (m - 1) q < 2 * psuOrder m q := by
  have hm1 : m = (m - 1) + 1 := by omega
  have hsu : suOrder m q = q ^ (m - 1) * (if m % 2 = 0 then q ^ m - 1 else q ^ m + 1) *
      suOrder (m - 1) q := by
    unfold suOrder
    conv_lhs => rw [hm1]
    rw [prod_Icc_succ 2 (m - 1) (by omega), ← hm1]
    have hexp : m * (m - 1) / 2 = (m - 1) + (m - 1) * (m - 1 - 1) / 2 := by
      have h1 : m * (m - 1) = 2 * (m - 1) + (m - 1) * (m - 2) := by
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
        have ha : t + 2 - 1 = t + 1 := by omega
        have hb : t + 2 - 2 = t := by omega
        rw [ha, hb]; ring
      have h2 : m - 1 - 1 = m - 2 := by omega
      rw [h2, h1, Nat.mul_add_div (by decide : 0 < 2)]
    rw [hexp, pow_add]
    ring
  set dm := Nat.gcd m (q + 1)
  have hdm_pos : 0 < dm := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdm_le : dm ≤ q + 1 := Nat.gcd_le_right m (by omega)
  have hfac_ge : q ^ m - 1 ≤ if m % 2 = 0 then q ^ m - 1 else q ^ m + 1 := by
    split_ifs <;> omega
  -- `dm * q^(2m-2) + 2 * dm ≤ 2 * q^(m-1) * (q^m - 1)` since `dm ≤ q + 1 < 2 * q`!
  have hcoef : dm * q ^ (2 * m - 2) + 2 ≤ 2 * (q ^ (m - 1) * (q ^ m - 1)) := by
    have h1 : q ^ (m - 1) < q ^ (2 * m - 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : q ^ (m - 1) * q ^ m = q * q ^ (2 * m - 2) := by
      rw [← pow_add, ← pow_succ']
      congr 1; omega
    have hsub : q ^ (m - 1) * (q ^ m - 1) = q * q ^ (2 * m - 2) - q ^ (m - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, h2]
    rw [hsub]
    have hdm' : dm * q ^ (2 * m - 2) ≤ (q + 1) * q ^ (2 * m - 2) :=
      Nat.mul_le_mul_right _ hdm_le
    have hq2m : 9 ≤ q ^ (2 * m - 2) := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
        _ ≤ q ^ (2 * m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hqm : 3 * q ^ (m - 1) ≤ q ^ (2 * m - 2) := by
      have : 3 * q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right _ hq
      have hpow : q * q ^ (m - 1) = q ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hle : q ^ m ≤ q ^ (2 * m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsub_le : 2 * q ^ (m - 1) ≤ q ^ (2 * m - 2) := by omega
    zify [show q ^ (m - 1) ≤ q * q ^ (2 * m - 2) by nlinarith]
    nlinarith
  have hsu_ge : dm ≤ suOrder (m - 1) q := by
    have h2 : q ^ 2 - 1 ≤ suOrder (m - 1) q := by
      unfold suOrder
      have h1 : 1 ≤ q ^ ((m - 1) * (m - 1 - 1) / 2) := one_le_pow₀ (by omega)
      have hmem2 : 2 ∈ Finset.Icc 2 (m - 1) := by simp; omega
      have hprod_ge : q ^ 2 - 1 ≤
          ∏ j ∈ Finset.Icc 2 (m - 1), (if j % 2 = 0 then q ^ j - 1 else q ^ j + 1) := by
        calc q ^ 2 - 1 = ∏ j ∈ ({2} : Finset ℕ), (if j % 2 = 0 then q ^ j - 1 else q ^ j + 1) := by simp
          _ ≤ ∏ j ∈ Finset.Icc 2 (m - 1), (if j % 2 = 0 then q ^ j - 1 else q ^ j + 1) :=
            Finset.prod_le_prod_of_subset_of_one_le (by simpa using hmem2) (fun j hj _ => by
              rw [Finset.mem_Icc] at hj
              have : 9 ≤ q ^ j := le_trans (by decide : 9 ≤ 3 ^ 2)
                (le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) hj.1))
              split_ifs <;> omega)
      nlinarith
    have : q + 1 ≤ q ^ 2 - 1 := by
      have : q + 2 ≤ q ^ 2 := by nlinarith
      omega
    omega
  have hpsu_le : psuOrder (m - 1) q ≤ suOrder (m - 1) q := Nat.div_le_self _ _
  have hmul : dm * (q ^ (2 * m - 2) * psuOrder (m - 1) q) + 2 * dm ≤ 2 * suOrder m q := by
    rw [hsu]
    have hge1 : 2 * (q ^ (m - 1) * (q ^ m - 1)) * suOrder (m - 1) q ≤
        2 * (q ^ (m - 1) * (if m % 2 = 0 then q ^ m - 1 else q ^ m + 1) * suOrder (m - 1) q) := by
      have : q ^ (m - 1) * (q ^ m - 1) ≤ q ^ (m - 1) * (if m % 2 = 0 then q ^ m - 1 else q ^ m + 1) :=
        Nat.mul_le_mul_left _ hfac_ge
      nlinarith
    have hge2 : dm * (q ^ (2 * m - 2) * psuOrder (m - 1) q) + 2 * dm ≤
        (dm * q ^ (2 * m - 2) + 2) * suOrder (m - 1) q := by
      have hp1 : dm * (q ^ (2 * m - 2) * psuOrder (m - 1) q) ≤ dm * (q ^ (2 * m - 2) * suOrder (m - 1) q) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpsu_le)
      have hp2 : 2 * dm ≤ 2 * suOrder (m - 1) q := Nat.mul_le_mul_left 2 hsu_ge
      nlinarith
    have hge3 : (dm * q ^ (2 * m - 2) + 2) * suOrder (m - 1) q ≤
        2 * (q ^ (m - 1) * (q ^ m - 1)) * suOrder (m - 1) q :=
      Nat.mul_le_mul_right _ hcoef
    exact le_trans hge2 (le_trans hge3 hge1)
  have hdiv_mod : dm * (suOrder m q / dm) + dm > suOrder m q := by
    have := Nat.div_add_mod (suOrder m q) dm
    have hmod := Nat.mod_lt (suOrder m q) hdm_pos
    omega
  change q ^ (2 * m - 2) * psuOrder (m - 1) q < 2 * (suOrder m q / dm)
  nlinarith

/-- Symplectic order upper bound: `pspOrder k q < q ^ (2 * k^2 + k)` for `k ≥ 1, q ≥ 2`. -/
private lemma pspOrder_lt_pow (k q : ℕ) (hk : 1 ≤ k) (hq : 2 ≤ q) :
    pspOrder k q < q ^ (2 * k ^ 2 + k) := by
  calc pspOrder k q ≤ q ^ (k * k) * ∏ j ∈ Finset.Icc 1 k, (q ^ (2 * j) - 1) :=
        Nat.div_le_self _ _
    _ < q ^ (2 * k ^ 2 + k) := by
      have hprod_lt : ∏ j ∈ Finset.Icc 1 k, (q ^ (2 * j) - 1) < ∏ j ∈ Finset.Icc 1 k, q ^ (2 * j) := by
        induction k, hk using Nat.le_induction with
        | base =>
          have : 1 ≤ q ^ 2 := one_le_pow₀ (by omega)
          simp; omega
        | succ m hm ih =>
          rw [prod_Icc_succ 1 m (by omega), prod_Icc_succ 1 m (by omega)]
          have h1 : q ^ (2 * (m + 1)) - 1 < q ^ (2 * (m + 1)) := Nat.sub_lt (by positivity) (by decide)
          have hpos2 : 0 < q ^ (2 * (m + 1)) - 1 := by
            have : 4 ≤ q ^ (2 * (m + 1)) := le_trans (by decide : 4 ≤ 2 ^ 2)
              (le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) (by omega)))
            omega
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih hpos2)
            (Nat.mul_le_mul_left _ (le_of_lt h1))
      have hprod_eq : ∏ j ∈ Finset.Icc 1 k, q ^ (2 * j) = q ^ (k * k + k) := by
        clear hprod_lt
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [prod_Icc_succ 1 m (by omega), ih, ← pow_add]
          congr 1; ring
      rw [hprod_eq] at hprod_lt
      have hexp : 2 * k ^ 2 + k = k * k + (k * k + k) := by ring
      rw [hexp, pow_add]
      exact Nat.mul_lt_mul_of_pos_left hprod_lt (by positivity)

/-- Symplectic ratio lower bound: `q^(4*m - 1) * pspOrder (m - 1) q < 2 * pspOrder m q` (`m ≥ 3, q ≥ 2`). -/
private lemma pspOrder_ratio_gt (m q : ℕ) (hm : 3 ≤ m) (hq : 2 ≤ q) :
    q ^ (4 * m - 1) * pspOrder (m - 1) q < 2 * pspOrder m q := by
  -- Note the denominator `d = Nat.gcd 2 (q - 1)` is the SAME for `m` and `m - 1`!
  set d := Nat.gcd 2 (q - 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by decide)
  have hd_le2 : d ≤ 2 := Nat.gcd_le_left (q - 1) (by decide)
  set Nprev := q ^ ((m - 1) * (m - 1)) * ∏ j ∈ Finset.Icc 1 (m - 1), (q ^ (2 * j) - 1)
  set Nm := q ^ (m * m) * ∏ j ∈ Finset.Icc 1 m, (q ^ (2 * j) - 1)
  have hNm : Nm = q ^ (2 * m - 1) * (q ^ (2 * m) - 1) * Nprev := by
    simp only [Nm, Nprev]
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => arg 2; rw [hm1]
    rw [prod_Icc_succ 1 (m - 1) (by omega), ← hm1]
    have hexp : m * m = (2 * m - 1) + (m - 1) * (m - 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      have ha : t + 1 - 1 = t := by omega
      have hb : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
      rw [ha, hb]; ring
    rw [hexp, pow_add]; ring
  -- Notice `Nprev` is divisible by `d`? Even simpler: `d ≤ 2` and `q^(2m-1)*(q^(2m)-1) ≥ 2*q^(4m-1)/2`!
  -- Actually `q^(2m-1) * (q^(2m) - 1) > q^(4m-1) / 2` with huge margin!
  have hfac : q ^ (4 * m - 1) + 4 ≤ 2 * (q ^ (2 * m - 1) * (q ^ (2 * m) - 1)) := by
    have h1 : q ^ (2 * m - 1) * q ^ (2 * m) = q ^ (4 * m - 1) := by
      rw [← pow_add]; congr 1; omega
    have hsub : q ^ (2 * m - 1) * (q ^ (2 * m) - 1) = q ^ (4 * m - 1) - q ^ (2 * m - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, h1]
    rw [hsub]
    have hle : 2 * q ^ (2 * m - 1) + 4 ≤ q ^ (4 * m - 1) := by
      have h2m : 64 ≤ q ^ (2 * m) := by
        calc 64 = 2 ^ 6 := by decide
          _ ≤ q ^ 6 := Nat.pow_le_pow_left hq 6
          _ ≤ q ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 32 ≤ q ^ (2 * m - 1) := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ q ^ 5 := Nat.pow_le_pow_left hq 5
          _ ≤ q ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [← h1]
      nlinarith
    omega
  have hNprev_ge : 1 ≤ Nprev := by
    apply Nat.mul_pos (pow_pos (by omega) _)
    apply Finset.prod_pos
    intro j hj
    rw [Finset.mem_Icc] at hj
    have : 4 ≤ q ^ (2 * j) := le_trans (by decide : 4 ≤ 2 ^ 2)
      (le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  have hdiv_mod : d * (Nm / d) + d > Nm := by
    have := Nat.div_add_mod Nm d
    have hmod := Nat.mod_lt Nm hd_pos
    omega
  have hprev_mul : d * (Nprev / d) ≤ Nprev := Nat.mul_div_le Nprev d
  change q ^ (4 * m - 1) * (Nprev / d) < 2 * (Nm / d)
  have h1 : d * (q ^ (4 * m - 1) * (Nprev / d)) ≤ q ^ (4 * m - 1) * Nprev := by
    calc d * (q ^ (4 * m - 1) * (Nprev / d)) = q ^ (4 * m - 1) * (d * (Nprev / d)) := by ring
      _ ≤ q ^ (4 * m - 1) * Nprev := Nat.mul_le_mul_left _ hprev_mul
  have h2 : q ^ (4 * m - 1) * Nprev + 2 * d ≤ 2 * Nm := by
    rw [hNm]
    have h3 : (q ^ (4 * m - 1) + 4) * Nprev ≤ 2 * (q ^ (2 * m - 1) * (q ^ (2 * m) - 1)) * Nprev :=
      Nat.mul_le_mul_right _ hfac
    nlinarith
  nlinarith

/-- Symplectic monotonicity in `m` and `q` for the `g = 5` base cutoff. -/
private lemma pspOrder_ge_of_m3_q3 (m q : ℕ) (hm : 3 ≤ m) (hq : 2 ≤ q) (hne : ¬ (m = 3 ∧ q = 2)) :
    pslOrder 5 2 < pspOrder m q := by
  have hmono_q : ∀ m' q₁ q₂ : ℕ, 1 ≤ m' → 2 ≤ q₁ → q₁ ≤ q₂ →
      q₁ ^ (m' * m') * ∏ j ∈ Finset.Icc 1 m', (q₁ ^ (2 * j) - 1) ≤
      q₂ ^ (m' * m') * ∏ j ∈ Finset.Icc 1 m', (q₂ ^ (2 * j) - 1) := by
    intro m' q₁ q₂ _ hq1 hle
    apply Nat.mul_le_mul (Nat.pow_le_pow_left hle _)
    apply Finset.prod_le_prod
    intro j _
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_left hle _) 1
  have hmono_m : ∀ m₁ m₂ q' : ℕ, 1 ≤ m₁ → m₁ ≤ m₂ → 2 ≤ q' →
      q' ^ (m₁ * m₁) * ∏ j ∈ Finset.Icc 1 m₁, (q' ^ (2 * j) - 1) ≤
      q' ^ (m₂ * m₂) * ∏ j ∈ Finset.Icc 1 m₂, (q' ^ (2 * j) - 1) := by
    intro m₁ m₂ q' hm1 hle hq'
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul hle hle))
    apply Finset.prod_le_prod_of_subset_of_one_le (Finset.Icc_subset_Icc_right hle)
    intro j hj _
    rw [Finset.mem_Icc] at hj
    have : 4 ≤ q' ^ (2 * j) := le_trans (by decide : 4 ≤ 2 ^ 2)
      (le_trans (Nat.pow_le_pow_left hq' 2) (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  unfold pspOrder
  have hd_le2 : Nat.gcd 2 (q - 1) ≤ 2 := Nat.gcd_le_left (q - 1) (by decide)
  have hdiv_ge : ∀ N : ℕ, 2 * (pslOrder 5 2 + 1) ≤ N → pslOrder 5 2 < N / Nat.gcd 2 (q - 1) := by
    intro N hN
    have hd_pos : 0 < Nat.gcd 2 (q - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
    have h1 : pslOrder 5 2 + 1 ≤ N / Nat.gcd 2 (q - 1) :=
      (Nat.le_div_iff_mul_le hd_pos).mpr (by nlinarith)
    omega
  apply hdiv_ge
  by_cases hm3 : m = 3
  · subst hm3
    have hq3 : 3 ≤ q := by omega
    calc 2 * (pslOrder 5 2 + 1)
        ≤ 3 ^ (3 * 3) * ∏ j ∈ Finset.Icc 1 3, (3 ^ (2 * j) - 1) := by decide
      _ ≤ q ^ (3 * 3) * ∏ j ∈ Finset.Icc 1 3, (q ^ (2 * j) - 1) := hmono_q 3 3 q (by decide) (by decide) hq3
  · have hm4 : 4 ≤ m := by omega
    calc 2 * (pslOrder 5 2 + 1)
        ≤ 2 ^ (4 * 4) * ∏ j ∈ Finset.Icc 1 4, (2 ^ (2 * j) - 1) := by decide
      _ ≤ 2 ^ (m * m) * ∏ j ∈ Finset.Icc 1 m, (2 ^ (2 * j) - 1) := hmono_m 4 m 2 (by decide) hm4 (by decide)
      _ ≤ q ^ (m * m) * ∏ j ∈ Finset.Icc 1 m, (q ^ (2 * j) - 1) := hmono_q m 2 q (by omega) (by decide) hq

/-- Even orthogonal order upper bound: `pomegaEvenOrder eps k q < 2 * q ^ (2 * k^2 - k)` (`k ≥ 3, q ≥ 2`). -/
private lemma pomegaEvenOrder_lt_two_pow (eps : Bool) (k q : ℕ) (hk : 3 ≤ k) (hq : 2 ≤ q) :
    pomegaEvenOrder eps k q < 2 * q ^ (2 * k ^ 2 - k) := by
  unfold pomegaEvenOrder
  calc (q ^ (k * (k - 1)) * (if eps then q ^ k - 1 else q ^ k + 1) *
        ∏ j ∈ Finset.Icc 1 (k - 1), (q ^ (2 * j) - 1)) /
        Nat.gcd 4 (if eps then q ^ k - 1 else q ^ k + 1)
      ≤ q ^ (k * (k - 1)) * (if eps then q ^ k - 1 else q ^ k + 1) *
        ∏ j ∈ Finset.Icc 1 (k - 1), (q ^ (2 * j) - 1) := Nat.div_le_self _ _
    _ < 2 * q ^ (2 * k ^ 2 - k) := by
      have htop : (if eps then q ^ k - 1 else q ^ k + 1) < 2 * q ^ k := by
        have hpos : 2 ≤ q ^ k := le_trans hq (le_self_pow₀ (by omega) (by omega))
        split_ifs <;> omega
      have hprod_lt : ∏ j ∈ Finset.Icc 1 (k - 1), (q ^ (2 * j) - 1) ≤
          ∏ j ∈ Finset.Icc 1 (k - 1), q ^ (2 * j) := by
        apply Finset.prod_le_prod
        intro j _; exact Nat.sub_le _ 1
      have hprod_eq : ∏ j ∈ Finset.Icc 1 (k - 1), q ^ (2 * j) = q ^ ((k - 1) * k) := by
        have hk1 : 1 ≤ k - 1 := by omega
        have hgen : ∀ n : ℕ, 1 ≤ n → ∏ j ∈ Finset.Icc 1 n, q ^ (2 * j) = q ^ (n * (n + 1)) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [prod_Icc_succ 1 m (by omega), ih, ← pow_add]
            congr 1; ring
        have h := hgen (k - 1) hk1
        have : k - 1 + 1 = k := by omega
        rwa [this] at h
      rw [hprod_eq] at hprod_lt
      have hexp : 2 * k ^ 2 - k = k * (k - 1) + k + (k - 1) * k := by
        obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
        have ha : t + 1 - 1 = t := by omega
        rw [ha]
        have hge : t + 1 ≤ 2 * (t + 1) ^ 2 := by nlinarith
        zify [hge]; ring
      rw [hexp, pow_add, pow_add]
      have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 (k - 1), (q ^ (2 * j) - 1) := by
        apply Finset.prod_pos
        intro j hj
        rw [Finset.mem_Icc] at hj
        have : 4 ≤ q ^ (2 * j) := le_trans (by decide : 4 ≤ 2 ^ 2)
          (le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) (by omega)))
        omega
      calc q ^ (k * (k - 1)) * (if eps then q ^ k - 1 else q ^ k + 1) *
            ∏ j ∈ Finset.Icc 1 (k - 1), (q ^ (2 * j) - 1)
          ≤ q ^ (k * (k - 1)) * (if eps then q ^ k - 1 else q ^ k + 1) * q ^ ((k - 1) * k) :=
            Nat.mul_le_mul_left _ hprod_lt
        _ < q ^ (k * (k - 1)) * (2 * q ^ k) * q ^ ((k - 1) * k) := by
            have hlt1 := Nat.mul_lt_mul_of_pos_left htop (by positivity : 0 < q ^ (k * (k - 1)))
            exact Nat.mul_lt_mul_of_pos_right hlt1 (by positivity)
        _ = 2 * (q ^ (k * (k - 1)) * q ^ k * q ^ ((k - 1) * k)) := by ring

/-- Even orthogonal minimum order at `m ≥ 4, q ≥ 2`: always `> pslOrder 5 2`. -/
private lemma pomegaEvenOrder_gt_psl5 (eps : Bool) (m q : ℕ) (hm : 4 ≤ m) (hq : 2 ≤ q) :
    pslOrder 5 2 < pomegaEvenOrder eps m q := by
  unfold pomegaEvenOrder
  have hd_le4 : Nat.gcd 4 (if eps then q ^ m - 1 else q ^ m + 1) ≤ 4 :=
    Nat.gcd_le_left _ (by decide)
  have hd_pos : 0 < Nat.gcd 4 (if eps then q ^ m - 1 else q ^ m + 1) :=
    Nat.gcd_pos_of_pos_left _ (by decide)
  have htop_ge : 2 ^ 4 - 1 ≤ if eps then q ^ m - 1 else q ^ m + 1 := by
    have : 2 ^ 4 ≤ q ^ m := le_trans (Nat.pow_le_pow_left hq 4) (Nat.pow_le_pow_right (by omega) hm)
    split_ifs <;> omega
  have hprod_ge : ∏ j ∈ Finset.Icc 1 3, (2 ^ (2 * j) - 1) ≤
      ∏ j ∈ Finset.Icc 1 (m - 1), (q ^ (2 * j) - 1) := by
    calc ∏ j ∈ Finset.Icc 1 3, (2 ^ (2 * j) - 1)
        ≤ ∏ j ∈ Finset.Icc 1 3, (q ^ (2 * j) - 1) :=
          Finset.prod_le_prod (fun j _ =>
            Nat.sub_le_sub_right (Nat.pow_le_pow_left hq _) 1)
      _ ≤ ∏ j ∈ Finset.Icc 1 (m - 1), (q ^ (2 * j) - 1) :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.Icc_subset_Icc_right (by omega))
            (fun j hj _ => by
              rw [Finset.mem_Icc] at hj
              have : 4 ≤ q ^ (2 * j) := le_trans (by decide : 4 ≤ 2 ^ 2)
                (le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) (by omega)))
              omega)
  have hpow_ge : 2 ^ 12 ≤ q ^ (m * (m - 1)) := by
    have : 12 ≤ m * (m - 1) := by
      have : 3 ≤ m - 1 := by omega
      nlinarith
    exact le_trans (Nat.pow_le_pow_left hq 12) (Nat.pow_le_pow_right (by omega) this)
  have hbase : 4 * (pslOrder 5 2 + 1) ≤ 2 ^ 12 * (2 ^ 4 - 1) * ∏ j ∈ Finset.Icc 1 3, (2 ^ (2 * j) - 1) := by
    decide
  have hN : 4 * (pslOrder 5 2 + 1) ≤
      q ^ (m * (m - 1)) * (if eps then q ^ m - 1 else q ^ m + 1) *
        ∏ j ∈ Finset.Icc 1 (m - 1), (q ^ (2 * j) - 1) :=
    le_trans hbase (Nat.mul_le_mul (Nat.mul_le_mul hpow_ge htop_ge) hprod_ge)
  have hdiv : pslOrder 5 2 + 1 ≤
      (q ^ (m * (m - 1)) * (if eps then q ^ m - 1 else q ^ m + 1) *
        ∏ j ∈ Finset.Icc 1 (m - 1), (q ^ (2 * j) - 1)) /
        Nat.gcd 4 (if eps then q ^ m - 1 else q ^ m + 1) :=
    (Nat.le_div_iff_mul_le hd_pos).mpr (by nlinarith)
  dsimp only
  omega

/-- Even orthogonal ratio lower bound:
`q^(4*m - 3) * pomegaEvenOrder eps' (m - 1) q < 4 * pomegaEvenOrder eps m q` (`m ≥ 4, q ≥ 2`). -/
private lemma pomegaEvenOrder_ratio_gt (eps eps' : Bool) (m q : ℕ) (hm : 4 ≤ m) (hq : 2 ≤ q) :
    q ^ (4 * m - 3) * pomegaEvenOrder eps' (m - 1) q < 4 * pomegaEvenOrder eps m q := by
  set top := if eps then q ^ m - 1 else q ^ m + 1
  set top' := if eps' then q ^ (m - 1) - 1 else q ^ (m - 1) + 1
  set d := Nat.gcd 4 top
  set d' := Nat.gcd 4 top'
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by decide)
  have hd'_pos : 0 < d' := Nat.gcd_pos_of_pos_left _ (by decide)
  -- Key observation: if `q` is even, `top` is odd so `d = 1`; if `q` is odd, `top'` is even so `2 ∣ d'`!
  -- Thus ALWAYS `d ≤ 2 * d'`!
  have hd_le_2d' : d ≤ 2 * d' := by
    rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
    · -- `q = 2*t` even ⇒ `top` is odd ⇒ `d = 1`!
      have hqm_ev : Even (q ^ m) := by
        rw [ht]
        have hm1 : 1 ≤ m := by omega
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ]; exact ⟨t * (2 * t) ^ k, by ring⟩
      have htop_odd : ¬ (2 ∣ top) := by
        rcases hqm_ev with ⟨u, hu⟩
        have hu1 : 1 ≤ u := by
          have : 16 ≤ q ^ m := le_trans (by decide : 16 ≤ 2 ^ 4)
            (le_trans (Nat.pow_le_pow_left hq 4) (Nat.pow_le_pow_right (by omega) hm))
          omega
        simp only [top]
        split_ifs <;> omega
      have hd1 : d = 1 := by
        have hd_dvd4 : d ∣ 4 := Nat.gcd_dvd_left 4 top
        have hd_dvd_top : d ∣ top := Nat.gcd_dvd_right 4 top
        have hle4 : d ≤ 4 := Nat.le_of_dvd (by decide) hd_dvd4
        interval_cases d
        · rfl
        · exact (htop_odd hd_dvd_top).elim
        · omega
        · exact (htop_odd (dvd_trans (by decide : 2 ∣ 4) hd_dvd_top)).elim
      omega
    · -- `q = 2*t + 1` odd ⇒ `top'` is even ⇒ `2 ∣ d'` ⇒ `d ≤ 4 ≤ 2 * d'`!
      have hqm1_odd : Odd (q ^ (m - 1)) := Odd.pow ⟨t, ht⟩
      have htop'_ev : 2 ∣ top' := by
        rcases hqm1_odd with ⟨u, hu⟩
        simp only [top']
        split_ifs
        · exact ⟨u, by omega⟩
        · exact ⟨u + 1, by omega⟩
      have h2d' : 2 ∣ d' := Nat.dvd_gcd (by decide : 2 ∣ 4) htop'_ev
      have hd'_ge2 : 2 ≤ d' := Nat.le_of_dvd hd'_pos h2d'
      have hd_le4 : d ≤ 4 := Nat.gcd_le_left top (by decide)
      omega
  set P := ∏ j ∈ Finset.Icc 1 (m - 2), (q ^ (2 * j) - 1)
  have hP_pos : 1 ≤ P := by
    change 0 < ∏ j ∈ Finset.Icc 1 (m - 2), (q ^ (2 * j) - 1)
    apply Finset.prod_pos
    intro j hj
    rw [Finset.mem_Icc] at hj
    have : 4 ≤ q ^ (2 * j) := le_trans (by decide : 4 ≤ 2 ^ 2)
      (le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  set N := q ^ (m * (m - 1)) * top * ∏ j ∈ Finset.Icc 1 (m - 1), (q ^ (2 * j) - 1)
  set N' := q ^ ((m - 1) * (m - 1 - 1)) * top' * P
  have hN_eq : N = q ^ (2 * m - 2) * (q ^ (2 * m - 2) - 1) * top * (q ^ ((m - 1) * (m - 1 - 1)) * P) := by
    simp only [N, P]
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    conv_lhs => arg 2; rw [hm1]
    rw [prod_Icc_succ 1 (m - 2) (by omega), ← hm1]
    have hexp : m * (m - 1) = (2 * m - 2) + (m - 1) * (m - 1 - 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
      have ha : t + 2 - 1 = t + 1 := by omega
      have hb : t + 1 - 1 = t := by omega
      have hc : 2 * (t + 2) - 2 = 2 * t + 2 := by omega
      rw [ha, hb, hc]; ring
    have h2m : 2 * (m - 1) = 2 * m - 2 := by omega
    rw [hexp, pow_add, h2m]
    ring
  -- Check `top' * (q^(4m-3) + 16) ≤ 2 * q^(2m-2) * (q^(2m-2) - 1) * top`!
  have hcoef : top' * q ^ (4 * m - 3) + 16 ≤ 2 * (q ^ (2 * m - 2) * (q ^ (2 * m - 2) - 1) * top) := by
    have hq_m1 : 8 ≤ q ^ (m - 1) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
        _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hqm : q ^ m = q * q ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have htop_lb : q ^ m - 1 ≤ top := by simp only [top]; split_ifs <;> omega
    have htop'_ub : top' ≤ q ^ (m - 1) + 1 := by simp only [top']; split_ifs <;> omega
    -- `2 * (q^(2m-2) - 1) * (q^m - 1) ≥ (q^(m-1) + 1) * q^(2m-1) + 16`!
    -- Wait: `q^(2m-2) * q^(2m-1) = q^(4m-3)`.
    have hpow_split : q ^ (4 * m - 3) = q ^ (2 * m - 2) * q ^ (2 * m - 1) := by
      rw [← pow_add]; congr 1; omega
    have h2m1 : q ^ (2 * m - 1) = q * q ^ (2 * m - 2) := by
      rw [← pow_succ', show (2 * m - 2) + 1 = 2 * m - 1 by omega]
    have h2m2 : 64 ≤ q ^ (2 * m - 2) := by
      calc 64 = 2 ^ 6 := by decide
        _ ≤ q ^ 6 := Nat.pow_le_pow_left hq 6
        _ ≤ q ^ (2 * m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmain : (q ^ (m - 1) + 1) * (q * q ^ (2 * m - 2)) + 16 ≤
        2 * (q ^ (2 * m - 2) - 1) * (q * q ^ (m - 1) - 1) := by
      zify [show 1 ≤ q ^ (2 * m - 2) by omega, show 1 ≤ q * q ^ (m - 1) by nlinarith]
      set A : ℤ := (q : ℤ) ^ (2 * m - 2)
      set B : ℤ := (q : ℤ) ^ (m - 1)
      have hA : (64 : ℤ) ≤ A := by
        change (64 : ℤ) ≤ (q : ℤ) ^ (2 * m - 2); exact_mod_cast h2m2
      have hB : (8 : ℤ) ≤ B := by
        change (8 : ℤ) ≤ (q : ℤ) ^ (m - 1); exact_mod_cast hq_m1
      have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      have hBA : B ≤ A := by
        change (q : ℤ) ^ (m - 1) ≤ (q : ℤ) ^ (2 * m - 2)
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ q) (show m - 1 ≤ 2 * m - 2 by omega)
      have hqAB : 7 * (q : ℤ) * A ≤ (q : ℤ) * A * (B - 1) := by
        have hpos : (0 : ℤ) ≤ (q : ℤ) * A := by nlinarith
        nlinarith
      have hqBA : (q : ℤ) * B ≤ (q : ℤ) * A := mul_le_mul_of_nonneg_left hBA (by omega)
      nlinarith
    calc top' * q ^ (4 * m - 3) + 16
        ≤ (q ^ (m - 1) + 1) * q ^ (4 * m - 3) + 16 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ htop'_ub) 16
      _ = q ^ (2 * m - 2) * ((q ^ (m - 1) + 1) * (q * q ^ (2 * m - 2))) + 16 := by
          rw [hpow_split, h2m1]; ring
      _ ≤ q ^ (2 * m - 2) * ((q ^ (m - 1) + 1) * (q * q ^ (2 * m - 2)) + 16) := by
          have : 1 ≤ q ^ (2 * m - 2) := by omega
          nlinarith
      _ ≤ q ^ (2 * m - 2) * (2 * (q ^ (2 * m - 2) - 1) * (q * q ^ (m - 1) - 1)) :=
          Nat.mul_le_mul_left _ hmain
      _ = 2 * (q ^ (2 * m - 2) * (q ^ (2 * m - 2) - 1) * (q ^ m - 1)) := by
          rw [hqm]; ring
      _ ≤ 2 * (q ^ (2 * m - 2) * (q ^ (2 * m - 2) - 1) * top) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ htop_lb)
  -- Now compare `q^(4m-3) * (N' / d') < 4 * (N / d)` using `d ≤ 2 * d'`!
  have hQ_pos : 1 ≤ q ^ ((m - 1) * (m - 1 - 1)) * P :=
    Nat.mul_pos (pow_pos (by omega) _) hP_pos
  have hN'_mul : d' * (N' / d') ≤ N' := Nat.mul_div_le N' d'
  have hN_div : d * (N / d) + d > N := by
    have := Nat.div_add_mod N d
    have hmod := Nat.mod_lt N hd_pos
    omega
  have hd_le4 : d ≤ 4 := Nat.gcd_le_left top (by decide)
  have hmulN : d * (q ^ (4 * m - 3) * (N' / d')) + 4 * d ≤ 4 * N := by
    have h1 : d * (q ^ (4 * m - 3) * (N' / d')) ≤ 2 * q ^ (4 * m - 3) * N' := by
      have hdN' : d * (N' / d') ≤ 2 * N' := by nlinarith
      calc d * (q ^ (4 * m - 3) * (N' / d')) = q ^ (4 * m - 3) * (d * (N' / d')) := by ring
        _ ≤ q ^ (4 * m - 3) * (2 * N') := Nat.mul_le_mul_left _ hdN'
        _ = 2 * q ^ (4 * m - 3) * N' := by ring
    have h2 : 2 * q ^ (4 * m - 3) * N' + 4 * d ≤ 4 * N := by
      rw [hN_eq]
      simp only [N']
      nlinarith
    omega
  change q ^ (4 * m - 3) * (N' / d') < 4 * (N / d)
  nlinarith

/-- Pure-`ℕ` elimination of all 9 non-`Sz` generic exceptional families. -/
private lemma exceptional_generic_elim (fam : ExceptionalFamily) (q g cardQ cardT : ℕ)
    (hg : 5 ≤ g)
    (hqmin : (exceptionalParams fam).2.2.2 ≤ q)
    (hdmax_pos : (exceptionalParams fam).2.1 > 0)
    (hQ_lb : (exceptionalParams fam).2.2.1 * q ^ (exceptionalParams fam).1 < 100 * cardQ)
    (hQ_ub : cardQ ≤ pslOrder g 2)
    (hT_lb : pslOrder (g - 1) 2 ≤ cardT)
    (hT_ub : cardT < q ^ (exceptionalParams fam).2.1) : False := by
  have hQ4 : 4 * cardQ < 3 * 2 ^ (g ^ 2 - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 hQ_ub) (four_mul_pslOrder_two_lt g (by omega))
  have hT_pow : 2 ^ ((g - 1) ^ 2 - 2) < cardT :=
    lt_of_lt_of_le (pslOrder_two_gt_pow (g - 1) (by omega)) hT_lb
  -- Combine `c1 * q^D < 100 * cardQ` (`400 * cardQ < 300 * 2^(g^2-1) ⇒ 100 * cardQ < 75 * 2^(g^2-1)`)
  -- with `2^((g-1)^2 - 2) < q^Dmax`:
  -- `(c1 * 2^((g-1)^2 - 2)^...)` ⇒ `c1^Dmax * 2^(D * ((g-1)^2 - 2)) < (75 * 2^(g^2 - 1))^Dmax`!
  have hcomb : ∀ (D Dmax c1 qmin gmin K : ℕ),
      exceptionalParams fam = (D, Dmax, c1, qmin) →
      4 ≤ gmin →
      75 * 2 ^ ((gmin - 1) ^ 2 - 1) ≤ c1 * qmin ^ D →
      (75 : ℕ) ^ Dmax ≤ c1 ^ Dmax * 2 ^ K →
      (∀ g' : ℕ, gmin ≤ g' → Dmax * (g' ^ 2 - 1) + K ≤ D * ((g' - 1) ^ 2 - 2)) →
      False := by
    intro D Dmax c1 qmin gmin K hpar hgmin4 hpow_chk hK_chk hquad
    rw [hpar] at hqmin hdmax_pos hQ_lb hT_ub
    dsimp only at hqmin hdmax_pos hQ_lb hT_ub
    have hgmin_chk : 100 * pslOrder (gmin - 1) 2 ≤ c1 * qmin ^ D := by
      have hlt := four_mul_pslOrder_two_lt (gmin - 1) (by omega)
      omega
    -- First deduce `gmin ≤ g` from `100 * pslOrder (gmin - 1) 2 ≤ c1 * qmin^D < 100 * pslOrder g 2`!
    have hgmin_le : gmin ≤ g := by
      by_contra hlt
      push Not at hlt
      have hpsl_le : pslOrder g 2 ≤ pslOrder (gmin - 1) 2 :=
        pslOrder_two_mono (by omega) (by omega)
      have hq_pow : qmin ^ D ≤ q ^ D := Nat.pow_le_pow_left hqmin D
      have : c1 * qmin ^ D ≤ c1 * q ^ D := Nat.mul_le_mul_left c1 hq_pow
      omega
    have h100Q : 100 * cardQ < 75 * 2 ^ (g ^ 2 - 1) := by omega
    have hc1qD : c1 * q ^ D < 75 * 2 ^ (g ^ 2 - 1) := lt_trans hQ_lb h100Q
    have h2T : 2 ^ ((g - 1) ^ 2 - 2) < q ^ Dmax := lt_trans hT_pow hT_ub
    have hpow1 : (c1 * q ^ D) ^ Dmax < (75 * 2 ^ (g ^ 2 - 1)) ^ Dmax :=
      Nat.pow_lt_pow_left hc1qD (by omega)
    have hpow2 : (2 ^ ((g - 1) ^ 2 - 2)) ^ D < (q ^ Dmax) ^ D :=
      Nat.pow_lt_pow_left h2T (by
        intro hD
        subst hD
        have := hquad g hgmin_le
        have : 0 < Dmax * (g ^ 2 - 1) + K := by
          have : 1 ≤ g ^ 2 - 1 := by
            have : 25 ≤ g ^ 2 := by nlinarith
            omega
          nlinarith
        omega)
    have hmul_pow : c1 ^ Dmax * 2 ^ (D * ((g - 1) ^ 2 - 2)) <
        75 ^ Dmax * 2 ^ (Dmax * (g ^ 2 - 1)) := by
      have hc1_pos : 0 < c1 ^ Dmax := by
        have hc1 : 0 < c1 := by
          by_contra hc0; push Not at hc0
          have hc : c1 = 0 := by omega
          rw [hc, zero_mul] at hgmin_chk
          have := pslOrder_two_pos (gmin - 1)
          omega
        exact pow_pos hc1 _
      calc c1 ^ Dmax * 2 ^ (D * ((g - 1) ^ 2 - 2))
          = c1 ^ Dmax * (2 ^ ((g - 1) ^ 2 - 2)) ^ D := by rw [← pow_mul, mul_comm D]
        _ < c1 ^ Dmax * (q ^ Dmax) ^ D := Nat.mul_lt_mul_of_pos_left hpow2 hc1_pos
        _ = (c1 * q ^ D) ^ Dmax := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm Dmax]
        _ < (75 * 2 ^ (g ^ 2 - 1)) ^ Dmax := hpow1
        _ = 75 ^ Dmax * 2 ^ (Dmax * (g ^ 2 - 1)) := by rw [mul_pow, ← pow_mul, mul_comm (g ^ 2 - 1)]
    have hge : 75 ^ Dmax * 2 ^ (Dmax * (g ^ 2 - 1)) ≤ c1 ^ Dmax * 2 ^ (D * ((g - 1) ^ 2 - 2)) := by
      calc 75 ^ Dmax * 2 ^ (Dmax * (g ^ 2 - 1))
          ≤ (c1 ^ Dmax * 2 ^ K) * 2 ^ (Dmax * (g ^ 2 - 1)) := Nat.mul_le_mul_right _ hK_chk
        _ = c1 ^ Dmax * 2 ^ (Dmax * (g ^ 2 - 1) + K) := by rw [mul_assoc, ← pow_add, add_comm K]
        _ ≤ c1 ^ Dmax * 2 ^ (D * ((g - 1) ^ 2 - 2)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hquad g hgmin_le))
    omega
  -- Helper: `75 * 2^a ≤ c1 * 2^b` when `a ≤ b` and `75 ≤ c1 * 2^(b - a)`
  have hpow2_chk : ∀ (a b c1 : ℕ), a ≤ b → 75 ≤ c1 * 2 ^ (b - a) → 75 * 2 ^ a ≤ c1 * 2 ^ b := by
    intro a b c1 hab h75
    have : 2 ^ b = 2 ^ (b - a) * 2 ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
    rw [this, ← mul_assoc]
    exact Nat.mul_le_mul_right _ h75
  have hquad_helper : ∀ (D Dmax K gmin : ℕ), 4 ≤ gmin →
      (∀ g' : ℤ, (gmin : ℤ) ≤ g' → (Dmax : ℤ) * (g' ^ 2 - 1) + K ≤ (D : ℤ) * ((g' - 1) ^ 2 - 2)) →
      ∀ g' : ℕ, gmin ≤ g' → Dmax * (g' ^ 2 - 1) + K ≤ D * ((g' - 1) ^ 2 - 2) := by
    intro D Dmax K gmin hg4 hZ g' hg'
    have h1 : 1 ≤ g' ^ 2 := by nlinarith
    have h2 : 2 ≤ (g' - 1) ^ 2 := by
      have h' : 2 ≤ g' - 1 := by omega
      nlinarith
    have h3 : 1 ≤ g' := by omega
    zify [h1, h2, h3]
    exact hZ g' (by exact_mod_cast hg')
  cases fam with
  | Sz =>
    simp [exceptionalParams] at hdmax_pos
  | Ree2G2 =>
    exact hcomb 7 3 96 27 6 0 rfl (by decide)
      (by
        calc 75 * 2 ^ ((6 - 1) ^ 2 - 1) ≤ 96 * (2 ^ 4) ^ 7 := by
              rw [← pow_mul]; exact hpow2_chk 24 28 96 (by decide) (by decide)
          _ ≤ 96 * 27 ^ 7 := Nat.mul_le_mul_left 96 (Nat.pow_le_pow_left (by decide) 7))
      (by decide)
      (hquad_helper 7 3 0 6 (by decide) (fun g' hg' => by norm_num at hg' ⊢; nlinarith))
  | G2 =>
    exact hcomb 14 8 87 4 6 0 rfl (by decide)
      (by
        have : (4 : ℕ) ^ 14 = 2 ^ 28 := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
        rw [this]; exact hpow2_chk 24 28 87 (by decide) (by decide))
      (by decide)
      (hquad_helper 14 8 0 6 (by decide) (fun g' hg' => by norm_num at hg' ⊢; nlinarith))
  | D4_3 =>
    exact hcomb 28 9 78 2 6 0 rfl (by decide)
      (hpow2_chk 24 28 78 (by decide) (by decide))
      (by decide)
      (hquad_helper 28 9 0 6 (by decide) (fun g' hg' => by norm_num at hg' ⊢; nlinarith))
  | Ree2F4 =>
    exact hcomb 26 8 87 8 9 0 rfl (by decide)
      (by
        have : (8 : ℕ) ^ 26 = 2 ^ 78 := by rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul]
        rw [this]; exact hpow2_chk 63 78 87 (by decide) (by decide))
      (by decide)
      (hquad_helper 26 8 0 9 (by decide) (fun g' hg' => by norm_num at hg' ⊢; nlinarith))
  | F4 =>
    exact hcomb 52 36 73 2 8 36 rfl (by decide)
      (hpow2_chk 48 52 73 (by decide) (by decide))
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) 36)
      (hquad_helper 52 36 36 8 (by decide) (fun g' hg' => by norm_num at hg' ⊢; nlinarith))
  | E6 =>
    exact hcomb 78 45 20 2 9 90 rfl (by decide)
      (hpow2_chk 63 78 20 (by decide) (by decide))
      (by
        have : 2 ^ 90 = 4 ^ 45 := by rw [show 90 = 2 * 45 by decide, pow_mul]; rfl
        rw [this, ← mul_pow]; exact Nat.pow_le_pow_left (by decide) 45)
      (hquad_helper 78 45 90 9 (by decide) (fun g' hg' => by norm_num at hg' ⊢; nlinarith))
  | E6_2 =>
    exact hcomb 78 45 20 2 9 90 rfl (by decide)
      (hpow2_chk 63 78 20 (by decide) (by decide))
      (by
        have : 2 ^ 90 = 4 ^ 45 := by rw [show 90 = 2 * 45 by decide, pow_mul]; rfl
        rw [this, ← mul_pow]; exact Nat.pow_le_pow_left (by decide) 45)
      (hquad_helper 78 45 90 9 (by decide) (fun g' hg' => by norm_num at hg' ⊢; nlinarith))
  | E7 =>
    exact hcomb 133 78 35 2 12 156 rfl (by decide)
      (hpow2_chk 120 133 35 (by decide) (by decide))
      (by
        have : 2 ^ 156 = 4 ^ 78 := by rw [show 156 = 2 * 78 by decide, pow_mul]; rfl
        rw [this, ← mul_pow]; exact Nat.pow_le_pow_left (by decide) 78)
      (hquad_helper 133 78 156 12 (by decide) (fun g' hg' => by norm_num at hg' ⊢; nlinarith))
  | E8 =>
    exact hcomb 248 133 74 2 16 133 rfl (by decide)
      (hpow2_chk 224 248 74 (by decide) (by decide))
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) 133)
      (hquad_helper 248 133 133 16 (by decide) (fun g' hg' => by norm_num at hg' ⊢; nlinarith))

end FamilyElimination

/-! ## Section 3: Theorem 4.1 & Theorem 1.2 Part 1 -/

section MainMinimality

/-- Helper: if a central subgroup `Z ≤ G` has cyclic quotient `G ⧸ Z`, then `G` is abelian. -/
private lemma isAbelian_of_central_quotient_cyclic {G : Type*} [Group G]
    (Z : Subgroup G) (hZ_cent : ∀ z ∈ Z, ∀ w : G, z * w = w * z)
    [Z.Normal] [IsCyclic (G ⧸ Z)] : IsAbelianGroup G := by
  obtain ⟨q0, hq0⟩ := IsCyclic.exists_generator (α := G ⧸ Z)
  obtain ⟨g0, rfl⟩ := QuotientGroup.mk'_surjective Z q0
  intro u v
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq0 (QuotientGroup.mk' Z u))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hq0 (QuotientGroup.mk' Z v))
  have hu_z : g0 ^ (-m) * u ∈ Z := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' Z (g0 ^ (-m) * u) = 1
    rw [map_mul, map_zpow, ← hm, ← zpow_add, neg_add_cancel, zpow_zero]
  have hv_z : g0 ^ (-n) * v ∈ Z := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' Z (g0 ^ (-n) * v) = 1
    rw [map_mul, map_zpow, ← hn, ← zpow_add, neg_add_cancel, zpow_zero]
  set zu := g0 ^ (-m) * u
  set zv := g0 ^ (-n) * v
  have hu_eq : u = g0 ^ m * zu := by simp [zu]
  have hv_eq : v = g0 ^ n * zv := by simp [zv]
  rw [hu_eq, hv_eq]
  have c1 := hZ_cent zu hu_z
  have c2 := hZ_cent zv hv_z
  calc g0 ^ m * zu * (g0 ^ n * zv)
      = g0 ^ m * (zu * g0 ^ n) * zv := by group
    _ = g0 ^ m * (g0 ^ n * zu) * zv := by rw [c1 (g0 ^ n)]
    _ = (g0 ^ m * g0 ^ n) * (zu * zv) := by group
    _ = (g0 ^ n * g0 ^ m) * (zv * zu) := by rw [← zpow_add, add_comm m n, zpow_add, c1 zv]
    _ = g0 ^ n * (g0 ^ m * zv) * zu := by group
    _ = g0 ^ n * (zv * g0 ^ m) * zu := by rw [← c2 (g0 ^ m)]
    _ = g0 ^ n * zv * (g0 ^ m * zu) := by group

/-- Helper: every finite subgroup of `DihedralGroup m` is abelian or dihedral. -/
private lemma subgroup_dihedral_abelian_or_dihedral {m : ℕ}
    (H : Subgroup (DihedralGroup m)) [Fintype H] : IsAbelianOrDihedral H := by
  let rotSub : Subgroup (DihedralGroup m) :=
    { carrier := { x | ∃ k, x = DihedralGroup.r k }
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, rfl⟩ }
  have : IsCyclic rotSub := by
    let frot : Multiplicative (ZMod m) →* rotSub :=
      { toFun := fun k => ⟨DihedralGroup.r (Multiplicative.toAdd k), ⟨_, rfl⟩⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    have hsurj : Function.Surjective frot := by
      rintro ⟨_, ⟨k, rfl⟩⟩; exact ⟨Multiplicative.ofAdd k, rfl⟩
    exact isCyclic_of_surjective frot hsurj
  let Hrot : Subgroup H := rotSub.subgroupOf H
  have : IsCyclic Hrot := by
    let embR : Hrot →* rotSub :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hinjR : Function.Injective embR :=
      fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : rotSub => z.1) h))
    let eR : Hrot ≃* embR.range :=
      MulEquiv.ofBijective embR.rangeRestrict
        ⟨fun a b h => hinjR (congrArg Subtype.val h), embR.rangeRestrict_surjective⟩
    exact isCyclic_of_surjective eR.symm.toMonoidHom eR.symm.surjective
  by_cases hAll : ∀ x : H, x ∈ Hrot
  · left
    intro a b
    obtain ⟨ka, hka⟩ := hAll a
    obtain ⟨kb, hkb⟩ := hAll b
    apply Subtype.ext
    change H.subtype a * H.subtype b = H.subtype b * H.subtype a
    rw [hka, hkb, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
  · right
    push Not at hAll
    obtain ⟨s, hs_not⟩ := hAll
    have hs_sr : ∃ k : ZMod m, s.1 = DihedralGroup.sr k := by
      cases hs1 : s.1 with
      | r k => exact (hs_not ⟨k, hs1⟩).elim
      | sr k => exact ⟨k, rfl⟩
    obtain ⟨ks, hks⟩ := hs_sr
    have hs2 : s * s = 1 := by
      apply Subtype.ext; change s.1 * s.1 = 1
      rw [hks, DihedralGroup.sr_mul_sr, sub_self]; rfl
    have hcov : ∀ x : H, x ∈ Hrot ∨ s * x ∈ Hrot := by
      intro x
      cases hx1' : x.1 with
      | r k => exact Or.inl ⟨k, hx1'⟩
      | sr k =>
        right
        refine ⟨k - ks, ?_⟩
        change s.1 * x.1 = DihedralGroup.r (k - ks)
        rw [hks, hx1', DihedralGroup.sr_mul_sr]
    have hinv : ∀ h ∈ Hrot, s * h * s⁻¹ = h⁻¹ := by
      rintro h ⟨k, hk⟩
      apply Subtype.ext
      have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
      rw [hs_inv]
      change s.1 * H.subtype h * s.1 = (H.subtype h)⁻¹
      rw [hks, hk, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      have hsub : ks - (ks + k) = -k := by ring
      rw [hsub]; rfl
    exact isDihedralGroup_of_cyclic_index2 Hrot s hs_not hs2 hcov hinv

/-- Helper: a simple non-abelian finite group cannot have order `128, 144, 160, 162`. -/
private lemma no_simple_card_128_144_160_162 (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q]
    (hQ : ¬ IsAbelianGroup Q)
    (hidx7 : ∀ K : Subgroup Q, K ≠ ⊤ → 7 ≤ K.index) :
    Fintype.card Q ≠ 128 ∧ Fintype.card Q ≠ 144 ∧
    Fintype.card Q ≠ 160 ∧ Fintype.card Q ≠ 162 := by
  classical
  have hnot_norm_syl : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p Q),
      1 < Nat.card P → Nat.card P < Fintype.card Q → 7 ≤ Fintype.card (Sylow p Q) := by
    intro p _ P hP1 hPlt
    have hnot_top : Subgroup.normalizer (P.toSubgroup : Set Q) ≠ ⊤ := by
      intro htop
      have : P.toSubgroup.Normal := ⟨fun n hn g => by
        have hg : g ∈ Subgroup.normalizer (P.toSubgroup : Set Q) := htop ▸ Subgroup.mem_top g
        have hmem := (Subgroup.mem_normalizer_iff.mp hg n).mp hn
        simpa [mul_assoc] using hmem⟩
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hbot | hptop
      · rw [hbot, Nat.card_unique] at hP1; omega
      · rw [hptop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card] at hPlt; omega
    have hcard_eq : Fintype.card (Sylow p Q) = (Subgroup.normalizer (P.toSubgroup : Set Q)).index := by
      rw [← Nat.card_eq_fintype_card, Sylow.card_eq_index_normalizer P]; rfl
    rw [hcard_eq]
    exact hidx7 _ hnot_top
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `|Q| ≠ 128 = 2^7`
    intro hc128
    have hpg : IsPGroup 2 Q := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hc128]; rfl : Nat.card Q = 2 ^ 7)
    have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hZnt : Nontrivial (Subgroup.center Q) := hpg.center_nontrivial
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with hbot | htop
    · rw [hbot] at hZnt
      obtain ⟨a, b, hab⟩ := hZnt
      exact hab (Subsingleton.elim a b)
    · apply hQ; intro a b
      exact Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top b) a
  · -- `|Q| ≠ 144 = 2^4 * 3^2`
    intro hc144
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hfac2 : (Fintype.card Q).factorization 2 = 4 := by
      rw [hc144, show (144 : ℕ) = 2 ^ 4 * 3 ^ 2 from rfl,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
      simp
    have hfac3 : (Fintype.card Q).factorization 3 = 2 := by
      rw [hc144, show (144 : ℕ) = 2 ^ 4 * 3 ^ 2 from rfl,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
      simp
    obtain ⟨P2⟩ : Nonempty (Sylow 2 Q) := inferInstance
    obtain ⟨P3⟩ : Nonempty (Sylow 3 Q) := inferInstance
    have hP2_card : Nat.card P2 = 16 := by
      rw [P2.card_eq_multiplicity, Nat.card_eq_fintype_card, hfac2]; decide
    have hP3_card : Nat.card P3 = 9 := by
      rw [P3.card_eq_multiplicity, Nat.card_eq_fintype_card, hfac3]; decide
    have hn2_ge7 : 7 ≤ Fintype.card (Sylow 2 Q) := hnot_norm_syl 2 P2 (by omega) (by omega)
    have hn3_ge7 : 7 ≤ Fintype.card (Sylow 3 Q) := hnot_norm_syl 3 P3 (by omega) (by omega)
    have hn2_dvd : Fintype.card (Sylow 2 Q) ∣ 9 := by
      have hd := Sylow.card_dvd_index P2
      have hlag := Subgroup.card_mul_index P2.toSubgroup
      rw [hP2_card, Nat.card_eq_fintype_card, hc144] at hlag
      have : P2.toSubgroup.index = 9 := by omega
      rwa [← Nat.card_eq_fintype_card, ← this]
    have hn3_dvd : Fintype.card (Sylow 3 Q) ∣ 16 := by
      have hd := Sylow.card_dvd_index P3
      have hlag := Subgroup.card_mul_index P3.toSubgroup
      rw [hP3_card, Nat.card_eq_fintype_card, hc144] at hlag
      have : P3.toSubgroup.index = 16 := by omega
      rwa [← Nat.card_eq_fintype_card, ← this]
    have hn3_mod : Fintype.card (Sylow 3 Q) ≡ 1 [MOD 3] := by
      rw [← Nat.card_eq_fintype_card]; exact card_sylow_modEq_one 3 Q
    have hn2_eq9 : Fintype.card (Sylow 2 Q) = 9 := by
      have hle : Fintype.card (Sylow 2 Q) ≤ 9 := Nat.le_of_dvd (by decide) hn2_dvd
      interval_cases h : Fintype.card (Sylow 2 Q) <;> simp_all
    have hn3_eq16 : Fintype.card (Sylow 3 Q) = 16 := by
      have hle : Fintype.card (Sylow 3 Q) ≤ 16 := Nat.le_of_dvd (by decide) hn3_dvd
      interval_cases h : Fintype.card (Sylow 3 Q) <;> simp_all [Nat.ModEq]
    -- Case split: do all 16 Sylow 3-subgroups pairwise intersect trivially?
    by_cases hdisj : ∀ A B : Sylow 3 Q, A ≠ B → A.toSubgroup ⊓ B.toSubgroup = ⊥
    · -- Then the union of `A \ {1}` has `16 * 8 = 128` elements of 3-power order (none in any Sylow 2-subgroup)!
      -- Leaving `144 - 128 = 16` elements outside, so ALL 9 Sylow 2-subgroups (size 16) must be EQUAL!
      let U3 : Finset Q := Finset.univ.biUnion (fun A : Sylow 3 Q =>
        (Finset.univ.filter (fun g : Q => g ∈ A.toSubgroup ∧ g ≠ 1)))
      have hU3_card : U3.card = 128 := by
        rw [Finset.card_biUnion]
        · have hA8 : ∀ A : Sylow 3 Q, (Finset.univ.filter (fun g : Q => g ∈ A.toSubgroup ∧ g ≠ 1)).card = 8 := by
            intro A
            have hA9 : Fintype.card A.toSubgroup = 9 := by
              rw [← Nat.card_eq_fintype_card, A.card_eq_multiplicity, Nat.card_eq_fintype_card, hfac3]; decide
            have htot : (Finset.univ.filter (fun g : Q => g ∈ A.toSubgroup)).card = 9 := by
              rw [← Fintype.card_subtype]; exact hA9
            have h1 : (Finset.univ.filter (fun g : Q => g ∈ A.toSubgroup ∧ g ≠ 1)) =
                (Finset.univ.filter (fun g : Q => g ∈ A.toSubgroup)).erase 1 := by
              ext g; simp [and_comm]
            rw [h1, Finset.card_erase_of_mem (by simp [A.toSubgroup.one_mem]), htot]
          simp [hA8, hn3_eq16]
        · intro A _ B _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro g hgA hgB
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgA hgB
          have hmem : g ∈ A.toSubgroup ⊓ B.toSubgroup := ⟨hgA.1, hgB.1⟩
          rw [hdisj A B hne, Subgroup.mem_bot] at hmem
          exact hgA.2 hmem
      have hP2_disj_U3 : ∀ R : Sylow 2 Q, Disjoint (Finset.univ.filter (fun g : Q => g ∈ R.toSubgroup)) U3 := by
        intro R
        rw [Finset.disjoint_left]
        intro g hgR hgU
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgR
        rcases Finset.mem_biUnion.mp hgU with ⟨A, _, hgA⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgA
        have hd2 : orderOf g ∣ 16 := by
          have hR16 : Fintype.card R.toSubgroup = 16 := by
            rw [← Nat.card_eq_fintype_card, R.card_eq_multiplicity, Nat.card_eq_fintype_card, hfac2]; decide
          have := orderOf_dvd_card (x := (⟨g, hgR⟩ : R.toSubgroup))
          rw [← Subgroup.orderOf_coe, hR16] at this; exact this
        have hd3 : orderOf g ∣ 9 := by
          have hA9 : Fintype.card A.toSubgroup = 9 := by
            rw [← Nat.card_eq_fintype_card, A.card_eq_multiplicity, Nat.card_eq_fintype_card, hfac3]; decide
          have := orderOf_dvd_card (x := (⟨g, hgA.1⟩ : A.toSubgroup))
          rw [← Subgroup.orderOf_coe, hA9] at this; exact this
        have hd1 : orderOf g ∣ Nat.gcd 16 9 := Nat.dvd_gcd hd2 hd3
        have hgcd : Nat.gcd 16 9 = 1 := by decide
        rw [hgcd, Nat.dvd_one, orderOf_eq_one_iff] at hd1
        exact hgA.2 hd1
      -- Pick another Sylow 2-subgroup `R ≠ P2` (since `hn2_eq9 = 9 > 1`)!
      have : Nontrivial (Sylow 2 Q) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨R, hRne⟩ := exists_ne P2
      have hS1 : (Finset.univ.filter (fun g : Q => g ∈ P2.toSubgroup)).card = 16 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hP2_card
      have hS2 : (Finset.univ.filter (fun g : Q => g ∈ R.toSubgroup)).card = 16 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, R.card_eq_multiplicity,
          Nat.card_eq_fintype_card, hfac2]; decide
      have hcompl : (Finset.univ \ U3).card = 16 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hc144, hU3_card]
      have hsub1 : Finset.univ.filter (fun g : Q => g ∈ P2.toSubgroup) ⊆ Finset.univ \ U3 := by
        intro g hg; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, Finset.disjoint_left.mp (hP2_disj_U3 P2) hg⟩
      have hsub2 : Finset.univ.filter (fun g : Q => g ∈ R.toSubgroup) ⊆ Finset.univ \ U3 := by
        intro g hg; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, Finset.disjoint_left.mp (hP2_disj_U3 R) hg⟩
      have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
      have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
      have hR_eq : R = P2 := by
        apply Sylow.ext; ext g
        have := congrArg (g ∈ ·) (heq2.trans heq1.symm)
        simpa using this
      exact hRne hR_eq
    · -- Two distinct Sylow 3-subgroups `A ≠ B` intersect in `I := A ⊓ B` of order `3`!
      push Not at hdisj
      obtain ⟨A, B, hAB_ne, hI_ne⟩ := hdisj
      set I : Subgroup Q := A.toSubgroup ⊓ B.toSubgroup
      have hA9 : Nat.card A.toSubgroup = 9 := by
        rw [A.card_eq_multiplicity, Nat.card_eq_fintype_card, hfac3]; decide
      have hB9 : Nat.card B.toSubgroup = 9 := by
        rw [B.card_eq_multiplicity, Nat.card_eq_fintype_card, hfac3]; decide
      have hI_card3 : Nat.card I = 3 := by
        have hdvd : Nat.card I ∣ 9 := by
          have := Subgroup.card_dvd_of_le (inf_le_left : I ≤ A.toSubgroup)
          rwa [hA9] at this
        have hne1 : Nat.card I ≠ 1 := by
          intro h1
          apply hI_ne; rw [eq_bot_iff]; intro g hg
          have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
          exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim ⟨g, hg⟩ 1))
        have hne9 : Nat.card I ≠ 9 := by
          intro h9
          apply hAB_ne
          have hIA : I = A.toSubgroup := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
          have hIB : I = B.toSubgroup := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
          exact Sylow.ext (hIA.symm.trans hIB)
        have hle9 : Nat.card I ≤ 9 := Nat.le_of_dvd (by decide) hdvd
        interval_cases h : Nat.card I <;> simp_all
      -- Both `A` and `B` are abelian (order `3^2`!), so BOTH `A ≤ N_Q(I)` and `B ≤ N_Q(I)`!
      have h_ab9 : ∀ P : Sylow 3 Q, IsAbelianGroup P.toSubgroup := by
        intro P
        have hP9 : Nat.card P.toSubgroup = 9 := by
          rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card, hfac3]; decide
        have hpg : IsPGroup 3 P.toSubgroup := P.isPGroup'
        have : Nontrivial P.toSubgroup := Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
        have hZnt : Nontrivial (Subgroup.center P.toSubgroup) := hpg.center_nontrivial
        have hZ_ge3 : 3 ≤ Nat.card (Subgroup.center P.toSubgroup) := by
          have hdvd : Nat.card (Subgroup.center P.toSubgroup) ∣ 9 := by
            rw [← hP9]; exact Subgroup.card_subgroup_dvd_card _
          have hne1 : Nat.card (Subgroup.center P.toSubgroup) ≠ 1 := by
            intro h1
            have : Subsingleton (Subgroup.center P.toSubgroup) :=
              Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
            obtain ⟨a, b, hab⟩ := hZnt; exact hab (Subsingleton.elim a b)
          have hle9 : Nat.card (Subgroup.center P.toSubgroup) ≤ 9 := Nat.le_of_dvd (by decide) hdvd
          interval_cases h : Nat.card (Subgroup.center P.toSubgroup) <;> simp_all
        have hidx_le3 : (Subgroup.center P.toSubgroup).index = 1 ∨ (Subgroup.center P.toSubgroup).index = 3 := by
          have hlag := Subgroup.card_mul_index (Subgroup.center P.toSubgroup)
          rw [hP9] at hlag
          have hle : (Subgroup.center P.toSubgroup).index ≤ 3 := by nlinarith
          have hdvd : (Subgroup.center P.toSubgroup).index ∣ 9 :=
            ⟨Nat.card (Subgroup.center P.toSubgroup), by linarith⟩
          interval_cases h : (Subgroup.center P.toSubgroup).index <;> simp_all
        have : IsCyclic (P.toSubgroup ⧸ Subgroup.center P.toSubgroup) := by
          rcases hidx_le3 with h1 | h3
          · have : Subsingleton (P.toSubgroup ⧸ Subgroup.center P.toSubgroup) :=
              Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; exact le_of_eq h1)
            exact ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
          · exact isCyclic_of_prime_card h3
        exact isAbelian_of_central_quotient_cyclic (Subgroup.center P.toSubgroup)
          (fun z hz w => (Subgroup.mem_center_iff.mp hz w).symm)
      let NI : Subgroup Q := Subgroup.normalizer (I : Set Q)
      have hA_le_N : A.toSubgroup ≤ NI := by
        intro a ha
        rw [Subgroup.mem_normalizer_iff]
        intro g
        have hcomm : ∀ x ∈ I, a * x * a⁻¹ = x := by
          intro x hx
          have := congrArg Subtype.val (h_ab9 A ⟨a, ha⟩ ⟨x, hx.1⟩)
          change a * x = x * a at this
          rw [this]; group
        constructor
        · intro hg; rw [hcomm g hg]; exact hg
        · intro hg
          have h1 : a⁻¹ * (a * g * a⁻¹) * a ∈ I := by
            have := congrArg Subtype.val (h_ab9 A ⟨a⁻¹, A.toSubgroup.inv_mem ha⟩ ⟨a * g * a⁻¹, hg.1⟩)
            change a⁻¹ * (a * g * a⁻¹) = (a * g * a⁻¹) * a⁻¹ at this
            have h2 : a⁻¹ * (a * g * a⁻¹) * a = a * g * a⁻¹ := by
              calc a⁻¹ * (a * g * a⁻¹) * a = (a * g * a⁻¹) * a⁻¹ * a := by rw [this]
                _ = a * g * a⁻¹ := by group
            rw [h2]; exact hg
          simpa [mul_assoc] using h1
      have hB_le_N : B.toSubgroup ≤ NI := by
        intro b hb
        rw [Subgroup.mem_normalizer_iff]
        intro g
        have hcomm : ∀ x ∈ I, b * x * b⁻¹ = x := by
          intro x hx
          have := congrArg Subtype.val (h_ab9 B ⟨b, hb⟩ ⟨x, hx.2⟩)
          change b * x = x * b at this
          rw [this]; group
        constructor
        · intro hg; rw [hcomm g hg]; exact hg
        · intro hg
          have h1 : b⁻¹ * (b * g * b⁻¹) * b ∈ I := by
            have := congrArg Subtype.val (h_ab9 B ⟨b⁻¹, B.toSubgroup.inv_mem hb⟩ ⟨b * g * b⁻¹, hg.2⟩)
            change b⁻¹ * (b * g * b⁻¹) = (b * g * b⁻¹) * b⁻¹ at this
            have h2 : b⁻¹ * (b * g * b⁻¹) * b = b * g * b⁻¹ := by
              calc b⁻¹ * (b * g * b⁻¹) * b = (b * g * b⁻¹) * b⁻¹ * b := by rw [this]
                _ = b * g * b⁻¹ := by group
            rw [h2]; exact hg
          simpa [mul_assoc] using h1
      -- `NI` is proper (`I` not normal in simple `Q`) and contains `A * B` of size `9 * 9 / 3 = 27`!
      have hN_ne_top : NI ≠ ⊤ := by
        intro htop
        have : I.Normal := ⟨fun n hn g => by
          have hg : g ∈ NI := htop ▸ Subgroup.mem_top g
          have hmem := (Subgroup.mem_normalizer_iff.mp hg n).mp hn
          simpa [mul_assoc] using hmem⟩
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal I with hbot | hitop
        · exact hI_ne hbot
        · rw [hitop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, hc144] at hI_card3; omega
      have hN_ge27 : 27 ≤ Nat.card NI := by
        let f : A.toSubgroup × B.toSubgroup → NI :=
          fun p => ⟨p.1.1 * p.2.1, NI.mul_mem (hA_le_N p.1.2) (hB_le_N p.2.2)⟩
        have hfib : ∀ y : NI, (Finset.univ.filter (fun p : A.toSubgroup × B.toSubgroup => f p = y)).card ≤ 3 := by
          intro y
          by_cases hne : (Finset.univ.filter (fun p : A.toSubgroup × B.toSubgroup => f p = y)).Nonempty
          · obtain ⟨p0, hp0⟩ := hne
            have hp0_eq : p0.1.1 * p0.2.1 = y.1 := congrArg Subtype.val (Finset.mem_filter.mp hp0).2
            let toI : { p : A.toSubgroup × B.toSubgroup // f p = y } → I := fun p =>
              ⟨p0.1.1⁻¹ * p.1.1.1, by
                have hp_eq : p.1.1.1 * p.1.2.1 = y.1 := congrArg Subtype.val p.2
                have heq : p0.1.1⁻¹ * p.1.1.1 = p0.2.1 * p.1.2.1⁻¹ := by
                  calc p0.1.1⁻¹ * p.1.1.1 = p0.1.1⁻¹ * (p.1.1.1 * p.1.2.1) * p.1.2.1⁻¹ := by group
                    _ = p0.1.1⁻¹ * (p0.1.1 * p0.2.1) * p.1.2.1⁻¹ := by rw [hp_eq, ← hp0_eq]
                    _ = p0.2.1 * p.1.2.1⁻¹ := by group
                exact ⟨A.toSubgroup.mul_mem (A.toSubgroup.inv_mem p0.1.2) p.1.1.2,
                  heq ▸ B.toSubgroup.mul_mem p0.2.2 (B.toSubgroup.inv_mem p.1.2.2)⟩⟩
            have htoI_inj : Function.Injective toI := by
              intro p1 p2 h12
              have ha : p1.1.1 = p2.1.1 := Subtype.ext (mul_left_cancel (congrArg Subtype.val h12))
              have hp1 : p1.1.1.1 * p1.1.2.1 = y.1 := congrArg Subtype.val p1.2
              have hp2 : p2.1.1.1 * p2.1.2.1 = y.1 := congrArg Subtype.val p2.2
              have hb : p1.1.2 = p2.1.2 := Subtype.ext (mul_left_cancel (a := p1.1.1.1) (by
                rw [hp1, ← hp2, congrArg Subtype.val ha]))
              exact Subtype.ext (Prod.ext ha hb)
            have hle := Fintype.card_le_of_injective toI htoI_inj
            rw [Fintype.card_subtype] at hle
            rw [← Nat.card_eq_fintype_card, hI_card3] at hle
            exact hle
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        have htot : 81 ≤ 3 * Fintype.card NI := by
          have hcard_prod : Fintype.card (A.toSubgroup × B.toSubgroup) = 81 := by
            rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hA9, hB9]
          calc 81 = (Finset.univ : Finset (A.toSubgroup × B.toSubgroup)).card := hcard_prod.symm
            _ = ∑ y : NI, (Finset.univ.filter (fun p => f p = y)).card := by
                rw [← Finset.card_biUnion]
                · congr 1; ext p; simp
                · intro y1 _ y2 _ hne
                  exact Finset.disjoint_filter.mpr (fun p _ h1 h2 => hne (h1.symm.trans h2))
            _ ≤ ∑ _y : NI, 3 := Finset.sum_le_sum (fun y _ => hfib y)
            _ = 3 * Fintype.card NI := by simp [mul_comm]
        rw [Nat.card_eq_fintype_card]; omega
      have hidx_ge7 := hidx7 NI hN_ne_top
      have hlag := Subgroup.card_mul_index NI
      rw [Nat.card_eq_fintype_card (α := Q), hc144] at hlag
      nlinarith
  · -- `|Q| ≠ 160 = 2^5 * 5`: `n_2 ∣ 5`, contradicting `7 ≤ n_2`!
    intro hc160
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hfac2 : (Fintype.card Q).factorization 2 = 5 := by
      rw [hc160, show (160 : ℕ) = 2 ^ 5 * 5 from rfl,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization Nat.prime_five]
      simp
    obtain ⟨P2⟩ : Nonempty (Sylow 2 Q) := inferInstance
    have hP2_card : Nat.card P2 = 32 := by
      rw [P2.card_eq_multiplicity, Nat.card_eq_fintype_card, hfac2]; decide
    have hn2_ge7 : 7 ≤ Fintype.card (Sylow 2 Q) := hnot_norm_syl 2 P2 (by omega) (by omega)
    have hn2_dvd : Fintype.card (Sylow 2 Q) ∣ 5 := by
      have hd := Sylow.card_dvd_index P2
      have hlag := Subgroup.card_mul_index P2.toSubgroup
      rw [hP2_card, Nat.card_eq_fintype_card, hc160] at hlag
      have : P2.toSubgroup.index = 5 := by omega
      rwa [← Nat.card_eq_fintype_card, ← this]
    have hle5 : Fintype.card (Sylow 2 Q) ≤ 5 := Nat.le_of_dvd (by decide) hn2_dvd
    omega
  · -- `|Q| ≠ 162 = 2 * 3^4`: `n_3 ∣ 2`, contradicting `7 ≤ n_3`!
    intro hc162
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hfac3 : (Fintype.card Q).factorization 3 = 4 := by
      rw [hc162, show (162 : ℕ) = 2 * 3 ^ 4 from rfl,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
      simp
    obtain ⟨P3⟩ : Nonempty (Sylow 3 Q) := inferInstance
    have hP3_card : Nat.card P3 = 81 := by
      rw [P3.card_eq_multiplicity, Nat.card_eq_fintype_card, hfac3]; decide
    have hn3_ge7 : 7 ≤ Fintype.card (Sylow 3 Q) := hnot_norm_syl 3 P3 (by omega) (by omega)
    have hn3_dvd : Fintype.card (Sylow 3 Q) ∣ 2 := by
      have hd := Sylow.card_dvd_index P3
      have hlag := Subgroup.card_mul_index P3.toSubgroup
      rw [hP3_card, Nat.card_eq_fintype_card, hc162] at hlag
      have : P3.toSubgroup.index = 2 := by omega
      rwa [← Nat.card_eq_fintype_card, ← this]
    have hle2 : Fintype.card (Sylow 3 Q) ≤ 2 := Nat.le_of_dvd (by decide) hn3_dvd
    omega

private lemma thm_4_1_caseA (T : HandlebodyTower) (hBKP : BKP2019Input T)
    (g : ℕ) (hg : 3 ≤ g) (b : Bool)
    (Q : Type) [Group Q] [Fintype Q] (hQ1 : 1 < Fintype.card Q)
    (φ : (T.datum g hg b).K →* Q) (hsurj : Function.Surjective φ)
    (htw : φ ((T.datum g hg b).twist ((T.datum g hg b).cutDisk ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩)) = 1) :
    pslOrder g 2 ≤ Fintype.card Q ∧
    (Fintype.card Q = pslOrder g 2 → Nonempty (Q ≃* PSL g (ZMod 2))) := by
  let H := T.datum g hg b
  have hTw_le : H.Tw.subgroupOf H.detHom.ker ≤ φ.ker := by
    have hng := (lem_2_1_perfection_proved g hg b H).2.1.2.1
    rw [hng]
    exact Subgroup.normalClosure_le_normal (by rintro _ rfl; exact htw)
  have hker_le : H.psiK.ker ≤ φ.ker := by rw [H.psiK_ker]; exact hTw_le
  let eQ : (H.K ⧸ H.psiK.ker) ≃* H.SQuot :=
    QuotientGroup.quotientKerEquivOfSurjective H.psiK H.psiK_surj
  let φbar : H.SQuot →* Q :=
    (QuotientGroup.lift H.psiK.ker φ hker_le).comp eQ.symm.toMonoidHom
  have hfact : ∀ x : H.K, φbar (H.psiK x) = φ x := by
    intro x
    have h1 : eQ.symm (H.psiK x) = QuotientGroup.mk x := by
      apply eQ.injective; rw [eQ.apply_symm_apply]; rfl
    simp [φbar, h1]
  have hbar_surj : Function.Surjective φbar := by
    intro q; obtain ⟨x, rfl⟩ := hsurj q; exact ⟨H.psiK x, hfact x⟩
  exact hBKP.min_quot g hg b Q φbar hbar_surj hQ1

private lemma thm_4_1_base_g3 (T : HandlebodyTower) (hBKP : BKP2019Input T) (b : Bool)
    (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q] (hQ : ¬ IsAbelianGroup Q)
    (φ : (T.datum 3 (le_refl 3) b).K →* Q) (hsurj : Function.Surjective φ)
    (hle : Fintype.card Q ≤ pslOrder 3 2) :
    φ ((T.datum 3 (le_refl 3) b).twist ((T.datum 3 (le_refl 3) b).cutDisk ⟨0, by decide⟩)) = 1 ∧
    Fintype.card Q = pslOrder 3 2 ∧
    Nonempty (Q ≃* PSL 3 (ZMod 2)) := by
  have hEngine := lem_3_1_centralizer_engine_proved T
  have hPerm := thm_1_3_perm_deg_proved T hBKP
  let H := T.datum 3 (le_refl 3) b
  let i0 : Fin 3 := ⟨0, by decide⟩
  have hQ168 : Fintype.card Q ≤ 168 := by
    have : pslOrder 3 2 = 168 := by decide
    omega
  -- Every proper subgroup `K < Q` has `7 ≤ K.index` (since `H.K ↠ Q ↪ Perm (Q ⧸ K)` and `M_b(3) = 7`)!
  have hidx7 : ∀ K : Subgroup Q, K ≠ ⊤ → 7 ≤ K.index := by
    classical
    intro K hKne
    let act : Q →* Equiv.Perm (Q ⧸ K) := MulAction.toPermHom Q (Q ⧸ K)
    have hact_nt : act.ker ≠ ⊤ := by
      intro hker; apply hKne; rw [eq_top_iff]; intro g _
      have hg : act g = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top g)
      have hq : (QuotientGroup.mk (g * 1) : Q ⧸ K) = QuotientGroup.mk 1 :=
        congrArg (fun f => f (QuotientGroup.mk 1)) hg
      rw [mul_one, QuotientGroup.eq] at hq
      simpa using K.inv_mem hq
    have hact_inj : Function.Injective act := by
      rw [← MonoidHom.ker_eq_bot_iff]
      exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal act.ker).resolve_right hact_nt
    let eI : (Q ⧸ K) ≃ Fin K.index := Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card]; rfl)
    let ψ : H.K →* Equiv.Perm (Fin K.index) :=
      ((permCongrMulEquiv eI).toMonoidHom.comp act).comp φ
    have hnt : ∃ x : H.K, ψ x ≠ 1 := by
      have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp
        (lt_of_lt_of_le (by decide : 1 < 60) (simple_nonabelian_card_ge_60_and_A5 Q hQ).1)
      obtain ⟨q, hq⟩ := exists_ne (1 : Q)
      obtain ⟨x, rfl⟩ := hsurj q
      refine ⟨x, fun h1 => hq (hact_inj ?_)⟩
      exact (permCongrMulEquiv eI).injective (by simpa [ψ] using h1)
    have hleM : minPermDeg H.K ≤ K.index := Nat.sInf_le ⟨ψ, hnt⟩
    rw [(hPerm.1 b).1] at hleM
    exact hleM
  have htw : φ (H.twist (H.cutDisk i0)) = 1 := by
    classical
    by_contra hx1
    let x1 := φ (H.twist (H.cutDisk i0))
    let C := Subgroup.centralizer ({x1} : Set Q)
    have hnot_ab_dih := (hEngine.1 3 (le_refl 3) b Q hQ φ hsurj hx1).2.2
    obtain ⟨A, hA_ab, hA6⟩ := (hEngine.1 3 (le_refl 3) b Q hQ φ hsurj hx1).2.1
    have hA_ge7 : 7 ≤ Nat.card A := by
      have h1_not_conj : ¬ IsConj x1 (1 : Q) := by
        intro hc
        obtain ⟨c, hc'⟩ := isConj_iff.mp hc
        apply hx1
        calc x1 = c⁻¹ * (c * x1 * c⁻¹) * c := by group
          _ = 1 := by rw [hc']; group
      let f : Option { a : A // IsConj x1 a.1.1 } → A := fun o =>
        match o with | none => 1 | some a => a.1
      have hf_inj : Function.Injective f := by
        rintro (⟨⟩ | ⟨a, ha⟩) (⟨⟩ | ⟨b', hb'⟩) heq
        · rfl
        · exfalso; exact h1_not_conj (by
            have : (b' : C).1 = 1 := congrArg (fun z : A => z.1.1) heq.symm
            rwa [this] at hb')
        · exfalso; exact h1_not_conj (by
            have : (a : C).1 = 1 := congrArg (fun z : A => z.1.1) heq
            rwa [this] at ha)
        · congr 1; exact Subtype.ext heq
      have hle_opt := Nat.card_le_card_of_injective f hf_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hle_opt
      change 3 * 3 - 3 ≤ Nat.card { a : A // IsConj x1 a.1.1 } at hA6
      omega
    have hA_proper : A ≠ ⊤ := by
      intro htop
      apply hnot_ab_dih; left
      intro u v
      exact congrArg Subtype.val (hA_ab ⟨u, htop ▸ Subgroup.mem_top u⟩ ⟨v, htop ▸ Subgroup.mem_top v⟩)
    have hC_ge14 : 14 ≤ Nat.card C := by
      have hidx2 : 2 ≤ A.index := by
        by_contra hlt2; push Not at hlt2
        have hpos : 0 < A.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        exact hA_proper (Subgroup.index_eq_one.mp (by omega))
      have hlag := Subgroup.card_mul_index A
      nlinarith
    have hC_ne_top : C ≠ ⊤ := by
      intro htop
      have hx1_cent : x1 ∈ Subgroup.center Q := by
        rw [Subgroup.mem_center_iff]; intro g
        have hgC : g ∈ C := htop ▸ Subgroup.mem_top g
        exact ((Subgroup.mem_centralizer_iff.mp hgC) x1 rfl).symm
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with hbot | hctop
      · exact hx1 (Subgroup.mem_bot.mp (hbot ▸ hx1_cent))
      · apply hQ; intro a b; exact Subgroup.mem_center_iff.mp (hctop ▸ Subgroup.mem_top b) a
    have hC_idx_ge7 : 7 ≤ C.index := hidx7 C hC_ne_top
    have hlagQ := Subgroup.card_mul_index C
    rw [Nat.card_eq_fintype_card] at hlagQ
    by_cases hidx_eq7 : C.index = 7
    · -- `[Q : C] = 7` ⇒ `Q ↪ A_7`, so `C` embeds in `C_{A_6}(actA6 x1C)` which is abelian or dihedral!
      let act : Q →* Equiv.Perm (Q ⧸ C) := MulAction.toPermHom Q (Q ⧸ C)
      let q0 : Q ⧸ C := QuotientGroup.mk (1 : Q)
      have hact_nt : act.ker ≠ ⊤ := by
        intro hker; apply hC_ne_top; rw [eq_top_iff]; intro g _
        have hg : act g = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top g)
        have hq : (QuotientGroup.mk (g * 1) : Q ⧸ C) = q0 := congrArg (fun f => f q0) hg
        rw [mul_one, QuotientGroup.eq] at hq
        simpa using C.inv_mem hq
      have hact_inj : Function.Injective act := by
        rw [← MonoidHom.ker_eq_bot_iff]
        exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal act.ker).resolve_right hact_nt
      have hsign1 : ∀ g : Q, Equiv.Perm.sign (act g) = 1 := by
        let sgn := Equiv.Perm.sign.comp act
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal sgn.ker with hbot | htop
        · exfalso
          have hsgn_inj : Function.Injective sgn := (MonoidHom.ker_eq_bot_iff sgn).mp hbot
          have hle2 : Fintype.card Q ≤ 2 := by
            have := Nat.card_le_card_of_injective sgn hsgn_inj
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
            simpa using this
          have h60 := (simple_nonabelian_card_ge_60_and_A5 Q hQ).1
          omega
        · intro g
          have hg : g ∈ sgn.ker := htop ▸ Subgroup.mem_top g
          exact MonoidHom.mem_ker.mp hg
      let Rest := { q : Q ⧸ C // q ≠ q0 }
      have hcard_Rest : Fintype.card Rest = 6 := by
        have hcardQ : Fintype.card (Q ⧸ C) = 7 := by
          rw [← Nat.card_eq_fintype_card]; exact hidx_eq7
        have h1 : Fintype.card { q : Q ⧸ C // q = q0 } = 1 := Fintype.card_unique
        have hsub := Fintype.card_subtype_compl (fun q : Q ⧸ C => q = q0)
        change Fintype.card Rest = Fintype.card (Q ⧸ C) - Fintype.card { q : Q ⧸ C // q = q0 } at hsub
        omega
      let e6 : Rest ≃ Fin 6 := Fintype.equivFinOfCardEq hcard_Rest
      have hc_fix1 : ∀ c : C, act c.1 q0 = q0 := fun c => by
        change (QuotientGroup.mk (c.1 * 1) : Q ⧸ C) = QuotientGroup.mk 1
        rw [mul_one, QuotientGroup.eq]; simp [C.inv_mem c.2]
      let act6 : C →* Equiv.Perm (Fin 6) :=
        { toFun := fun c =>
            Equiv.permCongr e6
              { toFun := fun r => ⟨act c.1 r.1, fun h => r.2 ((act c.1).injective (h.trans (hc_fix1 c).symm))⟩
                invFun := fun r => ⟨act c⁻¹.1 r.1, fun h => r.2 ((act c⁻¹.1).injective (h.trans (hc_fix1 c⁻¹).symm))⟩
                left_inv := fun r => Subtype.ext (by
                  change act c⁻¹.1 (act c.1 r.1) = r.1
                  rw [← Equiv.Perm.mul_apply, ← map_mul]; simp)
                right_inv := fun r => Subtype.ext (by
                  change act c.1 (act c⁻¹.1 r.1) = r.1
                  rw [← Equiv.Perm.mul_apply, ← map_mul]; simp) }
          map_one' := by ext i; simp
          map_mul' := fun a b => by ext i; simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply] }
      have hact6_inj : Function.Injective act6 := by
        intro a b hab
        apply Subtype.ext; apply hact_inj; ext q
        by_cases hq1 : q = q0
        · subst hq1; rw [hc_fix1 a, hc_fix1 b]
        · have h := congrArg (fun p : Equiv.Perm (Fin 6) => e6.symm (p (e6 ⟨q, hq1⟩))) hab
          simpa [act6, Equiv.permCongr_apply] using congrArg Subtype.val h
      have hact6_even : ∀ c : C, Equiv.Perm.sign (act6 c) = 1 := by
        intro c
        have hext : (act6 c).extendDomain e6.symm = act c.1 := by
          ext q
          by_cases hq1 : q = q0
          · subst hq1
            rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ (b := q0) (not_not.mpr rfl), hc_fix1 c]
          · rw [Equiv.Perm.extendDomain_apply_subtype _ _ (b := q) hq1]
            simp [act6, Equiv.permCongr_apply]
        rw [← Equiv.Perm.sign_extendDomain (act6 c) e6.symm, hext, hsign1 c.1]
      let actA6 : C →* alternatingGroup (Fin 6) :=
        { toFun := fun c => ⟨act6 c, Equiv.Perm.mem_alternatingGroup.mpr (hact6_even c)⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun _ _ => by apply Subtype.ext; simp }
      have hactA6_inj : Function.Injective actA6 := fun a b h => hact6_inj (congrArg Subtype.val h)
      set x1C : C := ⟨x1, by rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; rfl⟩
      have hx1A6_ne : actA6 x1C ≠ 1 := fun h =>
        hx1 (congrArg Subtype.val (hactA6_inj (h.trans (map_one actA6).symm)))
      let toCent : C →* Subgroup.centralizer ({actA6 x1C} : Set (alternatingGroup (Fin 6))) :=
        { toFun := fun c => ⟨actA6 c, by
            rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
            rw [← map_mul, ← map_mul]; congr 1
            exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp c.2) x1 rfl)⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun _ _ => by apply Subtype.ext; simp }
      have htoCent_inj : Function.Injective toCent := fun a b h => hactA6_inj (congrArg Subtype.val h)
      rcases a6_centralizer_abelian_or_dihedral (actA6 x1C) hx1A6_ne with hab | ⟨m, ⟨eD⟩⟩
      · apply hnot_ab_dih; left; intro a b; exact htoCent_inj (by rw [map_mul, map_mul, hab])
      · let Hsub : Subgroup (DihedralGroup m) := (eD.toMonoidHom.comp toCent).range
        have hC_iso : C ≃* Hsub :=
          MulEquiv.ofBijective (eD.toMonoidHom.comp toCent).rangeRestrict
            ⟨fun a b h => htoCent_inj (eD.injective (congrArg Subtype.val h)),
              (eD.toMonoidHom.comp toCent).rangeRestrict_surjective⟩
        let _instFinH : Fintype Hsub := Fintype.ofEquiv C hC_iso.toEquiv
        rcases subgroup_dihedral_abelian_or_dihedral Hsub with hab | ⟨m', ⟨eH⟩⟩
        · apply hnot_ab_dih; left; intro a b; exact hC_iso.injective (by rw [map_mul, map_mul, hab])
        · exact hnot_ab_dih (Or.inr ⟨m', ⟨hC_iso.trans eH⟩⟩)
    · -- `[Q : C] ≥ 8` ⇒ `14 ≤ |C| ≤ 21`!
      have hC_idx_ge8 : 8 ≤ C.index := by omega
      have hlagQ' : Nat.card C * C.index = Fintype.card Q := by
        rw [Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := Q)]; exact hlagQ
      have hC_le21 : Nat.card C ≤ 21 := by nlinarith
      set x1C : C := ⟨x1, by rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; rfl⟩
      set Zx := Subgroup.zpowers x1C
      have hZx_cent : ∀ z ∈ Zx, ∀ w : C, z * w = w * z := by
        rintro z hz w
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        exact Commute.zpow_left (Subtype.ext ((Subgroup.mem_centralizer_iff.mp w.2) x1 rfl)) k
      have : Zx.Normal := ⟨fun z hz g => by
        rw [← hZx_cent z hz g, mul_inv_cancel_right]; exact hz⟩
      have hZx_ge2 : 2 ≤ Nat.card Zx := by
        have hne : x1C ≠ 1 := fun h => hx1 (congrArg Subtype.val h)
        have hpos := Fintype.card_pos (α := Zx)
        have hne1 : Fintype.card Zx ≠ 1 := by
          intro hc1
          have : Subsingleton Zx := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc1)
          exact hne (congrArg Subtype.val (Subsingleton.elim ⟨x1C, Subgroup.mem_zpowers x1C⟩ 1))
        rw [Nat.card_eq_fintype_card]; omega
      -- Helper: if `Zx.index` is `1` or prime, `C` is abelian (contradicting `hnot_ab_dih`)!
      have hab_of_idx : (Zx.index = 1 ∨ Nat.Prime Zx.index) → False := by
        intro hidx
        have : IsCyclic (C ⧸ Zx) := by
          rcases hidx with h1 | hp
          · have : Subsingleton (C ⧸ Zx) :=
              Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; exact le_of_eq h1)
            exact ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
          · have : Fact (Nat.Prime (Nat.card (C ⧸ Zx))) := ⟨hp⟩
            exact isCyclic_of_prime_card rfl
        exact hnot_ab_dih (Or.inl (isAbelian_of_central_quotient_cyclic Zx hZx_cent))
      have hnoQ := no_simple_card_128_144_160_162 Q hQ hidx7
      have hlagZ := Subgroup.card_mul_index Zx
      interval_cases hCc : Nat.card C
      · -- `|C| = 14`: `|A| = 7` has conjugate of `x1`, so `x1^7 = 1 ⇒ |Zx| = 7 ⇒ Zx.index = 2` (prime)!
        have hA7 : Fintype.card A = 7 := by
          have hlagA := Subgroup.card_mul_index A
          rw [hCc, Nat.card_eq_fintype_card] at hlagA
          have hA7' : 7 ≤ Fintype.card A := by simpa [Nat.card_eq_fintype_card] using hA_ge7
          have hidx2 : 2 ≤ A.index := by
            by_contra hlt2; push Not at hlt2
            have hpos : 0 < A.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
            exact hA_proper (Subgroup.index_eq_one.mp (by omega))
          nlinarith
        have hA_conj_ex : ∃ a : A, IsConj x1 a.1.1 := by
          change 3 * 3 - 3 ≤ Nat.card { a : A // IsConj x1 a.1.1 } at hA6
          have hpos : 0 < Nat.card { a : A // IsConj x1 a.1.1 } := by omega
          obtain ⟨⟨a0, ha0⟩⟩ := (Nat.card_pos_iff.mp hpos).1
          exact ⟨a0, ha0⟩
        obtain ⟨a0, hconj⟩ := hA_conj_ex
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        have ha0_pow7 : a0.1.1 ^ 7 = 1 := by
          have h7 : a0 ^ 7 = 1 := by rw [← hA7]; exact pow_card_eq_one
          exact congrArg (fun z : A => z.1.1) h7
        have hx1_pow7 : x1 ^ 7 = 1 := by
          have : c * x1 ^ 7 * c⁻¹ = 1 := by
            calc c * x1 ^ 7 * c⁻¹ = (c * x1 * c⁻¹) ^ 7 := by simp [conj_pow]
              _ = a0.1.1 ^ 7 := by rw [hc]
              _ = 1 := ha0_pow7
          calc x1 ^ 7 = c⁻¹ * (c * x1 ^ 7 * c⁻¹) * c := by group
            _ = 1 := by rw [this]; group
        have hx1C_ord : orderOf x1C = 7 := by
          have hdvd : orderOf x1C ∣ 7 := orderOf_dvd_of_pow_eq_one (Subtype.ext hx1_pow7)
          have hne1 : orderOf x1C ≠ 1 := by
            rw [ne_eq, orderOf_eq_one_iff]; exact fun h => hx1 (congrArg Subtype.val h)
          exact (Nat.prime_seven.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
        have hZx7 : Nat.card Zx = 7 := by rw [Nat.card_zpowers, hx1C_ord]
        have hZx_idx : Zx.index = 2 := by rw [hZx7] at hlagZ; omega
        exact hab_of_idx (Or.inr (by rw [hZx_idx]; exact Nat.prime_two))
      · -- `|C| = 15`: `Zx.index ∈ {1, 3, 5}`
        have hdvd : Zx.index ∣ 15 := ⟨Nat.card Zx, by linarith⟩
        have hle : Zx.index ≤ 7 := by nlinarith
        have hcases : Zx.index = 1 ∨ Zx.index = 3 ∨ Zx.index = 5 := by
          interval_cases hzi : Zx.index <;> omega
        rcases hcases with h | h | h
        · exact hab_of_idx (Or.inl h)
        · exact hab_of_idx (Or.inr (h ▸ Nat.prime_three))
        · exact hab_of_idx (Or.inr (h ▸ Nat.prime_five))
      · -- `|C| = 16`: `|Q| ∈ {128, 144, 160}`
        have hQcases : Fintype.card Q = 128 ∨ Fintype.card Q = 144 ∨ Fintype.card Q = 160 := by omega
        rcases hQcases with h | h | h
        · exact hnoQ.1 h
        · exact hnoQ.2.1 h
        · exact hnoQ.2.2.1 h
      · -- `|C| = 17` (prime)
        have hdvd : Zx.index ∣ 17 := ⟨Nat.card Zx, by linarith⟩
        have hle : Zx.index ≤ 8 := by nlinarith
        have h1 : Zx.index = 1 := by
          rcases (by decide : Nat.Prime 17).eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
        exact hab_of_idx (Or.inl h1)
      · -- `|C| = 18`: `|Q| ∈ {144, 162}`
        have hQcases : Fintype.card Q = 144 ∨ Fintype.card Q = 162 := by omega
        rcases hQcases with h | h
        · exact hnoQ.2.1 h
        · exact hnoQ.2.2.2 h
      · -- `|C| = 19` (prime)
        have hdvd : Zx.index ∣ 19 := ⟨Nat.card Zx, by linarith⟩
        have hle : Zx.index ≤ 9 := by nlinarith
        have h1 : Zx.index = 1 := by
          rcases (by decide : Nat.Prime 19).eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
        exact hab_of_idx (Or.inl h1)
      · -- `|C| = 20`: `|Q| = 160`
        have : Fintype.card Q = 160 := by omega
        exact hnoQ.2.2.1 this
      · -- `|C| = 21`: `Zx.index ∈ {1, 3, 7}`
        have hdvd : Zx.index ∣ 21 := ⟨Nat.card Zx, by linarith⟩
        have hle : Zx.index ≤ 10 := by nlinarith
        have hcases : Zx.index = 1 ∨ Zx.index = 3 ∨ Zx.index = 7 := by
          interval_cases hzi : Zx.index <;> omega
        rcases hcases with h | h | h
        · exact hab_of_idx (Or.inl h)
        · exact hab_of_idx (Or.inr (h ▸ Nat.prime_three))
        · exact hab_of_idx (Or.inr (h ▸ Nat.prime_seven))
  have hQ1 : 1 < Fintype.card Q := by
    have h60 := (simple_nonabelian_card_ge_60_and_A5 Q hQ).1
    omega
  have hA := thm_4_1_caseA T hBKP 3 (le_refl 3) b Q hQ1 φ hsurj htw
  have heq : Fintype.card Q = pslOrder 3 2 := le_antisymm hle hA.1
  exact ⟨htw, heq, hA.2 heq⟩

/-- Pure-`ℕ` elimination of `PSU_m(q)` at `g = k + 1 ≥ 5`. -/
private lemma elim_psu_g5 (k m q cardQ cardT : ℕ) (hk4 : 4 ≤ k) (hm3 : 3 ≤ m)
    (hQ_le : cardQ ≤ pslOrder (k + 1) 2) (hT_lb : pslOrder k 2 ≤ cardT)
    (hQT_ratio : cardQ < 2 ^ (2 * k + 1) * cardT)
    (hT_pow : 2 ^ (k ^ 2 - 2) < cardT)
    (hord : cardQ = psuOrder m q)
    (hcase : (q = 2 ∧ ¬ 3 ∣ m ∧ cardT < 2 ^ ((m - 1) ^ 2 - 1)) ∨
             (q = 2 ∧ 3 ∣ m ∧ 6 ≤ m ∧ cardT < pslOrder (m - 1) 2) ∨
             (3 ≤ q ∧ cardT ≤ psuOrder (m - 1) q ∧ (cardQ ≤ pslOrder 5 2 → cardT ≤ 6048))) :
    False := by
  rcases hcase with ⟨hq2', hndvd3, hT_lt⟩ | ⟨hq2', _, hm6, hT_lt⟩ | ⟨hq3, hT_le, hg5_case⟩
  · rw [hq2'] at hord
    have hgcd1 : Nat.gcd m 3 = 1 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hndvd3)
    have hgt_psl : pslOrder m 2 < psuOrder m 2 := by
      rw [pslOrder_two_eq_slOrder]
      unfold psuOrder suOrder slOrder
      rw [show 2 + 1 = 3 by rfl, hgcd1, Nat.div_one]
      apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
      have h3 : 3 ∈ Finset.Icc 2 m := by simp; omega
      rw [← Finset.mul_prod_erase (Finset.Icc 2 m) _ h3,
          ← Finset.mul_prod_erase (Finset.Icc 2 m) _ h3]
      have h3lt : 2 ^ 3 - 1 < (if 3 % 2 = 0 then 2 ^ 3 - 1 else 2 ^ 3 + 1) := by decide
      have hrest_le : ∏ j ∈ (Finset.Icc 2 m).erase 3, (2 ^ j - 1) ≤
          ∏ j ∈ (Finset.Icc 2 m).erase 3, (if j % 2 = 0 then 2 ^ j - 1 else 2 ^ j + 1) :=
        Finset.prod_le_prod (fun j _ => by have : 1 ≤ 2 ^ j := one_le_pow₀ (by decide); split_ifs <;> omega)
      have hrest_pos : 0 < ∏ j ∈ (Finset.Icc 2 m).erase 3, (2 ^ j - 1) := by
        apply Finset.prod_pos; intro j hj
        have hjm := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
        have : 4 ≤ 2 ^ j := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hjm)
        omega
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3lt hrest_pos)
        (Nat.mul_le_mul_left _ hrest_le)
    have hm_le_k : m ≤ k := by
      by_contra hlt; push Not at hlt
      have h1 : pslOrder (k + 1) 2 ≤ pslOrder m 2 := pslOrder_two_mono (by omega) hlt
      omega
    have h1 : 2 ^ ((m - 1) ^ 2 - 1) ≤ 2 ^ (k ^ 2 - 2) := by
      apply Nat.pow_le_pow_right (by decide)
      have hkm : (m - 1) ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hsub1 : (k - 1) ^ 2 + 1 ≤ k ^ 2 := by
        obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; nlinarith
      have hge1 : 1 ≤ (k - 1) ^ 2 := one_le_pow₀ (by omega)
      omega
    omega
  · rw [hq2'] at hord
    have hpsu_gt : pslOrder (m - 1) 2 < psuOrder m 2 := by
      unfold psuOrder suOrder
      have hd_le3 : Nat.gcd m 3 ≤ 3 := Nat.gcd_le_right _ (by decide)
      have hd_pos : 0 < Nat.gcd m 3 := Nat.gcd_pos_of_pos_right _ (by decide)
      have hsu_ge_sl : slOrder m 2 ≤
          2 ^ (m * (m - 1) / 2) *
            ∏ j ∈ Finset.Icc 2 m, (if j % 2 = 0 then 2 ^ j - 1 else 2 ^ j + 1) := by
        unfold slOrder
        apply Nat.mul_le_mul_left
        apply Finset.prod_le_prod
        intro j _; have : 1 ≤ 2 ^ j := one_le_pow₀ (by decide); split_ifs <;> omega
      have hstep : 3 * (pslOrder (m - 1) 2 + 1) ≤ slOrder m 2 := by
        rw [← pslOrder_two_eq_slOrder]
        have hm1 : m = (m - 1) + 1 := by omega
        conv_rhs => rw [hm1]
        rw [pslOrder_two_succ (m - 1) (by omega), ← hm1]
        have hfac : 4 ≤ 2 ^ (m - 1) * (2 ^ m - 1) := by
          have : 32 ≤ 2 ^ (m - 1) := le_trans (by decide : 32 ≤ 2 ^ 5)
            (Nat.pow_le_pow_right (by decide) (by omega))
          have : 63 ≤ 2 ^ m - 1 := by
            have : 64 ≤ 2 ^ m := le_trans (by decide : 64 ≤ 2 ^ 6)
              (Nat.pow_le_pow_right (by decide) hm6)
            omega
          nlinarith
        have hge3 : 3 ≤ pslOrder (m - 1) 2 := by
          calc 3 ≤ pslOrder 5 2 := by decide
            _ ≤ pslOrder (m - 1) 2 := pslOrder_two_mono (by decide) (by omega)
        nlinarith
      have hdiv : pslOrder (m - 1) 2 + 1 ≤
          (2 ^ (m * (m - 1) / 2) *
            ∏ j ∈ Finset.Icc 2 m, (if j % 2 = 0 then 2 ^ j - 1 else 2 ^ j + 1)) /
            Nat.gcd m (2 + 1) :=
        (Nat.le_div_iff_mul_le hd_pos).mpr (by nlinarith)
      omega
    have hm_le_g : m ≤ k + 1 := by
      by_contra hlt; push Not at hlt
      have h1 : pslOrder (k + 1) 2 ≤ pslOrder (m - 1) 2 := pslOrder_two_mono (by omega) (by omega)
      omega
    have h2 : pslOrder (m - 1) 2 ≤ pslOrder k 2 := pslOrder_two_mono (by omega) (by omega)
    omega
  · by_cases hk4' : k = 4
    · subst hk4'
      have h6048 := hg5_case hQ_le
      have h20160 : pslOrder 4 2 = 20160 := by decide
      omega
    · have hk5 : 5 ≤ k := by omega
      have hratio := psuOrder_ratio_gt m q hm3 hq3
      have hq_2m2 : q ^ (2 * m - 2) < 2 ^ (2 * k + 2) := by
        have h1 : q ^ (2 * m - 2) * cardT < 2 ^ (2 * k + 2) * cardT := by
          calc q ^ (2 * m - 2) * cardT
              ≤ q ^ (2 * m - 2) * psuOrder (m - 1) q := Nat.mul_le_mul_left _ hT_le
            _ < 2 * psuOrder m q := hratio
            _ = 2 * cardQ := by rw [hord]
            _ < 2 * (2 ^ (2 * k + 1) * cardT) := Nat.mul_lt_mul_of_pos_left hQT_ratio (by decide)
            _ = 2 ^ (2 * k + 2) * cardT := by rw [← mul_assoc, ← pow_succ']
        exact Nat.lt_of_mul_lt_mul_right h1
      have h8_lt_q2 : 2 ^ 3 < q ^ 2 := by
        calc 2 ^ 3 < 3 ^ 2 := by decide
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
      have h3m_lt : 3 * (m - 1) < 2 * k + 2 := by
        have h1 : 2 ^ (3 * (m - 1)) < 2 ^ (2 * k + 2) := by
          calc 2 ^ (3 * (m - 1)) = (2 ^ 3) ^ (m - 1) := by rw [pow_mul]
            _ < (q ^ 2) ^ (m - 1) := Nat.pow_lt_pow_left h8_lt_q2 (by omega)
            _ = q ^ (2 * m - 2) := by rw [← pow_mul]; congr 1; omega
            _ < 2 ^ (2 * k + 2) := hq_2m2
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
      have hT_lt_q : cardT < q ^ ((m - 1) ^ 2 - 1) :=
        lt_of_le_of_lt hT_le (psuOrder_lt_pow (m - 1) q (by omega) (by omega))
      have hexp_lt : 2 * (k ^ 2 - 2) + 3 < (2 * k + 2) * (m - 1) := by
        have h1 : 2 ^ (2 * (k ^ 2 - 2) + 3) < 2 ^ ((2 * k + 2) * (m - 1)) := by
          have hsq : 2 ^ (2 * (k ^ 2 - 2)) < q ^ (2 * ((m - 1) ^ 2 - 1)) := by
            calc 2 ^ (2 * (k ^ 2 - 2)) = (2 ^ (k ^ 2 - 2)) ^ 2 := by rw [← pow_mul, mul_comm]
              _ < (q ^ ((m - 1) ^ 2 - 1)) ^ 2 := Nat.pow_lt_pow_left (lt_trans hT_pow hT_lt_q) (by decide)
              _ = q ^ (2 * ((m - 1) ^ 2 - 1)) := by rw [← pow_mul, mul_comm]
          have hexp_q : 2 * ((m - 1) ^ 2 - 1) + 2 = (2 * m - 2) * (m - 1) := by
            have hge1 : 1 ≤ (m - 1) ^ 2 := one_le_pow₀ (by omega)
            zify [hge1, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega]
            ring
          calc 2 ^ (2 * (k ^ 2 - 2) + 3)
              = 2 ^ (2 * (k ^ 2 - 2)) * 2 ^ 3 := by rw [pow_add]
            _ < q ^ (2 * ((m - 1) ^ 2 - 1)) * q ^ 2 := Nat.mul_lt_mul'' hsq h8_lt_q2
            _ = (q ^ (2 * m - 2)) ^ (m - 1) := by rw [← pow_add, hexp_q, ← pow_mul]
            _ < (2 ^ (2 * k + 2)) ^ (m - 1) := Nat.pow_lt_pow_left hq_2m2 (by omega)
            _ = 2 ^ ((2 * k + 2) * (m - 1)) := by rw [← pow_mul]
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
      have h3m_le : 3 * (m - 1) ≤ 2 * k + 1 := by omega
      have hquad : 3 * (2 * (k ^ 2 - 2) + 3) < (2 * k + 2) * (2 * k + 1) := by nlinarith
      have hk2 : 2 ≤ k ^ 2 := by nlinarith
      zify [hk2] at hquad
      nlinarith

/-- Pure-`ℕ` elimination of `PSp_{2m}(q)` (`m ≥ 3, (m, q) ≠ (3, 2)`) at `g = k + 1 ≥ 5`. -/
private lemma elim_psp_m3_g5 (k m q cardQ cardT : ℕ) (hk4 : 4 ≤ k) (hm3 : 3 ≤ m) (hq2 : 2 ≤ q)
    (hne32 : ¬ (m = 3 ∧ q = 2))
    (hQ_le : cardQ ≤ pslOrder (k + 1) 2)
    (hQT_ratio : cardQ < 2 ^ (2 * k + 1) * cardT)
    (hT_pow : 2 ^ (k ^ 2 - 2) < cardT)
    (hord : cardQ = pspOrder m q)
    (hT_le : cardT ≤ pspOrder (m - 1) q) : False := by
  by_cases hk4' : k = 4
  · subst hk4'
    have := pspOrder_ge_of_m3_q3 m q hm3 hq2 hne32
    change cardQ ≤ pslOrder 5 2 at hQ_le
    omega
  · have hk5 : 5 ≤ k := by omega
    have hratio := pspOrder_ratio_gt m q hm3 hq2
    have hq_4m1 : q ^ (4 * m - 1) < 2 ^ (2 * k + 2) := by
      have h1 : q ^ (4 * m - 1) * cardT < 2 ^ (2 * k + 2) * cardT := by
        calc q ^ (4 * m - 1) * cardT
            ≤ q ^ (4 * m - 1) * pspOrder (m - 1) q := Nat.mul_le_mul_left _ hT_le
          _ < 2 * pspOrder m q := hratio
          _ = 2 * cardQ := by rw [hord]
          _ < 2 * (2 ^ (2 * k + 1) * cardT) := Nat.mul_lt_mul_of_pos_left hQT_ratio (by decide)
          _ = 2 ^ (2 * k + 2) * cardT := by rw [← mul_assoc, ← pow_succ']
      exact Nat.lt_of_mul_lt_mul_right h1
    have h4m_lt : 4 * m - 1 < 2 * k + 2 := by
      have h1 : 2 ^ (4 * m - 1) < 2 ^ (2 * k + 2) :=
        lt_of_le_of_lt (Nat.pow_le_pow_left hq2 _) hq_4m1
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
    have hT_lt_q : cardT < q ^ (2 * (m - 1) ^ 2 + (m - 1)) :=
      lt_of_le_of_lt hT_le (pspOrder_lt_pow (m - 1) q (by omega) hq2)
    have hexp_lt : 2 * (k ^ 2 - 2) < (2 * k + 2) * (m - 1) := by
      have h1 : 2 ^ (2 * (k ^ 2 - 2)) < 2 ^ ((2 * k + 2) * (m - 1)) := by
        have hexp_le : 2 * (2 * (m - 1) ^ 2 + (m - 1)) ≤ (4 * m - 1) * (m - 1) := by
          zify [show 1 ≤ m by omega, show 1 ≤ 4 * m by omega]; nlinarith
        calc 2 ^ (2 * (k ^ 2 - 2)) = (2 ^ (k ^ 2 - 2)) ^ 2 := by rw [← pow_mul, mul_comm]
          _ < (q ^ (2 * (m - 1) ^ 2 + (m - 1))) ^ 2 :=
              Nat.pow_lt_pow_left (lt_trans hT_pow hT_lt_q) (by decide)
          _ = q ^ (2 * (2 * (m - 1) ^ 2 + (m - 1))) := by rw [← pow_mul, mul_comm]
          _ ≤ q ^ ((4 * m - 1) * (m - 1)) := Nat.pow_le_pow_right (by omega) hexp_le
          _ = (q ^ (4 * m - 1)) ^ (m - 1) := by rw [pow_mul]
          _ < (2 ^ (2 * k + 2)) ^ (m - 1) := Nat.pow_lt_pow_left hq_4m1 (by omega)
          _ = 2 ^ ((2 * k + 2) * (m - 1)) := by rw [← pow_mul]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
    have h2m_le : 2 * (m - 1) ≤ k := by omega
    have hk2 : 2 ≤ k ^ 2 := by nlinarith
    zify [hk2, show 1 ≤ m by omega] at hexp_lt h2m_le
    nlinarith

/-- Pure-`ℕ` elimination of `PSp_4(q)` (`q ≥ 3`) at `g = k + 1 ≥ 5`. -/
private lemma elim_psp_m2_g5 (k q cardQ cardT : ℕ) (hk4 : 4 ≤ k) (hq3 : 3 ≤ q)
    (hQ_le : cardQ ≤ pslOrder (k + 1) 2)
    (hT_pow : 2 ^ (k ^ 2 - 2) < cardT)
    (hord : cardQ = pspOrder 2 q)
    (hT_lt : cardT < q ^ 3) : False := by
  have h4Q_gt : q ^ 10 < 4 * cardQ := by
    rw [hord]; unfold pspOrder
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.prod_pair (by decide)]
    simp only [show 2 * 2 = 4 from rfl, show 2 * 1 = 2 from rfl]
    set d := Nat.gcd 2 (q - 1)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by decide)
    have hd_le2 : d ≤ 2 := Nat.gcd_le_left _ (by decide)
    set N := q ^ 4 * ((q ^ 2 - 1) * (q ^ 4 - 1))
    have hN_gt : 2 * q ^ 10 + 8 < 4 * N := by
      have hq2 : 9 ≤ q ^ 2 := le_trans (by decide) (Nat.pow_le_pow_left hq3 2)
      have hq4 : 81 ≤ q ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left hq3 4)
      simp only [N]
      zify [show 1 ≤ q ^ 2 by omega, show 1 ≤ q ^ 4 by omega]
      set A : ℤ := (q : ℤ) ^ 2
      set B : ℤ := (q : ℤ) ^ 4
      have hA : (9 : ℤ) ≤ A := by change (9 : ℤ) ≤ (q : ℤ) ^ 2; exact_mod_cast hq2
      have hB : (81 : ℤ) ≤ B := by change (81 : ℤ) ≤ (q : ℤ) ^ 4; exact_mod_cast hq4
      have hq10 : (q : ℤ) ^ 10 = B * (A * B) := by change (q : ℤ) ^ 10 = (q : ℤ) ^ 4 * ((q : ℤ) ^ 2 * (q : ℤ) ^ 4); ring
      have hmid : 2 * (A * B) + 1 ≤ 4 * ((A - 1) * (B - 1)) := by nlinarith
      rw [hq10]; nlinarith
    have hdiv := Nat.div_add_mod N d
    have hmod := Nat.mod_lt N hd_pos
    have h1 : N < d * (N / d) + d := by omega
    have h2 : 4 * N < 4 * (d * (N / d)) + 4 * d := by nlinarith
    have h3 : 4 * (d * (N / d)) = d * (4 * (N / d)) := by ring
    have h4 : d * (4 * (N / d)) ≤ 2 * (4 * (N / d)) := Nat.mul_le_mul_right _ hd_le2
    change q ^ 10 < 4 * (N / d)
    nlinarith
  have h4Q_ub : 4 * cardQ < 3 * 2 ^ ((k + 1) ^ 2 - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 hQ_le) (four_mul_pslOrder_two_lt (k + 1) (by omega))
  have hq30_ub : q ^ 30 < 2 ^ (3 * ((k + 1) ^ 2 - 1) + 5) := by
    calc q ^ 30 = (q ^ 10) ^ 3 := by rw [← pow_mul]
      _ < (3 * 2 ^ ((k + 1) ^ 2 - 1)) ^ 3 := Nat.pow_lt_pow_left (lt_trans h4Q_gt h4Q_ub) (by decide)
      _ = 27 * 2 ^ (3 * ((k + 1) ^ 2 - 1)) := by rw [mul_pow, ← pow_mul, mul_comm ((k + 1) ^ 2 - 1)]; ring
      _ < 32 * 2 ^ (3 * ((k + 1) ^ 2 - 1)) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2 ^ (3 * ((k + 1) ^ 2 - 1) + 5) := by rw [pow_add, mul_comm]; rfl
  have hq30_lb : 2 ^ (10 * (k ^ 2 - 2)) < q ^ 30 := by
    calc 2 ^ (10 * (k ^ 2 - 2)) = (2 ^ (k ^ 2 - 2)) ^ 10 := by rw [← pow_mul, mul_comm]
      _ < (q ^ 3) ^ 10 := Nat.pow_lt_pow_left (lt_trans hT_pow hT_lt) (by decide)
      _ = q ^ 30 := by rw [← pow_mul]
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans hq30_lb hq30_ub)
  have hk2 : 2 ≤ k ^ 2 := by nlinarith
  have hg2 : 1 ≤ (k + 1) ^ 2 := by nlinarith
  zify [hk2, hg2] at hexp
  nlinarith

/-- Pure-`ℕ` elimination of `PΩ_7(q)` (`q ≥ 3` odd) at `g = k + 1 ≥ 5`. -/
private lemma elim_pomega_odd_m3_g5 (k q cardQ cardT : ℕ) (hk4 : 4 ≤ k)
    (hQ_le : cardQ ≤ pslOrder (k + 1) 2) (hT_lb : pslOrder k 2 ≤ cardT)
    (hT_pow : 2 ^ (k ^ 2 - 2) < cardT)
    (hord : cardQ = pspOrder 3 q)
    (hcase : (q = 3 ∧ cardT ≤ 6065280) ∨ (5 ≤ q ∧ cardT < q ^ 15)) : False := by
  rcases hcase with ⟨hq3', hT_le⟩ | ⟨hq5, hT_lt⟩
  · rw [hq3'] at hord
    have hk5 : 5 ≤ k := by
      by_contra hlt; push Not at hlt
      have : pslOrder (k + 1) 2 ≤ pslOrder 5 2 := pslOrder_two_mono (by omega) (by omega)
      have : pslOrder 5 2 < pspOrder 3 3 := by decide
      omega
    have h5 : 9999360 ≤ pslOrder k 2 := by
      calc 9999360 = pslOrder 5 2 := by decide
        _ ≤ pslOrder k 2 := pslOrder_two_mono (by decide) hk5
    omega
  · have hk7 : 7 ≤ k := by
      by_contra hlt; push Not at hlt
      have h1 : pslOrder (k + 1) 2 ≤ pslOrder 7 2 := pslOrder_two_mono (by omega) (by omega)
      have h2 : pslOrder 7 2 < pspOrder 3 q := by
        unfold pspOrder
        have hd_pos : 0 < Nat.gcd 2 (q - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
        have hd_le2 : Nat.gcd 2 (q - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
        have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
        rw [hIcc]
        have h3 : (Finset.prod {1, 2, 3} (fun j => 5 ^ (2 * j) - 1)) ≤
            (Finset.prod {1, 2, 3} (fun j => q ^ (2 * j) - 1)) :=
          Finset.prod_le_prod (fun j _ =>
            Nat.sub_le_sub_right (Nat.pow_le_pow_left hq5 _) 1)
        have h59 : 5 ^ 9 ≤ q ^ (3 * 3) := Nat.pow_le_pow_left hq5 9
        have hbase : 2 * (pslOrder 7 2 + 1) ≤
            5 ^ 9 * Finset.prod {1, 2, 3} (fun j => 5 ^ (2 * j) - 1) := by decide
        have hdiv : pslOrder 7 2 + 1 ≤
            (q ^ (3 * 3) * Finset.prod {1, 2, 3} (fun j => q ^ (2 * j) - 1)) /
              Nat.gcd 2 (q - 1) :=
          (Nat.le_div_iff_mul_le hd_pos).mpr (by nlinarith)
        omega
      omega
    have h3Q_gt : q ^ 21 < 3 * cardQ := by
      rw [hord]; unfold pspOrder
      have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [hIcc]
      simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.prod_pair (by decide : (2 : ℕ) ≠ 3),
        show 3 * 3 = 9 from rfl, show 2 * 1 = 2 from rfl, show 2 * 2 = 4 from rfl, show 2 * 3 = 6 from rfl]
      set d := Nat.gcd 2 (q - 1)
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by decide)
      have hd_le2 : d ≤ 2 := Nat.gcd_le_left _ (by decide)
      set N := q ^ 9 * ((q ^ 2 - 1) * ((q ^ 4 - 1) * (q ^ 6 - 1)))
      have hprod_lb : 2 * q ^ 21 + 6 < 3 * N := by
        have hq2 : 25 ≤ q ^ 2 := le_trans (by decide) (Nat.pow_le_pow_left hq5 2)
        have hq4 : 625 ≤ q ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left hq5 4)
        have hq6 : 15625 ≤ q ^ 6 := le_trans (by decide) (Nat.pow_le_pow_left hq5 6)
        have hq9 : 1953125 ≤ q ^ 9 := le_trans (by decide) (Nat.pow_le_pow_left hq5 9)
        simp only [N]
        zify [show 1 ≤ q ^ 2 by omega, show 1 ≤ q ^ 4 by omega, show 1 ≤ q ^ 6 by omega]
        set A : ℤ := (q : ℤ) ^ 2
        set B : ℤ := (q : ℤ) ^ 4
        set C : ℤ := (q : ℤ) ^ 6
        set D9 : ℤ := (q : ℤ) ^ 9
        have hA : (25 : ℤ) ≤ A := by change (25 : ℤ) ≤ (q : ℤ) ^ 2; exact_mod_cast hq2
        have hB : (625 : ℤ) ≤ B := by change (625 : ℤ) ≤ (q : ℤ) ^ 4; exact_mod_cast hq4
        have hC : (15625 : ℤ) ≤ C := by change (15625 : ℤ) ≤ (q : ℤ) ^ 6; exact_mod_cast hq6
        have hD9 : (1953125 : ℤ) ≤ D9 := by change (1953125 : ℤ) ≤ (q : ℤ) ^ 9; exact_mod_cast hq9
        have hpow21 : (q : ℤ) ^ 21 = D9 * (A * (B * C)) := by
          change (q : ℤ) ^ 21 = (q : ℤ) ^ 9 * ((q : ℤ) ^ 2 * ((q : ℤ) ^ 4 * (q : ℤ) ^ 6)); ring
        have hBC : 10 * (B * C) ≤ 11 * ((B - 1) * (C - 1)) := by nlinarith
        have hABC : 2 * (A * (B * C)) + 1 ≤ 3 * ((A - 1) * ((B - 1) * (C - 1))) := by
          have h1 : (A - 1) * (10 * (B * C)) ≤ (A - 1) * (11 * ((B - 1) * (C - 1))) :=
            mul_le_mul_of_nonneg_left hBC (by omega)
          have hBC_ge : (625 * 15625 : ℤ) ≤ B * C := by nlinarith
          nlinarith
        rw [hpow21]; nlinarith
      have hdiv := Nat.div_add_mod N d
      have hmod := Nat.mod_lt N hd_pos
      have h1 : N < d * (N / d) + d := by omega
      have h2 : 3 * N < 3 * (d * (N / d)) + 3 * d := by nlinarith
      have h3 : 3 * (d * (N / d)) = d * (3 * (N / d)) := by ring
      have h4 : d * (3 * (N / d)) ≤ 2 * (3 * (N / d)) := Nat.mul_le_mul_right _ hd_le2
      change q ^ 21 < 3 * (N / d)
      nlinarith
    have h4Q_ub : 4 * cardQ < 3 * 2 ^ ((k + 1) ^ 2 - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 4 hQ_le) (four_mul_pslOrder_two_lt (k + 1) (by omega))
    have hq105_ub : 4 ^ 5 * q ^ 105 < 9 ^ 5 * 2 ^ (5 * ((k + 1) ^ 2 - 1)) := by
      have h1 : 4 * q ^ 21 < 9 * 2 ^ ((k + 1) ^ 2 - 1) := by omega
      calc 4 ^ 5 * q ^ 105 = (4 * q ^ 21) ^ 5 := by rw [mul_pow, ← pow_mul]
        _ < (9 * 2 ^ ((k + 1) ^ 2 - 1)) ^ 5 := Nat.pow_lt_pow_left h1 (by decide)
        _ = 9 ^ 5 * 2 ^ (5 * ((k + 1) ^ 2 - 1)) := by rw [mul_pow, ← pow_mul, mul_comm ((k + 1) ^ 2 - 1)]
    have hq105_lb : 2 ^ (7 * (k ^ 2 - 2)) < q ^ 105 := by
      calc 2 ^ (7 * (k ^ 2 - 2)) = (2 ^ (k ^ 2 - 2)) ^ 7 := by rw [← pow_mul, mul_comm]
        _ < (q ^ 15) ^ 7 := Nat.pow_lt_pow_left (lt_trans hT_pow hT_lt) (by decide)
        _ = q ^ 105 := by rw [← pow_mul]
    have hexp : 7 * (k ^ 2 - 2) < 5 * ((k + 1) ^ 2 - 1) + 6 := by
      have h1 : 2 ^ (7 * (k ^ 2 - 2) + 10) < 2 ^ (5 * ((k + 1) ^ 2 - 1) + 16) := by
        calc 2 ^ (7 * (k ^ 2 - 2) + 10) = 4 ^ 5 * 2 ^ (7 * (k ^ 2 - 2)) := by
              rw [pow_add, mul_comm]; rfl
          _ < 4 ^ 5 * q ^ 105 := Nat.mul_lt_mul_of_pos_left hq105_lb (by decide)
          _ < 9 ^ 5 * 2 ^ (5 * ((k + 1) ^ 2 - 1)) := hq105_ub
          _ < 2 ^ 16 * 2 ^ (5 * ((k + 1) ^ 2 - 1)) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
          _ = 2 ^ (5 * ((k + 1) ^ 2 - 1) + 16) := by rw [← pow_add, add_comm]
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
      omega
    have hk2 : 2 ≤ k ^ 2 := by nlinarith
    have hg2 : 1 ≤ (k + 1) ^ 2 := by nlinarith
    zify [hk2, hg2] at hexp
    have hk7Z : (7 : ℤ) ≤ k := by exact_mod_cast hk7
    nlinarith

/-- Pure-`ℕ` elimination of `PΩ_{2m}^ε(q)` (`m ≥ 4, q ≥ 2`) at `g = k + 1 ≥ 5`. -/
private lemma elim_pomega_even_g5 (eps : Bool) (k m q cardQ cardT : ℕ) (hk4 : 4 ≤ k)
    (hm4 : 4 ≤ m) (hq2 : 2 ≤ q)
    (hQ_le : cardQ ≤ pslOrder (k + 1) 2)
    (hQT_ratio : cardQ < 2 ^ (2 * k + 1) * cardT)
    (hT_pow : 2 ^ (k ^ 2 - 2) < cardT)
    (hord : cardQ = pomegaEvenOrder eps m q)
    (hT_le_max : cardT ≤ max (pomegaEvenOrder true (m - 1) q) (pomegaEvenOrder false (m - 1) q)) :
    False := by
  have hk5 : 5 ≤ k := by
    by_contra hlt; push Not at hlt
    have h1 : pslOrder (k + 1) 2 ≤ pslOrder 5 2 := pslOrder_two_mono (by omega) (by omega)
    have h2 := pomegaEvenOrder_gt_psl5 eps m q hm4 hq2
    omega
  have hT_eps' : ∃ eps' : Bool, cardT ≤ pomegaEvenOrder eps' (m - 1) q := by
    rcases le_total (pomegaEvenOrder true (m - 1) q) (pomegaEvenOrder false (m - 1) q) with h | h
    · exact ⟨false, by rwa [max_eq_right h] at hT_le_max⟩
    · exact ⟨true, by rwa [max_eq_left h] at hT_le_max⟩
  obtain ⟨eps', hT_le⟩ := hT_eps'
  have hratio := pomegaEvenOrder_ratio_gt eps eps' m q hm4 hq2
  have hq_4m3 : q ^ (4 * m - 3) < 2 ^ (2 * k + 3) := by
    have h1 : q ^ (4 * m - 3) * cardT < 2 ^ (2 * k + 3) * cardT := by
      calc q ^ (4 * m - 3) * cardT
          ≤ q ^ (4 * m - 3) * pomegaEvenOrder eps' (m - 1) q := Nat.mul_le_mul_left _ hT_le
        _ < 4 * pomegaEvenOrder eps m q := hratio
        _ = 4 * cardQ := by rw [hord]
        _ < 4 * (2 ^ (2 * k + 1) * cardT) := Nat.mul_lt_mul_of_pos_left hQT_ratio (by decide)
        _ = 2 ^ (2 * k + 3) * cardT := by
            have : 2 ^ (2 * k + 3) = 4 * 2 ^ (2 * k + 1) := by
              rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, pow_add, mul_comm]; rfl
            rw [this, mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right h1
  have h4m_lt : 4 * m - 3 < 2 * k + 3 := by
    have h1 : 2 ^ (4 * m - 3) < 2 ^ (2 * k + 3) :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hq2 _) hq_4m3
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  have hT_lt_q : cardT < 2 * q ^ (2 * (m - 1) ^ 2 - (m - 1)) :=
    lt_of_le_of_lt hT_le (pomegaEvenOrder_lt_two_pow eps' (m - 1) q (by omega) hq2)
  have hexp_lt : 2 * (k ^ 2 - 2) < 2 + (2 * k + 3) * (m - 1) := by
    have h1 : 2 ^ (2 * (k ^ 2 - 2)) < 2 ^ (2 + (2 * k + 3) * (m - 1)) := by
      have hexp_le : 2 * (2 * (m - 1) ^ 2 - (m - 1)) ≤ (4 * m - 3) * (m - 1) := by
        have hge : m - 1 ≤ 2 * (m - 1) ^ 2 := by
          have : 1 ≤ m - 1 := by omega
          nlinarith
        zify [hge, show 1 ≤ m by omega, show 3 ≤ 4 * m by omega]
        nlinarith
      calc 2 ^ (2 * (k ^ 2 - 2)) = (2 ^ (k ^ 2 - 2)) ^ 2 := by rw [← pow_mul, mul_comm]
        _ < (2 * q ^ (2 * (m - 1) ^ 2 - (m - 1))) ^ 2 :=
            Nat.pow_lt_pow_left (lt_trans hT_pow hT_lt_q) (by decide)
        _ = 4 * q ^ (2 * (2 * (m - 1) ^ 2 - (m - 1))) := by
            rw [mul_pow, ← pow_mul, mul_comm (2 * (m - 1) ^ 2 - (m - 1))]; rfl
        _ ≤ 4 * q ^ ((4 * m - 3) * (m - 1)) :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) hexp_le)
        _ = 4 * (q ^ (4 * m - 3)) ^ (m - 1) := by rw [pow_mul]
        _ < 4 * (2 ^ (2 * k + 3)) ^ (m - 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq_4m3 (by omega)) (by decide)
        _ = 2 ^ (2 + (2 * k + 3) * (m - 1)) := by rw [← pow_mul, pow_add]; rfl
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  have h2m_le : 2 * (m - 1) ≤ k := by omega
  have hk2 : 2 ≤ k ^ 2 := by nlinarith
  zify [hk2, show 1 ≤ m by omega] at hexp_lt h2m_le
  nlinarith

/-- **Theorem 4.1 proved**: unique minimality of `PSL_g(2)` for finite non-abelian simple
quotients of `K_{g, b}` (`g ≥ 3`), and uniqueness up to `Aut(PSL_g(2))`. -/
theorem thm_4_1_main_minimality_proved (T : HandlebodyTower)
    (hBKP : BKP2019Input T) (hCFSG : CFSGMinimalityInput) :
    (∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
      ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.K →* Q, Function.Surjective φ → Fintype.card Q ≤ pslOrder g 2 →
        φ (H.twist (H.cutDisk i0)) = 1 ∧
        Fintype.card Q = pslOrder g 2 ∧
        Nonempty (Q ≃* PSL g (ZMod 2))) ∧
    (∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      ∀ φ₁ φ₂ : H.K →* PSL g (ZMod 2),
        Function.Surjective φ₁ → Function.Surjective φ₂ →
        ∃ α : MulAut (PSL g (ZMod 2)), ∀ x, φ₂ x = α (φ₁ x)) := by
  have hEngine := lem_3_1_centralizer_engine_proved T
  have hPerm := thm_1_3_perm_deg_proved T hBKP
  have hCaseA := thm_4_1_caseA T hBKP
  have hPart1 : ∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩
      ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.K →* Q, Function.Surjective φ → Fintype.card Q ≤ pslOrder g 2 →
        φ (H.twist (H.cutDisk i0)) = 1 ∧
        Fintype.card Q = pslOrder g 2 ∧
        Nonempty (Q ≃* PSL g (ZMod 2)) := by
    intro g hg
    induction g, hg using Nat.le_induction with
    | base =>
      intro b; dsimp only; intro Q _ _ _ hQ φ hsurj hle
      exact thm_4_1_base_g3 T hBKP b Q hQ φ hsurj hle
    | succ k hk ih =>
      intro b; dsimp only; intro Q _ _ _ hQ φ hsurj hle
      let g := k + 1
      have hg4 : 4 ≤ g := Nat.succ_le_succ hk
      let H := T.datum g (Nat.le_succ_of_le hk) b
      let Hprev := T.datum k hk true
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_succ_of_le hk)⟩
      -- First note that by `ih`, EVERY finite non-abelian simple quotient `S` of `Hprev.K` has `pslOrder k 2 ≤ |S|`!
      have hIH_lb : ∀ (S : Type) [Group S] [Fintype S] [IsSimpleGroup S], ¬ IsAbelianGroup S →
          ∀ ψ : Hprev.K →* S, Function.Surjective ψ → pslOrder k 2 ≤ Fintype.card S := by
        intro S _ _ _ hS ψ hψ
        by_contra hlt
        push Not at hlt
        have := (ih true S hS ψ hψ (le_of_lt hlt)).2.1
        omega
      -- Prove `φ (H.twist (H.cutDisk i0)) = 1` (eliminate Case B).
      have htw : φ (H.twist (H.cutDisk i0)) = 1 := by
        by_contra hx1
        set x1 := φ (H.twist (H.cutDisk i0))
        have hnot_ab_dih := (hEngine.1 g (Nat.le_succ_of_le hk) b Q hQ φ hsurj hx1).2.2
        -- Apply Lemma 3.1(4) to `y = x1 ∈ zpowers x1`!
        obtain ⟨S, _, _, _, ψ, hS_nab, hψ_surj, hFacX1, -, hCardCx1, -⟩ :=
          hEngine.2.2 g hg4 b Q hQ φ hsurj hx1 x1 (Subgroup.mem_zpowers x1) hx1
        have hS_lb : pslOrder k 2 ≤ Fintype.card S := hIH_lb S hS_nab ψ hψ_surj
        obtain ⟨Tx1, _, _, hTx1_simp, hTx1_nab, hTx1_sec, hS_sec_Tx1⟩ := hFacX1
        have hTx1_lb : pslOrder k 2 ≤ Fintype.card Tx1 :=
          le_trans hS_lb (card_section_le hS_sec_Tx1)
        have hCx1_lb : 2 * pslOrder k 2 ≤ Nat.card (Subgroup.centralizer ({x1} : Set Q)) :=
          le_trans (Nat.mul_le_mul_left 2 hS_lb) hCardCx1
        by_cases hg4_eq : k = 3
        · -- Base case `g = 4` (`|Q| ≤ 20160`, `|Tx1| ≥ pslOrder 3 2 = 168`)!
          have hle20160 : Fintype.card Q ≤ 20160 := by
            have : pslOrder (3 + 1) 2 = 20160 := by decide
            rw [hg4_eq, this] at hle; exact hle
          have hTx1_168 : 168 ≤ Fintype.card Tx1 := by
            have : pslOrder 3 2 = 168 := by decide
            rw [hg4_eq, this] at hTx1_lb; exact hTx1_lb
          rcases hCFSG.small_simple_centralizers Q hQ hle20160 x1 hx1 with hbad | hlt168
          · exact hnot_ab_dih hbad
          · have := hlt168 Tx1 hTx1_simp hTx1_nab hTx1_sec
            omega
        · -- Inductive case `g ≥ 5` (`k = g - 1 ≥ 4`)!
          have hg5 : 5 ≤ g := by omega
          have hk4 : 4 ≤ k := by omega
          have hQT_ratio : Fintype.card Q < 2 ^ (2 * k + 1) * Fintype.card Tx1 := by
            calc Fintype.card Q ≤ pslOrder (k + 1) 2 := hle
              _ < 2 ^ (2 * k + 1) * pslOrder k 2 := pslOrder_two_ratio_lt k (by omega)
              _ ≤ 2 ^ (2 * k + 1) * Fintype.card Tx1 := Nat.mul_le_mul_left _ hTx1_lb
          have hTx1_pow : 2 ^ (k ^ 2 - 2) < Fintype.card Tx1 :=
            lt_of_lt_of_le (pslOrder_two_gt_pow k (by omega)) hTx1_lb
          rcases hCFSG.cfsg_families Q hQ with
            ⟨m, hm5, ⟨eAm⟩⟩ |
            ⟨s, hord, hmaxC⟩ |
            hpsl2 |
            ⟨m, q, hm3, hq2, hord, hcent⟩ |
            ⟨m, q, hm3, hq2, hne32, hord, hcent⟩ |
            ⟨m, q, hm2, hq2, hne22, hord, hcent⟩ |
            ⟨m, q, hm3, hq3, hqodd, hord, hm3_case, hm4_case⟩ |
            ⟨eps, m, q, hm4, hq2, hord, hcent⟩ |
            ⟨fam, q, hsol | ⟨_, _, _, hG2_3⟩ | ⟨hqmin, hdpos, hQlb, hcent⟩⟩
          · -- Family 1: Alternating `A_m` (`m ≥ 5`)
            let actAm : H.K →* Equiv.Perm (Fin m) :=
              (alternatingGroup (Fin m)).subtype.comp (eAm.toMonoidHom.comp φ)
            have hact_tw : actAm (H.twist (H.cutDisk i0)) ≠ 1 := by
              intro h1
              exact hx1 (eAm.injective (by
                have : eAm x1 = 1 := Subtype.ext h1
                simpa using this))
            have hm_lb : 2 * bBound k ≤ m := by
              have h1 := hPerm.2.1 (k + 1) hg4 b m actAm hact_tw
              have h2 := (hPerm.2.2 k hk true).1
              change 2 * minPermDeg (T.datum k hk true).K ≤ m at h1
              omega
            have hQ_fact : 2 * Fintype.card Q = m.factorial := by
              rw [Fintype.card_congr eAm.toEquiv]
              exact two_mul_card_alternatingGroup_fin m (by omega)
            by_cases hk6 : k ≤ 6
            · have hkl : k = 4 ∨ k = 5 ∨ k = 6 := by omega
              rcases hkl with hk4' | hk5' | hk6'
              · rw [hk4'] at hm_lb hle
                have hm16 : 16 ≤ m := by
                  have : bBound 4 = 8 := by decide
                  omega
                have h1 : 2 * pslOrder (4 + 1) 2 < (16 : ℕ).factorial := by decide
                have h2 : (16 : ℕ).factorial ≤ m.factorial := Nat.factorial_le hm16
                omega
              · rw [hk5'] at hm_lb hle
                have hm24 : 24 ≤ m := by
                  have : bBound 5 = 12 := by decide
                  omega
                have h1 : 2 * pslOrder (5 + 1) 2 < (24 : ℕ).factorial := by decide
                have h2 : (24 : ℕ).factorial ≤ m.factorial := Nat.factorial_le hm24
                omega
              · rw [hk6'] at hm_lb hle
                have hm28 : 28 ≤ m := by
                  have : bBound 6 = 14 := by decide
                  omega
                have h1 : 2 * pslOrder (6 + 1) 2 < (21 : ℕ).factorial := by decide
                have h2 : (21 : ℕ).factorial ≤ m.factorial := Nat.factorial_le (by omega)
                omega
            · -- `g ≥ 8` (`k ≥ 7`)
              have hg8 : 8 ≤ k + 1 := by omega
              have hch_le : (k + 1).choose 2 ≤ m := by
                have := two_bBound_pred_ge_choose2 (k + 1) hg8
                change (k + 1).choose 2 ≤ 2 * bBound k at this
                omega
              have h1 := two_mul_pslOrder_lt_choose2_fact (k + 1) (by omega)
              have h2 : ((k + 1).choose 2).factorial ≤ m.factorial := Nat.factorial_le hch_le
              omega
          · -- Family 2: All 26 sporadic simple groups
            obtain ⟨hg0_4, hpsl_lt, hmc_lt⟩ := sporadic_table_check s
            have hg0_le : sporadicG0 s ≤ k + 1 := by
              by_contra hlt
              push Not at hlt
              have h1 : pslOrder (k + 1) 2 ≤ pslOrder (sporadicG0 s - 1) 2 :=
                pslOrder_two_mono (by omega) (by omega)
              omega
            have hpsl_mono : pslOrder (sporadicG0 s - 1) 2 ≤ pslOrder k 2 :=
              pslOrder_two_mono (by omega) (by omega)
            have hC_ub := hmaxC x1 hx1
            omega
          · -- Family 3a (m = 2): `PSL_2(q)`
            exact hnot_ab_dih (hpsl2 x1 hx1)
          · -- Family 3a (`m ≥ 3`): `PSL_m(q)`
            rcases hcent x1 Tx1 hx1 hTx1_simp hTx1_nab hTx1_sec with ⟨hq2', hT_lt⟩ | ⟨hq3, hT_le⟩
            · -- `q = 2`
              rw [hq2'] at hord
              have hm_le_g : m ≤ k + 1 := by
                by_contra hlt; push Not at hlt
                have := pslOrder_two_strictMono (by omega : 1 ≤ k + 1) hlt
                omega
              have h1 : pslOrder (m - 1) 2 ≤ pslOrder k 2 :=
                pslOrder_two_mono (by omega) (by omega)
              omega
            · -- `q ≥ 3`: pure-`ℕ` elimination via `2^3 < q^2`!
              have hratio := pslOrder_ratio_gt m q hm3 hq3
              have hq_2m2 : q ^ (2 * m - 2) < 2 ^ (2 * k + 1) := by
                have h1 : q ^ (2 * m - 2) * Fintype.card Tx1 < 2 ^ (2 * k + 1) * Fintype.card Tx1 := by
                  calc q ^ (2 * m - 2) * Fintype.card Tx1
                      ≤ q ^ (2 * m - 2) * pslOrder (m - 1) q := Nat.mul_le_mul_left _ hT_le
                    _ < pslOrder m q := hratio
                    _ = Fintype.card Q := hord.symm
                    _ < 2 ^ (2 * k + 1) * Fintype.card Tx1 := hQT_ratio
                exact Nat.lt_of_mul_lt_mul_right h1
              have h8_lt_q2 : 2 ^ 3 < q ^ 2 := by
                calc 2 ^ 3 < 3 ^ 2 := by decide
                  _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
              have h3m_lt : 3 * (m - 1) < 2 * k + 1 := by
                have h1 : 2 ^ (3 * (m - 1)) < 2 ^ (2 * k + 1) := by
                  calc 2 ^ (3 * (m - 1)) = (2 ^ 3) ^ (m - 1) := by rw [pow_mul]
                    _ < (q ^ 2) ^ (m - 1) := Nat.pow_lt_pow_left h8_lt_q2 (by omega)
                    _ = q ^ (2 * m - 2) := by rw [← pow_mul]; congr 1; omega
                    _ < 2 ^ (2 * k + 1) := hq_2m2
                exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
              have hT_lt_q : Fintype.card Tx1 < q ^ ((m - 1) ^ 2 - 1) :=
                lt_of_le_of_lt hT_le (pslOrder_lt_pow (m - 1) q (by omega) (by omega))
              have hexp_lt : 2 * (k ^ 2 - 2) + 3 < (2 * k + 1) * (m - 1) := by
                have h1 : 2 ^ (2 * (k ^ 2 - 2) + 3) < 2 ^ ((2 * k + 1) * (m - 1)) := by
                  have hsq : 2 ^ (2 * (k ^ 2 - 2)) < q ^ (2 * ((m - 1) ^ 2 - 1)) := by
                    calc 2 ^ (2 * (k ^ 2 - 2)) = (2 ^ (k ^ 2 - 2)) ^ 2 := by rw [← pow_mul, mul_comm]
                      _ < (q ^ ((m - 1) ^ 2 - 1)) ^ 2 := Nat.pow_lt_pow_left (lt_trans hTx1_pow hT_lt_q) (by decide)
                      _ = q ^ (2 * ((m - 1) ^ 2 - 1)) := by rw [← pow_mul, mul_comm]
                  have hexp_q : 2 * ((m - 1) ^ 2 - 1) + 2 = (2 * m - 2) * (m - 1) := by
                    have hge1 : 1 ≤ (m - 1) ^ 2 := one_le_pow₀ (by omega)
                    zify [hge1, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega]
                    ring
                  calc 2 ^ (2 * (k ^ 2 - 2) + 3)
                      = 2 ^ (2 * (k ^ 2 - 2)) * 2 ^ 3 := by rw [pow_add]
                    _ < q ^ (2 * ((m - 1) ^ 2 - 1)) * q ^ 2 := Nat.mul_lt_mul'' hsq h8_lt_q2
                    _ = (q ^ (2 * m - 2)) ^ (m - 1) := by rw [← pow_add, hexp_q, ← pow_mul]
                    _ < (2 ^ (2 * k + 1)) ^ (m - 1) := Nat.pow_lt_pow_left hq_2m2 (by omega)
                    _ = 2 ^ ((2 * k + 1) * (m - 1)) := by rw [← pow_mul]
                exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
              have h3m_le : 3 * (m - 1) ≤ 2 * k := by omega
              have hmul3 : 3 * (2 * (k ^ 2 - 2) + 3) < (2 * k + 1) * (3 * (m - 1)) := by nlinarith
              have hquad : 3 * (2 * (k ^ 2 - 2) + 3) < (2 * k + 1) * (2 * k) := by nlinarith
              have hk2 : 2 ≤ k ^ 2 := by nlinarith
              zify [hk2] at hquad
              nlinarith
          · -- Family 3b: Unitary `PSU_m(q)`
            exact elim_psu_g5 k m q (Fintype.card Q) (Fintype.card Tx1) hk4 hm3 hle hTx1_lb
              hQT_ratio hTx1_pow hord (hcent x1 Tx1 hx1 hTx1_simp hTx1_nab hTx1_sec)
          · -- Family 3c: Symplectic `PSp_{2m}(q)`
            rcases hcent x1 Tx1 hx1 hTx1_simp hTx1_nab hTx1_sec with
              ⟨hm2', hT_lt⟩ | ⟨hm3', hq2', hT_le⟩ | ⟨hm3', hne32', hT_le⟩
            · subst hm2'
              exact elim_psp_m2_g5 k q (Fintype.card Q) (Fintype.card Tx1) hk4 (by omega)
                hle hTx1_pow hord hT_lt
            · have h1 : 20160 ≤ pslOrder k 2 := by
                calc 20160 = pslOrder 4 2 := by decide
                  _ ≤ pslOrder k 2 := pslOrder_two_mono (by decide) hk4
              omega
            · exact elim_psp_m3_g5 k m q (Fintype.card Q) (Fintype.card Tx1) hk4 hm3' hq2 hne32'
                hle hQT_ratio hTx1_pow hord hT_le
          · -- Family 3d: Odd orthogonal `PΩ_{2m+1}(q)` (`m ≥ 3, q ≥ 3` odd)
            change Fintype.card Q = pspOrder m q at hord
            by_cases hm3' : m = 3
            · subst hm3'
              exact elim_pomega_odd_m3_g5 k q (Fintype.card Q) (Fintype.card Tx1) hk4 hle hTx1_lb
                hTx1_pow hord (hm3_case rfl x1 Tx1 hx1 hTx1_simp hTx1_nab hTx1_sec)
            · have hm4' : 4 ≤ m := by omega
              rcases hm4_case hm4' x1 hx1 with ⟨F, _, h2F, ρ, hinv, hdim⟩ | hT_psp
              · -- Codim-1 reflection kill via Lemma 3.3!
                obtain ⟨a, b', c, d, x, y, z, hlan, -⟩ := H.lantern
                let f : H.K →* Matrix.GeneralLinearGroup (Fin (2 * m + 1)) F := ρ.comp φ
                have hconj : ∀ D : H.Disk, IsConj (ρ x1) (f (H.twist D)) := by
                  intro D
                  obtain ⟨u, hu⟩ := H.trans_disk (H.cutDisk i0) D
                  refine isConj_iff.mpr ⟨f u, ?_⟩
                  show f u * ρ x1 * (f u)⁻¹ = f (H.twist D)
                  change f u * f (H.twist (H.cutDisk i0)) * (f u)⁻¹ = f (H.twist D)
                  rw [← map_inv, ← map_mul, ← map_mul, hu]
                have heq_lan : f (H.twist a) * f (H.twist b') * f (H.twist c) * f (H.twist d) =
                    f (H.twist x) * f (H.twist y) * f (H.twist z) := by
                  simpa [map_mul] using congrArg f hlan
                exact lem_3_3_codim1_kill_proved F h2F (2 * m + 1) (by omega)
                  (ρ x1) (f (H.twist a)) (f (H.twist b')) (f (H.twist c)) (f (H.twist d))
                  (f (H.twist x)) (f (H.twist y)) (f (H.twist z))
                  hinv hdim (hconj a) (hconj b') (hconj c) (hconj d) (hconj x) (hconj y) (hconj z)
                  heq_lan
              · exact elim_psp_m3_g5 k m q (Fintype.card Q) (Fintype.card Tx1) hk4 (by omega)
                  (by omega) (by omega) hle hQT_ratio hTx1_pow hord
                  (hT_psp Tx1 hTx1_simp hTx1_nab hTx1_sec)
          · -- Family 3e: Even orthogonal `PΩ_{2m}^ε(q)` (`m ≥ 4, q ≥ 2`)
            exact elim_pomega_even_g5 eps k m q (Fintype.card Q) (Fintype.card Tx1) hk4 hm4 hq2
              hle hQT_ratio hTx1_pow hord (hcent x1 Tx1 hx1 hTx1_simp hTx1_nab hTx1_sec)
          · -- Family 4a: Soluble centralizers (`^2B_2(q)`, `^2F_4(2)'`)
            exact hsol x1 Tx1 hx1 hTx1_simp hTx1_nab hTx1_sec
          · -- Family 4b: `G_2(3)` (`|T| ≤ 6048 < 20160 = pslOrder 4 2 ≤ |T|`)
            have h6048 := hG2_3 x1 Tx1 hx1 hTx1_simp hTx1_nab hTx1_sec
            have h20160 : 20160 ≤ pslOrder k 2 := by
              calc 20160 = pslOrder 4 2 := by decide
                _ ≤ pslOrder k 2 := pslOrder_two_mono (by decide) hk4
            omega
          · -- Family 4c: Generic exceptional Lie-type families (Table 3)
            have hT_ub := hcent x1 Tx1 hx1 hTx1_simp hTx1_nab hTx1_sec
            exact exceptional_generic_elim fam q g (Fintype.card Q) (Fintype.card Tx1)
              hg5 hqmin hdpos hQlb hle (by simpa [show g - 1 = k by omega] using hTx1_lb) hT_ub
      -- Case A finishes the inductive step `g = k + 1`!
      have hQ1 : 1 < Fintype.card Q := by
        have h60 := (simple_nonabelian_card_ge_60_and_A5 Q hQ).1
        omega
      have hA := hCaseA g (Nat.le_succ_of_le hk) b Q hQ1 φ hsurj htw
      have heq : Fintype.card Q = pslOrder g 2 := le_antisymm hle hA.1
      exact ⟨htw, heq, hA.2 heq⟩
  -- Helper: any finite nontrivial quotient `Q` of `H.K` (`g ≥ 3`) with `|Q| = pslOrder g 2` kills `Tw`!
  have hKillsTw_of_eq : ∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      ∀ (Q : Type) [Group Q] [Fintype Q], 1 < Fintype.card Q →
      ∀ φ : H.K →* Q, Function.Surjective φ → Fintype.card Q ≤ pslOrder g 2 →
        Fintype.card Q = pslOrder g 2 ∧
        Nonempty (Q ≃* PSL g (ZMod 2)) ∧
        ∀ t ∈ H.Tw.subgroupOf H.detHom.ker, φ t = 1 := by
    intro g hg b; dsimp only; intro Q _ _ hQ1 φ hsurj hle
    classical
    let H := T.datum g hg b
    have hK_perf : commutator H.K = ⊤ := (lem_2_1_perfection_proved g hg b H).2.2.1
    have hQ_perf : commutator Q = ⊤ := perfect_of_surj φ hsurj hK_perf
    have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hQ1
    obtain ⟨M, hM_norm, hM_ne, hM_max⟩ := exists_maximal_proper_normal (exists_ne (1 : Q))
    have : M.Normal := hM_norm
    let S := Q ⧸ M
    have : Nontrivial S := by
      have hex : ∃ q : Q, q ∉ M := by
        by_contra hall; push Not at hall
        exact hM_ne (eq_top_iff.mpr (fun q _ => hall q))
      obtain ⟨q, hq⟩ := hex
      exact ⟨QuotientGroup.mk q, 1, fun h => hq ((QuotientGroup.eq_one_iff q).mp h)⟩
    have hS_simp : IsSimpleGroup S := by
      refine ⟨?_⟩
      intro N hN
      let N' : Subgroup Q := N.comap (QuotientGroup.mk' M)
      have hN'_norm : N'.Normal := inferInstance
      have hM_le : M ≤ N' := by
        intro x hx; change (QuotientGroup.mk x : S) ∈ N
        rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact N.one_mem
      rcases hM_max N' hN'_norm hM_le with hMN | hNtop
      · left; rw [eq_bot_iff]; intro q hq
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
        exact (QuotientGroup.eq_one_iff x).mpr (hMN ▸ hq)
      · right; rw [eq_top_iff]; intro q _
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
        have hx : x ∈ N' := hNtop ▸ Subgroup.mem_top x
        exact hx
    have hS_nab : ¬ IsAbelianGroup S := by
      intro hab
      have hperfS : commutator S = ⊤ :=
        perfect_of_surj (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M) hQ_perf
      have htrivS : ∀ x : S, x = 1 := by
        have hle' : commutator S ≤ ⊥ := by
          rw [commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨a, c, rfl⟩
          rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_def, hab a c]; group
        intro x; exact Subgroup.mem_bot.mp (hle' (hperfS ▸ Subgroup.mem_top x))
      exact hM_ne (eq_top_iff.mpr (fun x _ => (QuotientGroup.eq_one_iff x).mp (htrivS (QuotientGroup.mk' M x))))
    let ψ : H.K →* S := (QuotientGroup.mk' M).comp φ
    have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective M).comp hsurj
    have hS_le_Q : Fintype.card S ≤ Fintype.card Q := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
    obtain ⟨htwS, hS_eq, ⟨eS⟩⟩ := hPart1 g hg b S hS_nab ψ hψ_surj (le_trans hS_le_Q hle)
    have hQ_eq : Fintype.card Q = pslOrder g 2 := le_antisymm hle (hS_eq ▸ hS_le_Q)
    have hM_bot : M = ⊥ := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup M
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_eq, hS_eq] at hlag
      have hpos := pslOrder_two_pos g
      have hM1 : Nat.card M = 1 := by nlinarith
      rw [eq_bot_iff]; intro x hx
      rw [Subgroup.mem_bot]
      have : Subsingleton M :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; exact le_of_eq hM1)
      exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ 1)
    have hmk_inj : Function.Injective (QuotientGroup.mk' M) := by
      rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hM_bot]
    let eQS : Q ≃* S := MulEquiv.ofBijective (QuotientGroup.mk' M) ⟨hmk_inj, QuotientGroup.mk'_surjective M⟩
    have htwQ : φ (H.twist (H.cutDisk ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩)) = 1 :=
      hmk_inj (by rw [map_one]; exact htwS)
    have hTw_le : H.Tw.subgroupOf H.detHom.ker ≤ φ.ker := by
      have hng := (lem_2_1_perfection_proved g hg b H).2.1.2.1
      rw [hng]
      exact Subgroup.normalClosure_le_normal (by rintro _ rfl; exact htwQ)
    exact ⟨hQ_eq, ⟨eQS.trans eS⟩, fun t ht => MonoidHom.mem_ker.mp (hTw_le ht)⟩
  -- Part 2: Uniqueness of surjections `H.K ↠ PSL g (ZMod 2)` up to `MulAut (PSL g (ZMod 2))`!
  refine ⟨hPart1, ?_⟩
  intro g hg b; dsimp only; intro φ₁ φ₂ h1 h2
  let H := T.datum g hg b
  have hcard : Fintype.card (PSL g (ZMod 2)) = pslOrder g 2 := card_psl_zmod2_eq_pslOrder g (by omega)
  have hcard1 : 1 < Fintype.card (PSL g (ZMod 2)) := by
    rw [hcard]
    calc 1 < pslOrder 3 2 := by decide
      _ ≤ pslOrder g 2 := pslOrder_two_mono (by decide) hg
  have hkill1 := (hKillsTw_of_eq g hg b (PSL g (ZMod 2)) hcard1 φ₁ h1 (le_of_eq hcard)).2.2
  have hkill2 := (hKillsTw_of_eq g hg b (PSL g (ZMod 2)) hcard1 φ₂ h2 (le_of_eq hcard)).2.2
  let eQ : (H.K ⧸ H.psiK.ker) ≃* H.SQuot :=
    QuotientGroup.quotientKerEquivOfSurjective H.psiK H.psiK_surj
  let φ₁bar : H.SQuot →* PSL g (ZMod 2) :=
    (QuotientGroup.lift H.psiK.ker φ₁ (by rw [H.psiK_ker]; exact fun t ht => hkill1 t ht)).comp
      eQ.symm.toMonoidHom
  let φ₂bar : H.SQuot →* PSL g (ZMod 2) :=
    (QuotientGroup.lift H.psiK.ker φ₂ (by rw [H.psiK_ker]; exact fun t ht => hkill2 t ht)).comp
      eQ.symm.toMonoidHom
  have hfact1 : ∀ x : H.K, φ₁bar (H.psiK x) = φ₁ x := by
    intro x
    have hq : eQ.symm (H.psiK x) = QuotientGroup.mk x := by apply eQ.injective; rw [eQ.apply_symm_apply]; rfl
    simp [φ₁bar, hq]
  have hfact2 : ∀ x : H.K, φ₂bar (H.psiK x) = φ₂ x := by
    intro x
    have hq : eQ.symm (H.psiK x) = QuotientGroup.mk x := by apply eQ.injective; rw [eQ.apply_symm_apply]; rfl
    simp [φ₂bar, hq]
  have hbar1 : Function.Surjective φ₁bar := fun q => by
    obtain ⟨x, rfl⟩ := h1 q; exact ⟨H.psiK x, hfact1 x⟩
  have hbar2 : Function.Surjective φ₂bar := fun q => by
    obtain ⟨x, rfl⟩ := h2 q; exact ⟨H.psiK x, hfact2 x⟩
  obtain ⟨α, hα⟩ := hBKP.unique_psl2 g hg b φ₁bar φ₂bar hbar1 hbar2
  exact ⟨α, fun x => by rw [← hfact2 x, ← hfact1 x, hα (H.psiK x)]⟩

/-- `center (PSL g (ZMod 2)) = ⊥` for all `g ≥ 1`. -/
private lemma center_psl_zmod2_bot (g : ℕ) :
    Subgroup.center (PSL g (ZMod 2)) = ⊥ := by
  have hbot := center_sl_zmod2_bot g
  have hinj : Function.Injective (toPSL g (ZMod 2)) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hbot]
  let e : Matrix.SpecialLinearGroup (Fin g) (ZMod 2) ≃* PSL g (ZMod 2) :=
    MulEquiv.ofBijective (toPSL g (ZMod 2)) ⟨hinj, QuotientGroup.mk'_surjective _⟩
  rw [eq_bot_iff]; intro q hq
  rw [Subgroup.mem_bot]
  have hpre : e.symm q ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin g) (ZMod 2)) := by
    rw [Subgroup.mem_center_iff]; intro A
    apply e.injective; rw [map_mul, map_mul, e.apply_symm_apply]
    exact Subgroup.mem_center_iff.mp hq (e A)
  have hpre1 : e.symm q = 1 := Subgroup.mem_bot.mp (hbot ▸ hpre)
  exact e.symm.injective (by simpa using hpre1)

/-- **Theorem 1.2 Part 1 proved**: unique minimality of `PSL_g(2)` for `K_{g,b}`, `Mod^+(V_g)`,
and `Mod^±(V_g)` (`g ≥ 3`), killing `Tw(V_g)` and planar reflection, and factoring uniquely up to
`Aut(PSL_g(2))`. -/
theorem thm_1_2_part1_proved (T : HandlebodyTower)
    (hBKP : BKP2019Input T) (hCFSG : CFSGMinimalityInput) :
    (∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      ∀ (Q : Type) [Group Q] [Fintype Q], 1 < Fintype.card Q →
      ∀ φ : H.K →* Q, Function.Surjective φ →
        pslOrder g 2 ≤ Fintype.card Q ∧
        (Fintype.card Q = pslOrder g 2 →
          Nonempty (Q ≃* PSL g (ZMod 2)) ∧
          ∀ t ∈ H.Tw.subgroupOf H.detHom.ker, φ t = 1)) ∧
    (∀ g (hg : 3 ≤ g),
      let H := T.datum g hg false
      ∀ (Q : Type) [Group Q] [Fintype Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.ModPlus →* Q, Function.Surjective φ →
        pslOrder g 2 ≤ Fintype.card Q ∧
        (Fintype.card Q = pslOrder g 2 →
          Nonempty (Q ≃* PSL g (ZMod 2)) ∧
          ∀ t ∈ H.Tw, φ t = 1)) ∧
    (∀ g (hg : 3 ≤ g),
      let H := T.datum g hg false
      ∀ (Q : Type) [Group Q] [Fintype Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.ModPM →* Q, Function.Surjective φ →
        pslOrder g 2 ≤ Fintype.card Q ∧
        (Fintype.card Q = pslOrder g 2 →
          Nonempty (Q ≃* PSL g (ZMod 2)) ∧
          (∀ t ∈ H.Tw, φ (SemidirectProduct.inl t) = 1) ∧
          φ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = 1)) ∧
    (∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      ∀ φ₁ φ₂ : H.K →* PSL g (ZMod 2),
        Function.Surjective φ₁ → Function.Surjective φ₂ →
        ∃ α : MulAut (PSL g (ZMod 2)), ∀ x, φ₂ x = α (φ₁ x)) ∧
    (∀ g (hg : 3 ≤ g),
      let H := T.datum g hg false
      (∀ φ₁ φ₂ : H.ModPlus →* PSL g (ZMod 2),
        Function.Surjective φ₁ → Function.Surjective φ₂ →
        ∃ α : MulAut (PSL g (ZMod 2)), ∀ x, φ₂ x = α (φ₁ x)) ∧
      (∀ φ₁ φ₂ : H.ModPM →* PSL g (ZMod 2),
        Function.Surjective φ₁ → Function.Surjective φ₂ →
        ∃ α : MulAut (PSL g (ZMod 2)), ∀ x, φ₂ x = α (φ₁ x))) := by
  have hMain := thm_4_1_main_minimality_proved T hBKP hCFSG
  -- Part 1: Any nontrivial finite quotient `Q` of `H.K` (`g ≥ 3`)
  have hPartK : ∀ g (hg : 3 ≤ g) (b : Bool),
      let H := T.datum g hg b
      ∀ (Q : Type) [Group Q] [Fintype Q], 1 < Fintype.card Q →
      ∀ φ : H.K →* Q, Function.Surjective φ →
        pslOrder g 2 ≤ Fintype.card Q ∧
        (Fintype.card Q = pslOrder g 2 →
          Nonempty (Q ≃* PSL g (ZMod 2)) ∧
          ∀ t ∈ H.Tw.subgroupOf H.detHom.ker, φ t = 1) := by
    intro g hg b; dsimp only; intro Q _ _ hQ1 φ hsurj
    classical
    let H := T.datum g hg b
    have hK_perf : commutator H.K = ⊤ := (lem_2_1_perfection_proved g hg b H).2.2.1
    have hQ_perf : commutator Q = ⊤ := perfect_of_surj φ hsurj hK_perf
    have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hQ1
    obtain ⟨M, hM_norm, hM_ne, hM_max⟩ := exists_maximal_proper_normal (exists_ne (1 : Q))
    have : M.Normal := hM_norm
    let S := Q ⧸ M
    have : Nontrivial S := by
      have hex : ∃ q : Q, q ∉ M := by
        by_contra hall; push Not at hall
        exact hM_ne (eq_top_iff.mpr (fun q _ => hall q))
      obtain ⟨q, hq⟩ := hex
      exact ⟨QuotientGroup.mk q, 1, fun h => hq ((QuotientGroup.eq_one_iff q).mp h)⟩
    have hS_simp : IsSimpleGroup S := by
      refine ⟨?_⟩; intro N hN
      let N' : Subgroup Q := N.comap (QuotientGroup.mk' M)
      have hN'_norm : N'.Normal := inferInstance
      have hM_le : M ≤ N' := by
        intro x hx; change (QuotientGroup.mk x : S) ∈ N
        rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact N.one_mem
      rcases hM_max N' hN'_norm hM_le with hMN | hNtop
      · left; rw [eq_bot_iff]; intro q hq
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
        exact (QuotientGroup.eq_one_iff x).mpr (hMN ▸ hq)
      · right; rw [eq_top_iff]; intro q _
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
        have hx : x ∈ N' := hNtop ▸ Subgroup.mem_top x
        exact hx
    have hS_nab : ¬ IsAbelianGroup S := by
      intro hab
      have hperfS : commutator S = ⊤ :=
        perfect_of_surj (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M) hQ_perf
      have htrivS : ∀ x : S, x = 1 := by
        have hle' : commutator S ≤ ⊥ := by
          rw [commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨a, c, rfl⟩
          rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_def, hab a c]; group
        intro x; exact Subgroup.mem_bot.mp (hle' (hperfS ▸ Subgroup.mem_top x))
      exact hM_ne (eq_top_iff.mpr (fun x _ => (QuotientGroup.eq_one_iff x).mp (htrivS (QuotientGroup.mk' M x))))
    let ψ : H.K →* S := (QuotientGroup.mk' M).comp φ
    have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective M).comp hsurj
    have hS_le_Q : Fintype.card S ≤ Fintype.card Q := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
    have hS_ge : pslOrder g 2 ≤ Fintype.card S := by
      by_contra hlt; push Not at hlt
      have := (hMain.1 g hg b S hS_nab ψ hψ_surj (le_of_lt hlt)).2.1
      omega
    refine ⟨le_trans hS_ge hS_le_Q, ?_⟩
    intro hQ_eq
    have hS_eq : Fintype.card S = pslOrder g 2 := le_antisymm (hQ_eq ▸ hS_le_Q) hS_ge
    obtain ⟨htwS, _, ⟨eS⟩⟩ := hMain.1 g hg b S hS_nab ψ hψ_surj (le_of_eq hS_eq)
    have hM_bot : M = ⊥ := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup M
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_eq, hS_eq] at hlag
      have hpos := pslOrder_two_pos g
      have hM1 : Nat.card M = 1 := by nlinarith
      rw [eq_bot_iff]; intro x hx; rw [Subgroup.mem_bot]
      have : Subsingleton M :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; exact le_of_eq hM1)
      exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ 1)
    have hmk_inj : Function.Injective (QuotientGroup.mk' M) := by
      rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hM_bot]
    let eQS : Q ≃* S := MulEquiv.ofBijective (QuotientGroup.mk' M) ⟨hmk_inj, QuotientGroup.mk'_surjective M⟩
    have htwQ : φ (H.twist (H.cutDisk ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hg⟩)) = 1 :=
      hmk_inj (by rw [map_one]; exact htwS)
    have hTw_le : H.Tw.subgroupOf H.detHom.ker ≤ φ.ker := by
      have hng := (lem_2_1_perfection_proved g hg b H).2.1.2.1
      rw [hng]
      exact Subgroup.normalClosure_le_normal (by rintro _ rfl; exact htwQ)
    exact ⟨⟨eQS.trans eS⟩, fun t ht => MonoidHom.mem_ker.mp (hTw_le ht)⟩
  -- Part 2: `ModPlus`
  have hPartPlus : ∀ g (hg : 3 ≤ g),
      let H := T.datum g hg false
      ∀ (Q : Type) [Group Q] [Fintype Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.ModPlus →* Q, Function.Surjective φ →
        pslOrder g 2 ≤ Fintype.card Q ∧
        (Fintype.card Q = pslOrder g 2 →
          Nonempty (Q ≃* PSL g (ZMod 2)) ∧
          ∀ t ∈ H.Tw, φ t = 1) := by
    intro g hg; dsimp only; intro Q _ _ hQ φ hsurj
    let H := T.datum g hg false
    obtain ⟨S, _, _, _, ψ, hS_nab, hψ_surj, hS_le_Q, hS_eq_imp⟩ :=
      (cor_2_2_soluble_reduction_proved g hg H).2.1 Q hQ φ hsurj
    have hS_ge : pslOrder g 2 ≤ Fintype.card S := by
      by_contra hlt; push Not at hlt
      have := (hMain.1 g hg false S hS_nab ψ hψ_surj (le_of_lt hlt)).2.1
      omega
    refine ⟨le_trans hS_ge hS_le_Q, ?_⟩
    intro hQ_eq
    have hS_eq : Fintype.card S = pslOrder g 2 := le_antisymm (hQ_eq ▸ hS_le_Q) hS_ge
    obtain ⟨⟨eQS⟩, htw_imp⟩ := hS_eq_imp (hS_eq.trans hQ_eq.symm)
    obtain ⟨htwS, _, ⟨eS⟩⟩ := hMain.1 g hg false S hS_nab ψ hψ_surj (le_of_eq hS_eq)
    have hTw_le : H.Tw.subgroupOf H.detHom.ker ≤ ψ.ker := by
      have hng := (lem_2_1_perfection_proved g hg false H).2.1.2.1
      rw [hng]
      exact Subgroup.normalClosure_le_normal (by rintro _ rfl; exact htwS)
    refine ⟨⟨eQS.trans eS⟩, fun t ht => ?_⟩
    exact htw_imp ⟨t, H.Tw_le_ker ht⟩ t ht rfl (MonoidHom.mem_ker.mp (hTw_le ht))
  -- Part 3: `ModPM`
  have hPartPM : ∀ g (hg : 3 ≤ g),
      let H := T.datum g hg false
      ∀ (Q : Type) [Group Q] [Fintype Q], ¬ IsAbelianGroup Q →
      ∀ φ : H.ModPM →* Q, Function.Surjective φ →
        pslOrder g 2 ≤ Fintype.card Q ∧
        (Fintype.card Q = pslOrder g 2 →
          Nonempty (Q ≃* PSL g (ZMod 2)) ∧
          (∀ t ∈ H.Tw, φ (SemidirectProduct.inl t) = 1) ∧
          φ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = 1) := by
    intro g hg; dsimp only; intro Q _ _ hQ φ hsurj
    let H := T.datum g hg false
    obtain ⟨S, _, _, _, ψ, hS_nab, hψ_surj, hS_le_Q, hS_eq_imp⟩ :=
      (cor_2_2_soluble_reduction_proved g hg H).2.2 Q hQ φ hsurj
    have hS_ge : pslOrder g 2 ≤ Fintype.card S := by
      by_contra hlt; push Not at hlt
      have := (hMain.1 g hg false S hS_nab ψ hψ_surj (le_of_lt hlt)).2.1
      omega
    refine ⟨le_trans hS_ge hS_le_Q, ?_⟩
    intro hQ_eq
    have hS_eq : Fintype.card S = pslOrder g 2 := le_antisymm (hQ_eq ▸ hS_le_Q) hS_ge
    obtain ⟨⟨eQS⟩, htw_imp⟩ := hS_eq_imp (hS_eq.trans hQ_eq.symm)
    obtain ⟨htwS, _, ⟨eS⟩⟩ := hMain.1 g hg false S hS_nab ψ hψ_surj (le_of_eq hS_eq)
    have hTw_le : H.Tw.subgroupOf H.detHom.ker ≤ ψ.ker := by
      have hng := (lem_2_1_perfection_proved g hg false H).2.1.2.1
      rw [hng]
      exact Subgroup.normalClosure_le_normal (by rintro _ rfl; exact htwS)
    have hkill_Tw : ∀ t ∈ H.Tw, φ (SemidirectProduct.inl t) = 1 := fun t ht =>
      htw_imp ⟨t, H.Tw_le_ker ht⟩ t ht rfl (MonoidHom.mem_ker.mp (hTw_le ht))
    -- Show `φ (inr (ofAdd 1)) ∈ Z(Q) = ⊥`!
    have hkill_refl : φ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = 1 := by
      set r := SemidirectProduct.inr (N := H.ModPlus) (φ := H.reflAction) (Multiplicative.ofAdd 1)
      have hcomm_inl : ∀ x : H.ModPlus, φ r * φ (SemidirectProduct.inl x) = φ (SemidirectProduct.inl x) * φ r := by
        intro x
        have hconj : r * SemidirectProduct.inl x * r⁻¹ =
            SemidirectProduct.inl (H.reflAction (Multiplicative.ofAdd 1) x) := by
          ext <;> simp [r]
        have htw_diff := H.refl_comm_in_Tw x
        have hphi_eq : φ (SemidirectProduct.inl (H.reflAction (Multiplicative.ofAdd 1) x)) =
            φ (SemidirectProduct.inl x) := by
          have h1 : H.reflAction (Multiplicative.ofAdd 1) x =
              (H.reflAction (Multiplicative.ofAdd 1) x * x⁻¹) * x := by group
          rw [h1, map_mul, map_mul, hkill_Tw _ htw_diff, one_mul]
        have hphi_conj : φ r * φ (SemidirectProduct.inl x) * (φ r)⁻¹ = φ (SemidirectProduct.inl x) := by
          rw [← map_inv, ← map_mul, ← map_mul, hconj, hphi_eq]
        exact eq_mul_of_mul_inv_eq hphi_conj
      have hcent : φ r ∈ Subgroup.center Q := by
        rw [Subgroup.mem_center_iff]
        intro q
        obtain ⟨p, rfl⟩ := hsurj q
        have hp_eq : p = SemidirectProduct.inl p.left * SemidirectProduct.inr p.right := by
          ext <;> simp
        rw [hp_eq, map_mul]
        have hcomm_r : φ (SemidirectProduct.inr p.right) * φ r = φ r * φ (SemidirectProduct.inr p.right) := by
          rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
          congr 2; exact mul_comm _ _
        calc φ (SemidirectProduct.inl p.left) * φ (SemidirectProduct.inr p.right) * φ r
            = φ (SemidirectProduct.inl p.left) * (φ (SemidirectProduct.inr p.right) * φ r) := mul_assoc _ _ _
          _ = φ (SemidirectProduct.inl p.left) * (φ r * φ (SemidirectProduct.inr p.right)) := by rw [hcomm_r]
          _ = (φ (SemidirectProduct.inl p.left) * φ r) * φ (SemidirectProduct.inr p.right) := (mul_assoc _ _ _).symm
          _ = (φ r * φ (SemidirectProduct.inl p.left)) * φ (SemidirectProduct.inr p.right) := by rw [← hcomm_inl]
          _ = φ r * (φ (SemidirectProduct.inl p.left) * φ (SemidirectProduct.inr p.right)) := mul_assoc _ _ _
      -- Transfer to `PSL g (ZMod 2)` via `e := eQS.trans eS`, where `center = ⊥`!
      let e := eQS.trans eS
      have he_cent : e (φ r) ∈ Subgroup.center (PSL g (ZMod 2)) := by
        rw [Subgroup.mem_center_iff]; intro y
        obtain ⟨x, rfl⟩ := e.surjective y
        rw [← map_mul, ← map_mul]; congr 1
        exact Subgroup.mem_center_iff.mp hcent x
      rw [center_psl_zmod2_bot, Subgroup.mem_bot] at he_cent
      exact e.injective (by simpa using he_cent)
    exact ⟨⟨eQS.trans eS⟩, hkill_Tw, hkill_refl⟩
  -- Part 5: Uniqueness for `ModPlus` and `ModPM`
  have hUniqPlus : ∀ g (hg : 3 ≤ g),
      let H := T.datum g hg false
      ∀ φ₁ φ₂ : H.ModPlus →* PSL g (ZMod 2),
        Function.Surjective φ₁ → Function.Surjective φ₂ →
        ∃ α : MulAut (PSL g (ZMod 2)), ∀ x, φ₂ x = α (φ₁ x) := by
    intro g hg; dsimp only; intro φ₁ φ₂ h1 h2
    classical
    let H := T.datum g hg false
    have hcard : Fintype.card (PSL g (ZMod 2)) = pslOrder g 2 := card_psl_zmod2_eq_pslOrder g (by omega)
    have hcard1 : 1 < Fintype.card (PSL g (ZMod 2)) := by
      rw [hcard]; calc 1 < pslOrder 3 2 := by decide
        _ ≤ pslOrder g 2 := pslOrder_two_mono (by decide) hg
    have hnab : ¬ IsAbelianGroup (PSL g (ZMod 2)) := by
      intro hab
      have : Nontrivial (PSL g (ZMod 2)) := Fintype.one_lt_card_iff_nontrivial.mp hcard1
      obtain ⟨q, hq⟩ := exists_ne (1 : PSL g (ZMod 2))
      have hmem : q ∈ Subgroup.center (PSL g (ZMod 2)) :=
        Subgroup.mem_center_iff.mpr (fun y => hab y q)
      rw [center_psl_zmod2_bot, Subgroup.mem_bot] at hmem
      exact hq hmem
    -- Restrictions of `φ₁, φ₂` to `H.K` are surjective onto `PSL g (ZMod 2)`!
    have hsurjK : ∀ φ : H.ModPlus →* PSL g (ZMod 2), Function.Surjective φ →
        Function.Surjective (φ.comp H.detHom.ker.subtype) := by
      intro φ hφ
      let φK := φ.comp H.detHom.ker.subtype
      have hnt : 1 < Fintype.card φK.range := by
        by_contra hle1; push Not at hle1
        have : Subsingleton φK.range := Fintype.card_le_one_iff_subsingleton.mp hle1
        have htriv : ∀ k : H.K, φ k.1 = 1 := fun k =>
          congrArg (Subtype.val : φK.range → PSL g (ZMod 2)) (Subsingleton.elim (⟨φ k.1, k, rfl⟩ : φK.range) 1)
        have hK_eq := (lem_2_1_perfection_proved g hg false H).2.2.2.1
        apply hnab; intro a b
        obtain ⟨x, rfl⟩ := hφ a; obtain ⟨y, rfl⟩ := hφ b
        have hc : x * y * x⁻¹ * y⁻¹ ∈ H.detHom.ker := by
          rw [hK_eq, commutator_eq_closure]
          exact Subgroup.subset_closure ⟨x, y, rfl⟩
        have h1' := htriv ⟨_, hc⟩
        simp only [map_mul, map_inv] at h1'
        have : φ x * φ y = φ y * φ x := by
          calc φ x * φ y = (φ x * φ y * (φ x)⁻¹ * (φ y)⁻¹) * (φ y * φ x) := by group
            _ = 1 * (φ y * φ x) := by rw [h1']
            _ = φ y * φ x := one_mul _
        exact this
      have hge := (hPartK g hg false φK.range hnt φK.rangeRestrict φK.rangeRestrict_surjective).1
      have hle' : Fintype.card φK.range ≤ Fintype.card (PSL g (ZMod 2)) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have htop : φK.range = ⊤ := by
        rw [eq_top_iff]
        have hcard_eq : Fintype.card φK.range = Fintype.card (PSL g (ZMod 2)) := by omega
        have hsurj_val : Function.Surjective (Subtype.val : φK.range → PSL g (ZMod 2)) :=
          (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp Subtype.val_injective
        intro q _; obtain ⟨⟨_, hq⟩, rfl⟩ := hsurj_val q; exact hq
      exact MonoidHom.range_eq_top.mp htop
    obtain ⟨α, hα⟩ := hMain.2 g hg false (φ₁.comp H.detHom.ker.subtype) (φ₂.comp H.detHom.ker.subtype)
      (hsurjK φ₁ h1) (hsurjK φ₂ h2)
    refine ⟨α, fun x => ?_⟩
    -- Since `H.detHom.ker` is normal and `φ₁|_{H.K}` is surjective, `(α (φ₁ x))⁻¹ * φ₂ x ∈ center = ⊥`!
    have hdiff_cent : (α (φ₁ x))⁻¹ * φ₂ x ∈ Subgroup.center (PSL g (ZMod 2)) := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨k, hk⟩ := (α.surjective.comp (hsurjK φ₁ h1)) y
      have hconj_mem : x * k.1 * x⁻¹ ∈ H.detHom.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp k.2]; group
      have hα_conj := hα ⟨x * k.1 * x⁻¹, hconj_mem⟩
      change φ₂ (x * k.1 * x⁻¹) = α (φ₁ (x * k.1 * x⁻¹)) at hα_conj
      simp only [map_mul, map_inv] at hα_conj
      have hαk : φ₂ k.1 = y := (hα k).trans hk
      have h1k : α (φ₁ k.1) = y := hk
      rw [hαk, h1k] at hα_conj
      -- `φ₂ x * y * (φ₂ x)⁻¹ = α (φ₁ x) * y * (α (φ₁ x))⁻¹`
      have hcomm : (α (φ₁ x))⁻¹ * φ₂ x * y = y * ((α (φ₁ x))⁻¹ * φ₂ x) := by
        calc (α (φ₁ x))⁻¹ * φ₂ x * y
            = (α (φ₁ x))⁻¹ * (φ₂ x * y * (φ₂ x)⁻¹) * φ₂ x := by group
          _ = (α (φ₁ x))⁻¹ * (α (φ₁ x) * y * (α (φ₁ x))⁻¹) * φ₂ x := by rw [hα_conj]
          _ = y * ((α (φ₁ x))⁻¹ * φ₂ x) := by group
      exact hcomm.symm
    rw [center_psl_zmod2_bot, Subgroup.mem_bot] at hdiff_cent
    exact (inv_mul_eq_one.mp hdiff_cent).symm
  refine ⟨hPartK, hPartPlus, hPartPM, hMain.2, fun g hg => ⟨hUniqPlus g hg, ?_⟩⟩
  -- Uniqueness for `ModPM`
  intro φ₁ φ₂ h1 h2
  let H := T.datum g hg false
  have hcard : Fintype.card (PSL g (ZMod 2)) = pslOrder g 2 := card_psl_zmod2_eq_pslOrder g (by omega)
  have hcard1 : 1 < Fintype.card (PSL g (ZMod 2)) := by
    rw [hcard]; calc 1 < pslOrder 3 2 := by decide
      _ ≤ pslOrder g 2 := pslOrder_two_mono (by decide) hg
  have hnab : ¬ IsAbelianGroup (PSL g (ZMod 2)) := by
    intro hab
    have : Nontrivial (PSL g (ZMod 2)) := Fintype.one_lt_card_iff_nontrivial.mp hcard1
    obtain ⟨q, hq⟩ := exists_ne (1 : PSL g (ZMod 2))
    have hmem : q ∈ Subgroup.center (PSL g (ZMod 2)) :=
      Subgroup.mem_center_iff.mpr (fun y => hab y q)
    rw [center_psl_zmod2_bot, Subgroup.mem_bot] at hmem
    exact hq hmem
  have hr1 := (hPartPM g hg (PSL g (ZMod 2)) hnab φ₁ h1).2 hcard |>.2.2
  have hr2 := (hPartPM g hg (PSL g (ZMod 2)) hnab φ₂ h2).2 hcard |>.2.2
  have hkill_all_inr : ∀ (φ : H.ModPM →* PSL g (ZMod 2)),
      φ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = 1 →
      ∀ z : Multiplicative (ZMod 2), φ (SemidirectProduct.inr z) = 1 := by
    intro φ hr z
    have ha : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
      rcases Multiplicative.toAdd z with ⟨v, hv⟩
      interval_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with h0 | h1'
    · have : z = 1 := by
        change Multiplicative.ofAdd (Multiplicative.toAdd z) = 1
        rw [show Multiplicative.toAdd z = 0 from h0]; rfl
      rw [this, map_one, map_one]
    · have : z = Multiplicative.ofAdd 1 := by
        change Multiplicative.ofAdd (Multiplicative.toAdd z) = Multiplicative.ofAdd 1
        rw [show Multiplicative.toAdd z = 1 from h1']
      rw [this]; exact hr
  have hsurj_inl : ∀ (φ : H.ModPM →* PSL g (ZMod 2)), Function.Surjective φ →
      φ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = 1 →
      Function.Surjective (φ.comp SemidirectProduct.inl) := by
    intro φ hφ hr q
    obtain ⟨p, rfl⟩ := hφ q
    refine ⟨p.left, ?_⟩
    have hp : p = SemidirectProduct.inl p.left * SemidirectProduct.inr p.right := by ext <;> simp
    conv_rhs => rw [hp]
    rw [map_mul, hkill_all_inr φ hr p.right, mul_one]; rfl
  obtain ⟨α, hα⟩ := hUniqPlus g hg (φ₁.comp SemidirectProduct.inl) (φ₂.comp SemidirectProduct.inl)
    (hsurj_inl φ₁ h1 hr1) (hsurj_inl φ₂ h2 hr2)
  refine ⟨α, fun p => ?_⟩
  have hp : p = SemidirectProduct.inl p.left * SemidirectProduct.inr p.right := by ext <;> simp
  rw [hp, map_mul, map_mul, hkill_all_inr φ₁ hr1 p.right, hkill_all_inr φ₂ hr2 p.right,
    mul_one, mul_one]
  exact hα p.left

end MainMinimality

end Handlebody081.Algebra

end
