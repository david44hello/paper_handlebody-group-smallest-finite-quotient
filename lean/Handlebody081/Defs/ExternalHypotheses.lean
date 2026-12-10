/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Handlebody081.Defs.Basic

/-!
# Explicit Topological Interfaces & Named External Literature Hypotheses

This module contains ZERO custom declarations of foundational postulates. Every topological input
from 3-manifold / handlebody theory (outside Mathlib) and every cited published theorem (Luft 1978,
Wajnryb 1998, Popescu 2008, Baumeister–Kielak–Pierro 2019, CFSG / ATLAS / Liebeck–Seitz 2012,
Bass–Milnor–Serre 1967, BHMV 1995 / Vinberg 1971 / Weisfeiler 1984 / Chebotarev) enters as an
explicit named `structure` or `Prop` hypothesis passed to the corresponding theorems in
`Handlebody081.Paper.Statements`.
-/

@[expose] public section

namespace Handlebody081

/-- Topological handlebody group datum for genus `g ≥ 3` and `b ∈ {0, 1}` marked boundary disks,
recording the exact geometric properties proved in Section 2 (transitivity on non-separating
meridians and connected pairs, the 7-meridian lantern, normal generation of `Tw` via Luft/Birman,
the `3g - 3` pants decomposition `P_g`, the inductive embedding `K_{g-1, 1} → C_{K_{g,b}}(T_{D_1})`,
and connectedness of the non-separating meridian graph + cut-system transitivity). -/
structure HandlebodyDatum (g : ℕ) (b : Bool) where
  ModPlus : Type
  [instModPlus : Group ModPlus]
  detHom : ModPlus →* Multiplicative (ZMod 2)
  detHom_surj : Function.Surjective detHom
  /-- Orientation-reversing planar reflection action on `ModPlus` (fixing `π_1(V_g)`). -/
  reflAction : Multiplicative (ZMod 2) →* MulAut ModPlus
  refl_preserves_det : ∀ x : ModPlus, detHom (reflAction (Multiplicative.ofAdd 1) x) = detHom x
  /-- Twist subgroup `Tw(V_g, b) ≤ K_{g, b} = ker(detHom)`. -/
  Tw : Subgroup ModPlus
  Tw_le_ker : Tw ≤ detHom.ker
  Tw_normal : Tw.Normal
  /-- Reflection commutes with `ModPlus` modulo `Tw` (since `ρ` acts trivially on `π_1(V_g)`). -/
  refl_comm_in_Tw : ∀ x : ModPlus, reflAction (Multiplicative.ofAdd 1) x * x⁻¹ ∈ Tw
  /-- Quotient `K_{g, b} / Tw(V_g, b)` (`SOut(F_g)` for `b = false`, `SAut(F_g)` for `b = true`). -/
  SQuot : Type
  [instSQuot : Group SQuot]
  psiK : detHom.ker →* SQuot
  psiK_surj : Function.Surjective psiK
  psiK_ker : psiK.ker = Tw.subgroupOf detHom.ker
  /-- `SQuot` is a quotient of `SAut(F_g)` (hence perfect for `g ≥ 3`). -/
  fromSAut : SAutFg g →* SQuot
  fromSAut_surj : Function.Surjective fromSAut
  /-- Isotopy classes of non-separating meridian disks in `V_g \ B_1`. -/
  Disk : Type
  twist : Disk → detHom.ker
  twist_mem_Tw : ∀ D : Disk, (twist D).1 ∈ Tw
  /-- `K_{g, b}` acts on non-separating meridians by conjugation (`f T_D f⁻¹ = T_{f(D)}`). -/
  conj_twist : ∀ (k : detHom.ker) (D : Disk), ∃ D' : Disk, k * twist D * k⁻¹ = twist D'
  /-- Symmetric relation: `D` and `D'` are disjoint with `V_g \ (D ∪ D')` connected. -/
  ConnPair : Disk → Disk → Prop
  connPair_symm : ∀ D D', ConnPair D D' → ConnPair D' D
  connPair_comm : ∀ D D', ConnPair D D' → twist D * twist D' = twist D' * twist D
  /-- Standard distinguished cut system `D_1, ..., D_g` of disjoint non-separating meridians. -/
  cutDisk : Fin g → Disk
  cutDisk_conn : ∀ i j : Fin g, i ≠ j → ConnPair (cutDisk i) (cutDisk j)
  /-- Lemma 2.1(1): `K_{g, b}` acts transitively on non-separating meridians and connected pairs. -/
  trans_disk : ∀ D D' : Disk, ∃ k : detHom.ker, k * twist D * k⁻¹ = twist D'
  trans_pair : ∀ D₁ D₂ D₁' D₂' : Disk, ConnPair D₁ D₂ → ConnPair D₁' D₂' →
    ∃ k : detHom.ker, k * twist D₁ * k⁻¹ = twist D₁' ∧ k * twist D₂ * k⁻¹ = twist D₂'
  /-- All-non-separating 7-meridian lantern `(2.1)` with all six other curves connected to `a`. -/
  lantern : ∃ a b' c d x y z : Disk,
    twist a * twist b' * twist c * twist d = twist x * twist y * twist z ∧
    ConnPair a b' ∧ ConnPair a c ∧ ConnPair a d ∧
    ConnPair a x ∧ ConnPair a y ∧ ConnPair a z ∧
    ConnPair b' c ∧ ConnPair b' d ∧ ConnPair c d
  /-- Luft (1978) + Birman exact sequence + separating-meridian lantern: `Tw` is normally
  generated in `K_{g, b}` by `T_{D_1}` (for any non-separating meridian `D_1`). -/
  Tw_normalGen : ∀ D₀ : Disk,
    Tw.subgroupOf detHom.ker ≤ Subgroup.normalClosure ({twist D₀} : Set detHom.ker)
  /-- Maximal pants decomposition `P_g` of `3g - 3` pairwise connected non-separating meridians. -/
  pants : Fin (3 * g - 3) → Disk
  pants_conn : ∀ i j : Fin (3 * g - 3), i ≠ j → ConnPair (pants i) (pants j)
  /-- Centralizer witnesses (handles 2–3 swap + flip) for non-abelian/non-dihedral centralizer. -/
  swap_witness : ∀ (_ : 3 ≤ g),
    ∃ (D₁ D₂ D₃ D₄ : Disk) (h : detHom.ker),
      ConnPair D₁ D₂ ∧ ConnPair D₁ D₃ ∧ ConnPair D₁ D₄ ∧
      ConnPair D₂ D₃ ∧ ConnPair D₂ D₄ ∧ ConnPair D₃ D₄ ∧
      h * twist D₁ * h⁻¹ = twist D₁ ∧
      h * twist D₂ * h⁻¹ = twist D₃
  /-- Connectedness of the non-separating meridian graph `G_ns(V_g, b)` (Section 7 Step 1). -/
  graph_connected : ∀ D D' : Disk, Relation.ReflTransGen ConnPair D D'
  /-- Cut-system swap symmetry and `D_1' = ∂(1^+ ∪ 2^+)` replacement (Section 7 Step 2). -/
  cut_swap : ∀ (i j : Fin g), i ≠ j →
    ∃ u : detHom.ker,
      u * twist (cutDisk i) * u⁻¹ = twist (cutDisk j) ∧
      u * twist (cutDisk j) * u⁻¹ = twist (cutDisk i) ∧
      ∀ l : Fin g, l ≠ i → l ≠ j → u * twist (cutDisk l) * u⁻¹ = twist (cutDisk l)
  cut_replace : ∀ (h3 : 3 ≤ g),
    ∃ (D1' : Disk) (u₁ u₂ : detHom.ker),
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) h3⟩
      let i1 : Fin g := ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) h3⟩
      ConnPair (cutDisk i0) D1' ∧ ConnPair (cutDisk i1) D1' ∧
      (u₁ * twist (cutDisk i0) * u₁⁻¹ = twist D1' ∧
        ∀ l : Fin g, l ≠ i0 → u₁ * twist (cutDisk l) * u₁⁻¹ = twist (cutDisk l)) ∧
      (u₂ * twist (cutDisk i1) * u₂⁻¹ = twist D1' ∧
        ∀ l : Fin g, l ≠ i1 → u₂ * twist (cutDisk l) * u₂⁻¹ = twist (cutDisk l))

attribute [instance] HandlebodyDatum.instModPlus HandlebodyDatum.instSQuot

/-- The commutator/determinant-1 subgroup `K_{g, b} = ker(det)` of a `HandlebodyDatum`. -/
abbrev HandlebodyDatum.K {g : ℕ} {b : Bool} (H : HandlebodyDatum g b) : Type :=
  H.detHom.ker

/-- The extended handlebody group `Mod^±(V_g, b) = Mod^+(V_g, b) ⋊ ⟨ρ⟩`. -/
abbrev HandlebodyDatum.ModPM {g : ℕ} {b : Bool} (H : HandlebodyDatum g b) : Type :=
  H.ModPlus ⋊[H.reflAction] Multiplicative (ZMod 2)

/-- Inductive embedding `ι : K_{g-1, 1} →* C_{K_{g, b}}(T_{D_1})` for `g ≥ 4` sending `T_{D_1'}`
to `T_{D_2}` (Section 3, Lemma 3.1(4) & Theorem 1.3(2)). -/
structure HandlebodyTower where
  datum : ∀ g : ℕ, 3 ≤ g → ∀ b : Bool, HandlebodyDatum g b
  embed : ∀ g (hg : 4 ≤ g) (b : Bool),
    let H := datum g (Nat.le_of_succ_le hg) b
    let Hprev := datum (g - 1) (Nat.le_sub_one_of_lt hg) true
    ∃ (ι : Hprev.K →* H.K),
      let i0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_of_succ_le hg)⟩
      let i1 : Fin g := ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) (Nat.le_of_succ_le hg)⟩
      let j0 : Fin (g - 1) := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_sub_one_of_lt hg)⟩
      (∀ x : Hprev.K, ι x * H.twist (H.cutDisk i0) = H.twist (H.cutDisk i0) * ι x) ∧
      ι (Hprev.twist (Hprev.cutDisk j0)) = H.twist (H.cutDisk i1)

/-- **External Input (Refereed): Baumeister–Kielak–Pierro (Proc. LMS 118, 2019, Thms. 1.1 & 1.2).**
Minimal finite quotient and minimal permutation degree lower bounds for `SAut(F_g)` / `SOut(F_g)`. -/
structure BKP2019Input (T : HandlebodyTower) : Prop where
  /-- Theorem 1.1 of BKP (2019): every nontrivial finite quotient `Q` of `SAut(F_g)` or `SOut(F_g)`
  (`g ≥ 3`) satisfies `|Q| ≥ |PSL_g(2)|`, with equality iff `Q ≃* PSL_g(2)` and unique up to
  `Aut(PSL_g(2))`. -/
  min_quot : ∀ g (hg : 3 ≤ g) (b : Bool) (Q : Type) [Group Q] [Fintype Q]
      (φ : (T.datum g hg b).SQuot →* Q),
    Function.Surjective φ → 1 < Fintype.card Q →
    pslOrder g 2 ≤ Fintype.card Q ∧
    (Fintype.card Q = pslOrder g 2 → Nonempty (Q ≃* PSL g (ZMod 2)))
  /-- Uniqueness up to `Aut(PSL_g(2))` of surjections `SQuot ↠ PSL_g(2)` (BKP 2019 Thm. 1.1). -/
  unique_psl2 : ∀ g (hg : 3 ≤ g) (b : Bool)
      (φ₁ φ₂ : (T.datum g hg b).SQuot →* PSL g (ZMod 2)),
    Function.Surjective φ₁ → Function.Surjective φ₂ →
    ∃ α : MulAut (PSL g (ZMod 2)), ∀ x, φ₂ x = α (φ₁ x)
  /-- Existence of the natural surjection `SQuot ↠ PSL_g(2)` (BKP 2019). -/
  exists_psl2 : ∀ g (hg : 3 ≤ g) (b : Bool),
    ∃ φ : (T.datum g hg b).SQuot →* PSL g (ZMod 2), Function.Surjective φ
  /-- Section 3 of BKP (2019) (Lemmas 3.1, 3.5, Cor. 3.16): small-genus minimal permutation
  degree lower bounds `k(g) ≥ b(g)` for `3 ≤ g ≤ 9`. -/
  perm_deg_small : ∀ g (hg : 3 ≤ g), g ≤ 9 → ∀ b : Bool,
    bBound g ≤ minPermDeg (T.datum g hg b).SQuot
  /-- Theorem 1.2 of BKP (2019): for `g ≥ 10` and `2 ≤ r ≤ g / 2 - 3` (i.e. `2 * r + 6 ≤ g`),
  `k(g) ≥ min (2^(g - r - p(g))) (g.choose r)` where `p(g) = 1` for even `g` and `0` for odd `g`. -/
  perm_deg_bkp : ∀ g (hg : 3 ≤ g), 10 ≤ g → ∀ r : ℕ, 2 ≤ r → 2 * r + 6 ≤ g → ∀ b : Bool,
    min (2 ^ (g - r - if Even g then 1 else 0)) (g.choose r) ≤
      minPermDeg (T.datum g hg b).SQuot

/-- Enumeration of the 26 sporadic simple groups for Table 2 of Appendix A. -/
inductive SporadicGroup : Type
  | M11 | M12 | J1 | M22 | J2 | M23 | HS | J3 | M24 | McL | He | Ru | Suz | ON
  | Co3 | Co2 | Fi22 | HN | Ly | Th | Fi23 | Co1 | J4 | Fi24' | B | M
  deriving DecidableEq

/-- Enumeration of the 10 exceptional families of finite simple groups of Lie type (Table 3). -/
inductive ExceptionalFamily : Type
  | Sz | Ree2G2 | G2 | D4_3 | Ree2F4 | F4 | E6 | E6_2 | E7 | E8
  deriving DecidableEq

/-- Exact ATLAS orders of the 26 sporadic simple groups (Table 2, Appendix A). -/
def sporadicOrder : SporadicGroup → ℕ
  | .M11 => 7920
  | .M12 => 95040
  | .J1 => 175560
  | .M22 => 443520
  | .J2 => 604800
  | .M23 => 10200960
  | .HS => 44352000
  | .J3 => 50232960
  | .M24 => 244823040
  | .McL => 898128000
  | .He => 4030387200
  | .Ru => 145926144000
  | .Suz => 448345497600
  | .ON => 460815505920
  | .Co3 => 495766656000
  | .Co2 => 42305421312000
  | .Fi22 => 64561751654400
  | .HN => 273030912000000
  | .Ly => 51765179004000000
  | .Th => 90745943887872000
  | .Fi23 => 4089470473293004800
  | .Co1 => 4157776806543360000
  | .J4 => 86775571046077562880
  | .Fi24' => 1255205709190661721292800
  | .B => 4154781481226426191177580544000000
  | .M => 808017424794512875886459904961710757005754368000000000

/-- Exact ATLAS maximal prime-order element centralizer orders of the 26 sporadic simple groups
(Table 2, Appendix A). -/
def sporadicMaxCent : SporadicGroup → ℕ
  | .M11 => 48
  | .M12 => 240
  | .J1 => 120
  | .M22 => 384
  | .J2 => 1920
  | .M23 => 2688
  | .HS => 7680
  | .J3 => 1920
  | .M24 => 21504
  | .McL => 40320
  | .He => 161280
  | .Ru => 245760
  | .Suz => 9797760
  | .ON => 161280
  | .Co3 => 2903040
  | .Co2 => 743178240
  | .Fi22 => 18393661440
  | .HN => 177408000
  | .Ly => 2694384000
  | .Th => 92897280
  | .Fi23 => 129123503308800
  | .Co1 => 1345036492800
  | .J4 => 21799895040
  | .Fi24' => 258247006617600
  | .B => 306130633202801475584000
  | .M => 8309562962452852382355161088000000

/-- Exceptional-family Lie-type order and centralizer exponent parameters `(D, D_max, c1_num, q_min)`
from Table 3 (Appendix A), with `c1 = c1_num / 100`. -/
def exceptionalParams : ExceptionalFamily → ℕ × ℕ × ℕ × ℕ
  | .Sz => (5, 0, 100, 8)
  | .Ree2G2 => (7, 3, 96, 27)
  | .G2 => (14, 8, 87, 4)
  | .D4_3 => (28, 9, 78, 2)
  | .Ree2F4 => (26, 8, 87, 8)
  | .F4 => (52, 36, 73, 2)
  | .E6 => (78, 45, 20, 2)
  | .E6_2 => (78, 45, 20, 2)
  | .E7 => (133, 78, 35, 2)
  | .E8 => (248, 133, 74, 2)

/-- **External Input (Refereed): CFSG Classification & Centralizer Structure Bounds**
(ATLAS 1985; GLS3 1998; Carter 1985; Aschbacher–Seitz 1976; Liebeck–Seitz 2012, Thms. 3.1 & 6.1,
Tables 22.1.1–22.1.5; Suzuki 1962). Every arithmetic/order elimination in Section 4 and Appendix A
is proved unconditionally in Lean; this structure records ONLY the external classification and
centralizer structure bounds that feed into the Lean inequalities. -/
structure CFSGMinimalityInput : Prop where
  /-- Base case `g = 3, 4` ATLAS catalogue: every finite non-abelian simple group `Q` with
  `|Q| ≤ 20160` either has abelian/dihedral centralizers (`PSL_2(q)`), has all non-identity
  centralizers solvable, or has every non-abelian simple centralizer composition factor of order
  strictly less than `168` (`A_8` has only `A_5` of order `60`). -/
  small_simple_centralizers : ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q],
    ¬ IsAbelianGroup Q → Fintype.card Q ≤ 20160 →
    ∀ y : Q, y ≠ 1 →
      IsAbelianOrDihedral (Subgroup.centralizer ({y} : Set Q)) ∨
      ∀ (T : Type) [Group T] [Fintype T],
        IsSimpleGroup T → ¬ IsAbelianGroup T →
        IsSection T (Subgroup.centralizer ({y} : Set Q)) →
        Fintype.card T < 168
  /-- CFSG family classification for `g ≥ 5`: every finite non-abelian simple group `Q` lies in
  one of the four CFSG families with its order and maximal prime-order centralizer simple
  composition factor bound from ATLAS / Carter / Aschbacher–Seitz / Liebeck–Seitz. -/
  cfsg_families : ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q],
    ¬ IsAbelianGroup Q →
    -- Family 1: Alternating group `A_m` (`m ≥ 5`)
    (∃ m : ℕ, 5 ≤ m ∧ Nonempty (Q ≃* alternatingGroup (Fin m))) ∨
    -- Family 2: One of the 26 sporadic simple groups with ATLAS order & max centralizer order
    (∃ s : SporadicGroup,
      Fintype.card Q = sporadicOrder s ∧
      ∀ y : Q, y ≠ 1 → Nat.card (Subgroup.centralizer ({y} : Set Q)) ≤ sporadicMaxCent s) ∨
    -- Family 3a: Linear `PSL_m(q)` (`m = 2` has abelian/dihedral centralizers; `m ≥ 3`)
    (∀ y : Q, y ≠ 1 → IsAbelianOrDihedral (Subgroup.centralizer ({y} : Set Q))) ∨
    (∃ m q : ℕ, 3 ≤ m ∧ 2 ≤ q ∧ Fintype.card Q = pslOrder m q ∧
      ∀ (y : Q) (T : Type) [Group T] [Fintype T], y ≠ 1 →
        IsSimpleGroup T → ¬ IsAbelianGroup T →
        IsSection T (Subgroup.centralizer ({y} : Set Q)) →
        (q = 2 ∧ Fintype.card T < pslOrder (m - 1) 2) ∨
        (3 ≤ q ∧ Fintype.card T ≤ pslOrder (m - 1) q)) ∨
    -- Family 3b: Unitary `PSU_m(q)` (`m ≥ 3`, `(m, q) ≠ (3, 2)`)
    (∃ m q : ℕ, 3 ≤ m ∧ 2 ≤ q ∧ ¬ (m = 3 ∧ q = 2) ∧ Fintype.card Q = psuOrder m q ∧
      ∀ (y : Q) (T : Type) [Group T] [Fintype T], y ≠ 1 →
        IsSimpleGroup T → ¬ IsAbelianGroup T →
        IsSection T (Subgroup.centralizer ({y} : Set Q)) →
        (q = 2 ∧ ¬ (3 ∣ m) ∧ Fintype.card T < 2 ^ ((m - 1) ^ 2 - 1)) ∨
        (q = 2 ∧ 3 ∣ m ∧ 6 ≤ m ∧ Fintype.card T < pslOrder (m - 1) 2) ∨
        (3 ≤ q ∧ Fintype.card T ≤ psuOrder (m - 1) q ∧
          (Fintype.card Q ≤ pslOrder 5 2 → Fintype.card T ≤ 6048))) ∨
    -- Family 3c: Symplectic `PSp_{2m}(q)` (`m ≥ 2`, `(m, q) ≠ (2, 2)`)
    (∃ m q : ℕ, 2 ≤ m ∧ 2 ≤ q ∧ ¬ (m = 2 ∧ q = 2) ∧ Fintype.card Q = pspOrder m q ∧
      ∀ (y : Q) (T : Type) [Group T] [Fintype T], y ≠ 1 →
        IsSimpleGroup T → ¬ IsAbelianGroup T →
        IsSection T (Subgroup.centralizer ({y} : Set Q)) →
        (m = 2 ∧ Fintype.card T < q ^ 3) ∨
        (m = 3 ∧ q = 2 ∧ Fintype.card T ≤ 360) ∨
        (3 ≤ m ∧ ¬ (m = 3 ∧ q = 2) ∧ Fintype.card T ≤ pspOrder (m - 1) q)) ∨
    -- Family 3d: Odd orthogonal `PΩ_{2m+1}(q)` (`m ≥ 3`, `q ≥ 3` odd) with codim-1 reflection case
    (∃ m q : ℕ, 3 ≤ m ∧ 3 ≤ q ∧ Odd q ∧ Fintype.card Q = pomegaOddOrder m q ∧
      (m = 3 → ∀ (y : Q) (T : Type) [Group T] [Fintype T], y ≠ 1 →
        IsSimpleGroup T → ¬ IsAbelianGroup T →
        IsSection T (Subgroup.centralizer ({y} : Set Q)) →
        (q = 3 ∧ Fintype.card T ≤ 6065280) ∨ (5 ≤ q ∧ Fintype.card T < q ^ 15)) ∧
      (4 ≤ m → ∀ (x1 : Q), x1 ≠ 1 →
        (∃ (F : Type) (_ : Field F), (2 : F) ≠ 0 ∧
          ∃ ρ : Q →* Matrix.GeneralLinearGroup (Fin (2 * m + 1)) F,
            ρ x1 * ρ x1 = 1 ∧
            Module.finrank F (LinearMap.ker (Matrix.toLin' ((ρ x1).1 - 1))) = 1) ∨
        (∀ (T : Type) [Group T] [Fintype T],
          IsSimpleGroup T → ¬ IsAbelianGroup T →
          IsSection T (Subgroup.centralizer ({x1} : Set Q)) →
          Fintype.card T ≤ pspOrder (m - 1) q))) ∨
    -- Family 3e: Even orthogonal `PΩ_{2m}^ε(q)` (`m ≥ 4`, `q ≥ 2`)
    (∃ (eps : Bool) (m q : ℕ), 4 ≤ m ∧ 2 ≤ q ∧ Fintype.card Q = pomegaEvenOrder eps m q ∧
      ∀ (y : Q) (T : Type) [Group T] [Fintype T], y ≠ 1 →
        IsSimpleGroup T → ¬ IsAbelianGroup T →
        IsSection T (Subgroup.centralizer ({y} : Set Q)) →
        Fintype.card T ≤ max (pomegaEvenOrder true (m - 1) q) (pomegaEvenOrder false (m - 1) q)) ∨
    -- Family 4: The 10 exceptional families of Lie type (Suzuki / Carter / Liebeck–Seitz bounds)
    (∃ (fam : ExceptionalFamily) (q : ℕ),
      -- Soluble centralizers (`^2B_2(q)`, `^2F_4(2)'`)
      (∀ (y : Q) (T : Type) [Group T] [Fintype T], y ≠ 1 →
        IsSimpleGroup T → ¬ IsAbelianGroup T →
        ¬ IsSection T (Subgroup.centralizer ({y} : Set Q))) ∨
      -- Small-field `G_2(3)` (`|Q| = 4245696`, `|T| ≤ 6048`)
      (fam = .G2 ∧ q = 3 ∧ Fintype.card Q = 4245696 ∧
        ∀ (y : Q) (T : Type) [Group T] [Fintype T], y ≠ 1 →
          IsSimpleGroup T → ¬ IsAbelianGroup T →
          IsSection T (Subgroup.centralizer ({y} : Set Q)) → Fintype.card T ≤ 6048) ∨
      -- Generic Lie-type order & centralizer exponent bounds `c1 * q^D < |Q|` and `|T| < q^{D_max}`
      (let p := exceptionalParams fam;
        p.2.2.2 ≤ q ∧ p.2.1 > 0 ∧
        p.2.2.1 * q ^ p.1 < 100 * Fintype.card Q ∧
        ∀ (y : Q) (T : Type) [Group T] [Fintype T], y ≠ 1 →
          IsSimpleGroup T → ¬ IsAbelianGroup T →
          IsSection T (Subgroup.centralizer ({y} : Set Q)) →
          Fintype.card T < q ^ p.2.1))

/-- **External Input (Refereed): Bass–Milnor–Serre (1967, Cor. 4.3)** — Congruence Subgroup
Property for `SL_g(ℤ)` (`g ≥ 3`): every finite non-abelian simple quotient of `SL_g(ℤ)` factors
uniquely through `SL_g(ℤ) ↠ PSL_g(𝔽_p)` for some prime `p`. -/
def BMS1967Input : Prop :=
  ∀ (g : ℕ), 3 ≤ g →
  ∀ (Q : Type) [Group Q] [Fintype Q] [IsSimpleGroup Q], ¬ IsAbelianGroup Q →
  ∀ (φ : Matrix.SpecialLinearGroup (Fin g) ℤ →* Q), Function.Surjective φ →
    ∃ (p : ℕ) (_ : Nat.Prime p) (e : Q ≃* PSL g (ZMod p)),
      ∀ A, e (φ A) = slReductionPSL g p A

/-- **External Input (Refereed): GLS3 Table 5.6.1** — Exact maximum `p`-ranks of the ten sporadic
simple groups excluded in Theorem 1.6(3). -/
def SporadicPRankBound (s : SporadicGroup) : ℕ :=
  match s with
  | .M11 => 2
  | .M12 | .J1 => 3
  | .M22 | .J2 | .J3 | .M23 | .HS | .McL => 4
  | .M24 => 6
  | _ => 100

/-- **External Input (Refereed): Malle–Saxl–Weigel (1994), Liebeck–Shalev (1996), Woldar (1989)**
— non-`(2,3)`-generation of `PSp_4(3), PSU_3(3), M_11, PSp_4(2^k)` (`k ≥ 2`). -/
def Non23Generated (Q : Type) [Group Q] : Prop :=
  ∀ x y : Q, x ^ 2 = 1 → y ^ 3 = 1 → Subgroup.closure ({x, y} : Set Q) ≠ ⊤

/-- **External Input (Refereed): BHMV (1995) + Vinberg (1971) + Weisfeiler (1984) + Chebotarev**
for the general-genus (`g ≥ 3`) Fibonacci TQFT quotients of Theorem 1.5(1) / Theorem 6.1 and
extended duality of Proposition 6.3. The combinatorial/algebraic steps (Verlinde dimension,
non-self-duality `4 D_{g-1} - D_g - 1 > 0`, caterpillar connectivity, tensor-simplicity `m = 1`,
trace field `φ ∈ K_0`, infinite order of `A|_P B|_P⁻¹`) are proved unconditionally in Lean. -/
structure TQFTGeneralInput (T : HandlebodyTower) : Prop where
  inf_quotients : ∀ g (hg : 3 ≤ g),
    let H := T.datum g hg false
    ∀ B : ℕ, ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (_ : IsSimpleGroup Q)
      (φ : H.ModPlus →* Q) (τ : MulAut Q),
      B < Fintype.card Q ∧
      ¬ IsAbelianGroup Q ∧
      Function.Surjective φ ∧
      (∃ t ∈ H.Tw, φ t ≠ 1) ∧
      (∀ q : Q, ∃ t ∈ H.Tw, φ t = q) ∧
      τ * τ = 1 ∧ IsOuterAut τ ∧
      ∀ x : H.ModPlus, φ (H.reflAction (Multiplicative.ofAdd 1) x) = τ (φ x)

end Handlebody081

end
