import LambertDigits.Binary.ProxyMarkLoss
import LambertDigits.Poisson.Hits.CouplingMinus

/-!
# Exact arithmetic restoration of scaled proxy lists and finite marks

The arithmetic height is the literal integer n-q*omega(n). The finite
source label is fixed by the original initial class. Its identification
with the actual source is proved from the existing periodic restoration
lemma, before any characteristic function is averaged.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyArithmetic
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open FiniteEncoding ProxyMarkTargets ProxyMarkLoss
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

def arithHeightList (q : ℕ) (Y η : ℝ) (keep : ℕ → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k Y)) : Finset (Fin (J Y η)) :=
  ProxyLists.list q (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
    (fun v u => omega (coverIndex v n + positionsIndex v s.val u)) keep i.val 0

def arithList (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k Y)) : Finset (Fin (J Y η * size (q := q) d sites k₀)) :=
  marksListLift (sourceLabel d sites k₀ hq Y η s i)
    (arithHeightList q Y η (retained Y good s) s n i)

def fullArithList (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) :
    Finset (Fin (J Y η * size (q := q) d sites k₀)) :=
  marksListLift (sourceLabel d sites k₀ hq Y η s i)
    (arithHeightList q Y η (fun _ => True) s n i)

theorem arithHeightList_mem_iff (Y η : ℝ) (keep : ℕ → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k Y)) (v : Fin (J Y η)) :
    v ∈ arithHeightList q Y η keep s n i ↔
      keep i.val ∧ ∃ j, 1 ≤ j ∧ j ≤ LPrime Y ∧
        sourceShift (heightCell Y η v).1 s.val j = i.val ∧
        proxyHeight 1 q (coverIndex (heightCell Y η v).1 n + j) =
          (coverIndex (heightCell Y η v).1 n : ℤ) + (heightCell Y η v).2 := by
  let c := heightCell Y η v
  have hc := ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm v).property
  have hd : c.1 ∈ words Y η := (mem_product.mp hc).1
  have hx : x0 Y < c.2 ∧ c.2 ≤ ell Y := mem_Ioc.mp (mem_product.mp hc).2
  rw [arithHeightList, ProxyLists.list, minusTargetList, mem_encode_list_iff]
  change c ∈ ProxyLists.rawList q _ _ _ _ _ _ _ _ _ ↔ _
  rw [ProxyLists.mem_rawList_iff]
  constructor
  · rintro ⟨hkeep, _, _, _, j, hj1, hjL, hj, he⟩
    rw [positions_index_eq (dilations_pos hd) hj, zero_add] at he
    refine ⟨hkeep, j, hj1, hjL, hj, ?_⟩
    have heZ : (c.2 : ℤ) + (q : ℤ) * omega (coverIndex c.1 n + j) = j := by exact_mod_cast he
    unfold proxyHeight
    rw [Nat.div_one]
    push_cast
    change (coverIndex c.1 n : ℤ) + (j : ℤ) -
      (q : ℤ) * (omega (coverIndex c.1 n + j) : ℤ) =
      (coverIndex c.1 n : ℤ) + (c.2 : ℤ)
    omega
  · rintro ⟨hkeep, j, hj1, hjL, hj, he⟩
    refine ⟨hkeep, hd, hx.1, hx.2, j, hj1, hjL, hj, ?_⟩
    rw [positions_index_eq (dilations_pos hd) hj, zero_add]
    unfold proxyHeight at he
    rw [Nat.div_one] at he
    push_cast at he
    change (coverIndex c.1 n : ℤ) + (j : ℤ) -
      (q : ℤ) * (omega (coverIndex c.1 n + j) : ℤ) =
      (coverIndex c.1 n : ℤ) + (c.2 : ℤ) at he
    have heZ : (c.2 : ℤ) + (q : ℤ) * omega (coverIndex c.1 n + j) = j := by omega
    exact_mod_cast heZ

theorem source_label_restored (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) (v : Fin (J Y η))
    (j : ℕ) (hj : 1 ≤ j)
    (hindex : sourceShift (heightCell Y η v).1 s.val j = i.val)
    (hdQ : (heightCell Y η v).1 ∣ Q Y)
    (hperiod : finiteLabelPeriod sites k₀ q ∣ Q Y / (heightCell Y η v).1)
    (hn : n % Q Y = s.val) :
    (Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm
      (sourceLabel d sites k₀ hq Y η s i v) =
      finiteProxySourceLabel d sites k₀ hq (coverIndex (heightCell Y η v).1 n + j) := by
  have hd : (heightCell Y η v).1 ∈ words Y η :=
    (mem_product.mp ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm v).property).1
  have hnmod : Nat.ModEq (Q Y) n s.val := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt] using hn
  simp only [sourceLabel, Equiv.symm_apply_apply]
  rw [positions_index_eq (dilations_pos hd) hindex]
  rw [← periodicLabel_source d sites k₀ hq hprime (by omega :
    0 < coverIndex (heightCell Y η v).1 n + j)]
  exact (periodicLabel_source_restoration (dilations_pos hd) hdQ hperiod hnmod
    (periodicLabel d sites k₀ hq) (periodicLabel_periodic d sites k₀ hq) j).symm

/-- Exact decoding of a marked membership. -/
theorem marked_membership_iff {Γ : Type*} [Fintype Γ] {J : ℕ}
    (label : Fin J → Fin (Fintype.card Γ)) (z : Finset (Fin J))
    (v : Fin (J * Fintype.card Γ)) :
    v ∈ marksListLift label z ↔ marksCellProjection v ∈ z ∧
      (Fintype.equivFin Γ).symm (label (marksCellProjection v)) =
        (Fintype.equivFin Γ).symm (finProdFinEquiv.symm v).2 := by
  constructor
  · intro hv
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    simp only [marksCellLift, marksCellProjection, Equiv.symm_apply_apply]
    exact ⟨hb, trivial⟩
  · rintro ⟨hb, hlabel⟩
    refine mem_image.mpr ⟨marksCellProjection v, hb, ?_⟩
    apply finProdFinEquiv.symm.injective
    simp only [marksCellLift, Equiv.symm_apply_apply]
    exact Prod.ext rfl ((Fintype.equivFin Γ).symm.injective hlabel)

/-- Literal source-count description of every fully restored marked cell. -/
theorem fullArithList_mem_iff (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, finiteLabelPeriod sites k₀ q ∣ Q Y / v)
    (i : Fin (k Y)) (v : Fin (J Y η * size (q := q) d sites k₀)) :
    v ∈ fullArithList d sites k₀ hq Y η s n i ↔
      ∃ j, 1 ≤ j ∧ j ≤ LPrime Y ∧
        sourceShift (heightCell Y η (marksCellProjection v)).1 s.val j = i.val ∧
        proxyHeight 1 q (coverIndex (heightCell Y η (marksCellProjection v)).1 n + j) =
          (coverIndex (heightCell Y η (marksCellProjection v)).1 n : ℤ) +
            (heightCell Y η (marksCellProjection v)).2 ∧
        finiteProxySourceLabel d sites k₀ hq
          (coverIndex (heightCell Y η (marksCellProjection v)).1 n + j) =
          cellLabel d sites k₀ v := by
  let b := marksCellProjection v
  have hd : (heightCell Y η b).1 ∈ words Y η :=
    (mem_product.mp ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm b).property).1
  rw [fullArithList, marked_membership_iff, arithHeightList_mem_iff]
  constructor
  · rintro ⟨⟨_, j, hj1, hjL, hj, hh⟩, hlabel⟩
    refine ⟨j, hj1, hjL, hj, hh, ?_⟩
    rw [← source_label_restored d sites k₀ hq hprime Y η s n i b j hj1 hj
      (hdQ _ hd) (hperiod _ hd) hn]
    exact hlabel
  · rintro ⟨j, hj1, hjL, hj, hh, hlabel⟩
    refine ⟨⟨trivial, j, hj1, hjL, hj, hh⟩, ?_⟩
    rw [source_label_restored d sites k₀ hq hprime Y η s n i b j hj1 hj
      (hdQ _ hd) (hperiod _ hd) hn]
    exact hlabel

/-- A finite source-interval count with the actual arithmetic label. -/
def innerCount (q : ℕ) (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
    (hq : 0 < q) (m L : ℕ) (x : ℤ) (γ : FiniteProxyLabel d sites k₀ q) : ℕ :=
  ((Ioc m (m + L)).filter (fun n => proxyHeight 1 q n = (m : ℤ) + x ∧
    finiteProxySourceLabel d sites k₀ hq n = γ)).card

/-- Offset/source bijection; no source is discarded from the finite interval. -/
theorem fullArithList_hit_eq_innerCount (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, finiteLabelPeriod sites k₀ q ∣ Q Y / v)
    (v : Fin (J Y η * size (q := q) d sites k₀)) :
    ReadField.hits (fullArithList d sites k₀ hq Y η s n) v =
      innerCount q d sites k₀ hq
        (coverIndex (heightCell Y η (marksCellProjection v)).1 n) (LPrime Y)
        (heightCell Y η (marksCellProjection v)).2 (cellLabel d sites k₀ v) := by
  let c := heightCell Y η (marksCellProjection v)
  let m := coverIndex c.1 n
  let γ := cellLabel d sites k₀ v
  let T := (Ioc m (m + LPrime Y)).filter (fun u =>
    proxyHeight 1 q u = (m : ℤ) + c.2 ∧ finiteProxySourceLabel d sites k₀ hq u = γ)
  have hd : c.1 ∈ words Y η :=
    (mem_product.mp ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm
      (marksCellProjection v)).property).1
  have hi (u : ℕ) (hu : u ∈ T) : sourceShift c.1 s.val (u-m) < k Y := by
    have hu' := mem_Ioc.mp (mem_filter.mp hu).1
    exact (source_shift_lt (dilations_pos hd) (dilations_le hd)
      (by omega : u-m ≤ LPrime Y) s.val).trans_le (Nat.le_succ _)
  change (univ.filter fun i => v ∈ fullArithList d sites k₀ hq Y η s n i).card = T.card
  symm
  apply card_bij (fun u hu => (⟨sourceShift c.1 s.val (u-m), hi u hu⟩ : Fin (k Y)))
  · intro u hu
    obtain ⟨huI, hheight, hlabel⟩ := mem_filter.mp hu
    have hu' := mem_Ioc.mp huI
    apply mem_filter.mpr
    refine ⟨mem_univ _, (fullArithList_mem_iff d sites k₀ hq hprime Y η s n hn hdQ hperiod _ v).mpr ?_⟩
    refine ⟨u-m, by omega, by omega, rfl, ?_, ?_⟩
    · change proxyHeight 1 q (m + (u-m)) = (m : ℤ) + (c.2 : ℤ)
      simpa only [Nat.add_sub_of_le hu'.1.le] using hheight
    · change finiteProxySourceLabel d sites k₀ hq (m + (u-m)) = γ
      simpa only [Nat.add_sub_of_le hu'.1.le] using hlabel
  · intro u hu u' hu' he
    have hi' := source_shift_injective (dilations_pos hd) s.val (congrArg Fin.val he)
    have hu0 := (mem_Ioc.mp (mem_filter.mp hu).1).1
    have hu0' := (mem_Ioc.mp (mem_filter.mp hu').1).1
    omega
  · intro i hi'
    obtain ⟨j, hj1, hjL, hj, hheight, hlabel⟩ :=
      (fullArithList_mem_iff d sites k₀ hq hprime Y η s n hn hdQ hperiod i v).mp (mem_filter.mp hi').2
    refine ⟨m+j, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hheight, hlabel⟩
    · apply Fin.ext
      simpa only [Nat.add_sub_cancel_left] using hj

theorem arithList_eq_ite (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k Y)) :
    arithList d sites k₀ hq Y η good s n i =
      if retained Y good s i.val then fullArithList d sites k₀ hq Y η s n i else ∅ := by
  by_cases hi : retained Y good s i.val
  · simp only [arithList, fullArithList, arithHeightList, ProxyLists.list,
      minusTargetList, rawMinusTargetList, if_pos hi, if_true]
  · simp only [arithList, arithHeightList, ProxyLists.list, minusTargetList,
      rawMinusTargetList, if_neg hi, encode_list_empty, marks_list_lift_empty]

theorem arithList_subset_full (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k Y)) :
    arithList d sites k₀ hq Y η good s n i ⊆ fullArithList d sites k₀ hq Y η s n i := by
  rw [arithList_eq_ite]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

theorem fullArithList_card_le (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) :
    (fullArithList d sites k₀ hq Y η s n i).card ≤
      (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card := by
  unfold fullArithList arithHeightList
  rw [card_marks_list_lift]
  exact (ProxyLists.card_list_le _ _ _ _ _ _ _ _ _ _).trans_eq
    (by simp only [listsMultiplicity, if_true])

theorem arithList_difference_le (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k Y)) :
    (fullArithList d sites k₀ hq Y η s n i \ arithList d sites k₀ hq Y η good s n i).card ≤
      if retained Y good s i.val then 0
        else (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card := by
  rw [arithList_eq_ite]
  by_cases hi : retained Y good s i.val
  · simp [hi]
  · simp only [if_neg hi, sdiff_empty]
    exact fullArithList_card_le d sites k₀ hq Y η s n i

theorem sourceList_unread (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (i : Fin (k Y)) (hi : ¬read Y η good s i.val) (y : ℕ) :
    ProxyModel.sourceList q Y η good s i y = ∅ := by
  unfold ProxyModel.sourceList ProxyLists.list minusTargetList
  by_cases hb : retained Y good s i.val
  · have he : shiftIncidences (words Y η) (LPrime Y) s.val i.val = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun h => hi ⟨hb, h⟩)
    simp only [rawMinusTargetList, if_pos hb, he, image_empty, filter_empty, encode_list_empty]
  · simp only [rawMinusTargetList, if_neg hb, encode_list_empty]

theorem sourceList_masked_rest (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (i : Fin (k Y)) (n z : ℕ) :
    ProxyModel.sourceList q Y η good s i (z + remainderPath Y η good s n i) =
    ProxyModel.sourceList q Y η good s i (z + remainderCount Y n i.val) := by
  by_cases hi : read Y η good s i.val
  · simp only [remainderPath, if_pos hi]
  · rw [sourceList_unread Y η good s i hi, sourceList_unread Y η good s i hi]

theorem arithHeightList_eq_sourceList (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hdP : ∀ v ∈ words Y η, v ≤ P Y)
    (hcover : ∀ v ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / v)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ u ∈ candidates Y, ((n + u).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y) (i : Fin (k Y)) :
    arithHeightList q Y η (retained Y good s) s n i =
    ProxyModel.sourceList q Y η good s i (meanCount Y n i.val + remainderCount Y n i.val) := by
  unfold arithHeightList ProxyModel.sourceList ProxyLists.list minusTargetList
  congr 1
  unfold rawMinusTargetList
  by_cases hi : retained Y good s i.val
  · simp only [if_pos hi]
    congr 1
    apply image_congr
    intro dj hdj
    rcases mem_filter.mp hdj with ⟨hdj, ht⟩
    rcases mem_product.mp hdj with ⟨hd, hj⟩
    have hw := omega_of_source Y s n dj.1 dj.2 i.val hn
      (dilations_pos hd) (mem_Icc.mp hj).1 ht (hdQ _ hd) (hdP _ hd)
      (hcover _ hd) hPU (hrest i.val (mem_range.mpr i.isLt))
    apply Prod.ext
    · rfl
    · dsimp only
      rw [positions_index_eq (dilations_pos hd) ht, hw]
      congr 1
      ring
  · simp only [if_neg hi]

theorem modelList_eq_arithList (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s) (nz : ℕ × (Offset Y → ℕ))
    (hnz : K.law.mass nz ≠ 0)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hdP : ∀ v ∈ words Y η, v ≤ P Y)
    (hcover : ∀ v ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / v)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ u ∈ candidates Y, ((nz.1 + u).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hmodel : ∀ u : Offset Y, meanCount Y nz.1 u.val = nz.2 u) (i : Fin (k Y)) :
    modelPath d sites k₀ hq Y η good s nz i = arithList d sites k₀ hq Y η good s nz.1 i := by
  have hn : nz.1 % Q Y = s.val :=
    (mem_filter.mp (model_coupling_on_class Y s K nz hnz)).2
  unfold modelPath marked ProxyMarkField.markedList arithList
  congr 1
  rw [sourceList_masked_rest]
  have hz : poissonPathEquiv Y nz.2 i = meanCount Y nz.1 i.val :=
    (hmodel ((offsetEquivFin Y).symm i)).symm
  rw [hz]
  exact (arithHeightList_eq_sourceList Y η good s nz.1 hn hdQ hdP hcover hPU hrest i).symm

/-- The same global coupling error works for every bounded finite-mark test. -/
theorem model_coupling_test (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hdP : ∀ v ∈ words Y η, v ≤ P Y)
    (hcover : ∀ v ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / v)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (test : (Fin (k Y) → Finset (Fin (J Y η * size (q := q) d sites k₀))) → ℂ)
    (htest : ∀ v, ‖test v‖ ≤ 1) :
    ‖meanC K.law (fun nz => test (modelPath d sites k₀ hq Y η good s nz)) -
      ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) * test (arithList d sites k₀ hq Y η good s n)‖ ≤
      2 * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
  have hh := mean_c_global_error K.law
    (fun nz => test (modelPath d sites k₀ hq Y η good s nz))
    (fun nz => test (arithList d sites k₀ hq Y η good s nz.1))
    (fun nz => modelError Y nz ∨ remainderCapping Y nz.1) 1
    (fun _ => htest _) (fun _ => htest _) (fun nz hnz hgood => by
      have hrest : ∀ u ∈ candidates Y, ((nz.1 + u).primeFactors.filter
          (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y := by
        intro u hu
        by_contra h
        exact hgood (Or.inr ⟨u, hu, Nat.lt_of_not_ge h⟩)
      have hmodel : ∀ u : Offset Y, meanCount Y nz.1 u.val = nz.2 u := by
        intro u
        by_contra h
        exact hgood (Or.inl ⟨u, h⟩)
      congr 1
      funext i
      exact modelList_eq_arithList d sites k₀ hq Y η good s K nz hnz
        hdQ hdP hcover hPU hrest hmodel i)
  have hu := K.law.event_mass_or_le (modelError Y) (fun nz => remainderCapping Y nz.1)
  have hm : K.law.eventMass (modelError Y) ≤ 4 / lambda Y ^ 4 := by
    convert K.error using 1
    unfold DiscreteDistribution.eventMass modelError
    apply tsum_congr
    intro nz
    split_ifs <;> rfl
  have hc : K.law.eventMass (fun nz => remainderCapping Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n Y s K (fun n => if remainderCapping Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  rw [model_coupling_mean_c_n Y s K
    (fun n => test (arithList d sites k₀ hq Y η good s n)) 1 (fun _ => htest _)] at hh
  rw [hc] at hu
  linarith

#print axioms arithHeightList_mem_iff
#print axioms source_label_restored
#print axioms fullArithList_hit_eq_innerCount
#print axioms modelList_eq_arithList
#print axioms model_coupling_test

end LambertDigits.Binary.ProxyArithmetic
