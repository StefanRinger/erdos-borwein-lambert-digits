import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ResonanceWindowTransferCoupling
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairResidues
import LambertDigits.NumberFields.Binary.Law.ResonanceEmptyArithmetic

/-! # Complete actual source lists with simultaneous residue classes

Source q is counted by its actual height r*q-E(q) and q mod L.
This is an exact finite identity for the entire joint field.
-/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def fullHeightPath (r C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (i : Fin (k C Y)) : Finset (Fin (cellCount r C Y η)) :=
  PureLists.list r t (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
    (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val
    (fun a v => d.exponent ((n + v) / a)) (fun _ => True) i.val 0

def fullPath (r C : ℕ) (Y η : ℝ)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) :
    Finset (Fin (cellCount r C Y η * G)) :=
  marksListLift (label s i) (fullHeightPath d r C Y η s n i)

theorem keptPath_eq_ite (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) :
    keptPath d r C Y η good label s n i =
      if retained Y good s i.val then fullPath d r C Y η label s n i else ∅ := by
  by_cases hi : retained Y good s i.val
  · simp only [keptPath, fullPath, arithmeticList, fullHeightPath, PureLists.list,
      LambertDigits.Certificates.PureDirectLists.list, LambertDigits.Certificates.PureDirectLists.rawList, if_pos hi, if_true]
  · simp only [keptPath, arithmeticList, PureLists.list,
      LambertDigits.Certificates.PureDirectLists.list, LambertDigits.Certificates.PureDirectLists.rawList, if_neg hi,
      encode_list_empty, marks_list_lift_empty]

theorem keptPath_subset_fullPath (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) :
    keptPath d r C Y η good label s n i ⊆ fullPath d r C Y η label s n i := by
  rw [keptPath_eq_ite]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

theorem fullPath_card_le (r C : ℕ) (Y η : ℝ)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) :
    (fullPath d r C Y η label s n i).card ≤
      (shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val).card := by
  unfold fullPath fullHeightPath PureLists.list
  rw [card_marks_list_lift, LambertDigits.Certificates.PureDirectLists.card_list]
  exact (LambertDigits.Certificates.PureDirectLists.card_rawList_le _ _ _ _ _ _ _ _ _ _ _).trans_eq
    (by simp only [listsMultiplicity, if_true])

theorem fullPath_difference_le (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) :
    (fullPath d r C Y η label s n i \ keptPath d r C Y η good label s n i).card ≤
      if retained Y good s i.val then 0 else
        (shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val).card := by
  rw [keptPath_eq_ite]
  split_ifs
  · simp
  · simpa only [sdiff_empty] using fullPath_card_le d r C Y η label s n i

theorem fullHeightPath_mem_iff (r C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (hn : n % Q Y = s.val) (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (i : Fin (k C Y)) (b : Fin (cellCount r C Y η)) :
    b ∈ fullHeightPath d r C Y η s n i ↔
      ∃ j, 1 ≤ j ∧ j ≤ LambertDigits.Additive.Model.TameParameters.LPrime C Y ∧
        sourceShift (physicalCell r C Y η b).1 s.val j = i.val ∧
        physicalHeight d r (coverIndex (physicalCell r C Y η b).1 n + j) =
          (r : ℤ) * coverIndex (physicalCell r C Y η b).1 n +
            (physicalCell r C Y η b).2 := by
  let az := physicalCell r C Y η b
  have hc := ((cellsEncoding (words Y η)
    (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y)).symm b).property
  have ha : az.1 ∈ words Y η := (mem_product.mp hc).1
  have hz := mem_Ioc.mp (mem_product.mp hc).2
  rw [fullHeightPath, PureLists.list, LambertDigits.Certificates.PureDirectLists.list, mem_encode_list_iff]
  change az ∈ PureLists.rawList r t _ _ _ _ _ _ _ _ _ ↔ _
  rw [PureLists.mem_rawList_iff]
  constructor
  · rintro ⟨_, _, _, _, j, hj0, hj1, hji, hland⟩
    have hquot := PartiallyActiveEmptyField.source_quotient Y s hn
      (dilations_pos ha) (hdQ _ ha) hji
    change az.2 + t * 0 + d.exponent ((n + i.val) / az.1) = r * j at hland
    simp only [mul_zero, add_zero, hquot] at hland
    refine ⟨j, hj0, hj1, hji, ?_⟩
    have hi : (az.2 : ℤ) + d.exponent (coverIndex az.1 n + j) = (r : ℤ) * j := by
      exact_mod_cast hland
    unfold physicalHeight
    push_cast
    nlinarith
  · rintro ⟨j, hj0, hj1, hji, hland⟩
    refine ⟨trivial, ha, hz.1, hz.2, j, hj0, hj1, hji, ?_⟩
    have hquot := PartiallyActiveEmptyField.source_quotient Y s hn
      (dilations_pos ha) (hdQ _ ha) hji
    change az.2 + t * 0 + d.exponent ((n + i.val) / az.1) = r * j
    simp only [mul_zero, add_zero, hquot]
    have hi : (az.2 : ℤ) + d.exponent (coverIndex az.1 n + j) = (r : ℤ) * j := by
      unfold physicalHeight at hland
      push_cast at hland
      nlinarith
    exact_mod_cast hi

theorem full_path_residue_classes_mem_iff (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y)
    (i : Fin (k C Y)) (b : Fin (cellCount r C Y η)) (ξ : Fin L) :
    finProdFinEquiv (b, ξ) ∈ fullPath d r C Y η
        (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) s n i ↔
      ∃ j, 1 ≤ j ∧ j ≤ LambertDigits.Additive.Model.TameParameters.LPrime C Y ∧
        sourceShift (physicalCell r C Y η b).1 s.val j = i.val ∧
        physicalHeight d r (coverIndex (physicalCell r C Y η b).1 n + j) =
          (r : ℤ) * coverIndex (physicalCell r C Y η b).1 n +
            (physicalCell r C Y η b).2 ∧
        (coverIndex (physicalCell r C Y η b).1 n + j) % L = ξ.val := by
  have ha : (physicalCell r C Y η b).1 ∈ words Y η :=
    (mem_product.mp ((cellsEncoding (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y)).symm b).property).1
  rw [fullPath, PairTransfer.mem_marked_cell, fullHeightPath_mem_iff d r C Y η s n hn hdQ]
  have hl := PartiallyActiveMarkField.residue_classes_label_original r C L hL Y η s n hn hdQL i b
  constructor
  · rintro ⟨⟨j, hj0, hj1, hji, hh⟩, he⟩
    refine ⟨j, hj0, hj1, hji, hh, ?_⟩
    have he' := congrArg Fin.val he
    rw [hl, PartiallyActiveEmptyField.source_quotient Y s hn
      (dilations_pos ha) (hdQ _ ha) hji] at he'
    exact he'
  · rintro ⟨j, hj0, hj1, hji, hh, hξ⟩
    refine ⟨⟨j, hj0, hj1, hji, hh⟩, ?_⟩
    apply Fin.ext
    rw [hl, PartiallyActiveEmptyField.source_quotient Y s hn
      (dilations_pos ha) (hdQ _ ha) hji]
    exact hξ

def innerCount (r L m len : ℕ) (z : ℤ) (ξ : Fin L) : ℕ :=
  ((Ioc m (m + len)).filter (fun q =>
    physicalHeight d r q = (r : ℤ) * m + z ∧ q % L = ξ.val)).card

/-- Every source of the full interval is restored with its original residue. -/
theorem full_path_hits_eq_inner_count (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y)
    (b : Fin (cellCount r C Y η)) (ξ : Fin L) :
    ReadField.hits (fullPath d r C Y η
      (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) s n)
      (finProdFinEquiv (b, ξ)) =
    innerCount d r L (coverIndex (physicalCell r C Y η b).1 n)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (physicalCell r C Y η b).2 ξ := by
  let az := physicalCell r C Y η b
  let m := coverIndex az.1 n
  let T := (Ioc m (m + LambertDigits.Additive.Model.TameParameters.LPrime C Y)).filter
    (fun q => physicalHeight d r q = (r : ℤ) * m + az.2 ∧ q % L = ξ.val)
  have ha : az.1 ∈ words Y η :=
    (mem_product.mp ((cellsEncoding (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y)).symm b).property).1
  have hi (q : ℕ) (hq : q ∈ T) : sourceShift az.1 s.val (q - m) < k C Y := by
    have hq' := mem_Ioc.mp (mem_filter.mp hq).1
    exact (source_shift_lt (dilations_pos ha) (dilations_le ha)
      (by omega : q - m ≤ LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val).trans_le (Nat.le_succ _)
  change (univ.filter fun i => finProdFinEquiv (b, ξ) ∈ fullPath d r C Y η
    (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) s n i).card = T.card
  symm
  apply card_bij (fun q hq => (⟨sourceShift az.1 s.val (q - m), hi q hq⟩ : Fin (k C Y)))
  · intro q hq
    obtain ⟨hqI, hh, hξ⟩ := mem_filter.mp hq
    have hq' := mem_Ioc.mp hqI
    apply mem_filter.mpr
    refine ⟨mem_univ _, (full_path_residue_classes_mem_iff d r C L hL Y η s n hn hdQ hdQL _ b ξ).mpr ?_⟩
    refine ⟨q - m, by omega, by omega, rfl, ?_, ?_⟩
    · change physicalHeight d r (m + (q - m)) = (r : ℤ) * m + az.2
      simpa only [Nat.add_sub_of_le hq'.1.le] using hh
    · change (m + (q - m)) % L = ξ.val
      simpa only [Nat.add_sub_of_le hq'.1.le] using hξ
  · intro q hq q' hq' he
    have he' := source_shift_injective (dilations_pos ha) s.val (congrArg Fin.val he)
    have hq0 := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have hq0' := (mem_Ioc.mp (mem_filter.mp hq').1).1
    omega
  · intro i hi'
    obtain ⟨j, hj0, hj1, hji, hh, hξ⟩ :=
      (full_path_residue_classes_mem_iff d r C L hL Y η s n hn hdQ hdQL i b ξ).mp
        (mem_filter.mp hi').2
    refine ⟨m + j, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hh, hξ⟩, ?_⟩
    apply Fin.ext
    simpa only [Nat.add_sub_cancel_left] using hji

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
