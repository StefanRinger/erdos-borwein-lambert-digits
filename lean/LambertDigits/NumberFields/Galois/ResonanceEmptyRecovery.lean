import LambertDigits.NumberFields.Galois.ResonanceEmptyArithmetic
import LambertDigits.Additive.Model.TameDeletionCost
import LambertDigits.Additive.Model.TameCouplingMean
import LambertDigits.Additive.Model.TameExceptions

/-! # Finite restoration of the actual support-filtered integer heights

All deletion costs are the existing incidence costs. The exact class
weighting is retained in every comparison.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def innerEmpty (r m L x : ℕ) : Prop :=
  ∀ j ∈ Icc 1 L, d.unitMark (m + j) ≠ 0 → d.height r (m + j) ≠ (m + x : ℕ)

def outerHit (r m L x : ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ d.unitMark q ≠ 0 ∧
    d.height r q = (m + x : ℕ)

def emptyIndicator (r m : ℕ) : ℝ := if d.EmptyHeight r m then 1 else 0

theorem innerEmpty_indicator_le (r m L x : ℕ) :
    (if innerEmpty d r m L x then (1 : ℝ) else 0) ≤
      emptyIndicator d r (m + x) + if outerHit d r m L x then 1 else 0 := by
  by_cases hi : innerEmpty d r m L x
  · by_cases he : d.EmptyHeight r (m + x)
    · simp only [hi, he, emptyIndicator, if_true]
      split_ifs <;> norm_num
    · have ho : outerHit d r m L x := by
        unfold PartiallyActiveData.EmptyHeight at he
        push Not at he
        obtain ⟨q, hq, hu, hl⟩ := he
        refine ⟨q, hq, ?_, hu, hl⟩
        intro hqI
        have hj : q - m ∈ Icc 1 L := mem_Icc.mpr
          ⟨by have := (mem_Ioc.mp hqI).1; omega,
           by have := (mem_Ioc.mp hqI).2; omega⟩
        have hqm := Nat.add_sub_of_le (mem_Ioc.mp hqI).1.le
        apply hi (q - m) hj
        · simpa only [hqm] using hu
        · simpa only [hqm] using hl
      simp [hi, he, ho, emptyIndicator]
  · simp only [hi, if_false]
    unfold emptyIndicator
    split_ifs <;> norm_num

theorem fullArithmeticPath_empty_iff (r C : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (n : ℕ) (a : Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)) :
    a ∈ emptyCells (fullArithmeticPath d r C Y η s n) ↔
      innerEmpty d r (coverIndex (wholeCell C Y η a).1 n)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (wholeCell C Y η a).2 := by
  let az := (cellsEncoding (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (ell Y)).symm a
  have hc := mem_product.mp az.property
  rw [mem_empty_cells]
  change (∀ i : Fin (k C Y), a ∉ fullArithmeticPath d r C Y η s n i) ↔
    innerEmpty d r (coverIndex az.val.1 n) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) az.val.2
  constructor
  · intro hh j hj hu hl
    have ht : sourceShift az.val.1 s.val j < k C Y :=
      (source_shift_lt (dilations_pos hc.1) (dilations_le hc.1)
        (mem_Icc.mp hj).2 s.val).trans_le (Nat.le_succ _)
    let i : Fin (k C Y) := ⟨sourceShift az.val.1 s.val j, ht⟩
    apply hh i
    apply (mem_encode_list_iff _ a).mpr
    exact (mem_rawArithmeticList_iff d).mpr ⟨trivial, hc.1, (mem_Ioc.mp hc.2).1,
      (mem_Ioc.mp hc.2).2, j, (mem_Icc.mp hj).1, (mem_Icc.mp hj).2, rfl, hu, hl⟩
  · intro hh i hi
    obtain ⟨_, _, _, _, j, hj0, hj1, _, hu, hl⟩ :=
      (mem_rawArithmeticList_iff d).mp ((mem_encode_list_iff _ a).mp hi)
    exact hh j (mem_Icc.mpr ⟨hj0, hj1⟩) hu hl

theorem full_arithmetic_path_empty_eq (r C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (fullArithmeticPath d r C Y η s n) =
      (∑ a ∈ cells (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y),
        if innerEmpty d r (coverIndex a.1 n) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) a.2
        then (1 : ℝ) else 0) / LambertDigits.Additive.Model.TameParameters.J C Y η := by
  rw [empty_proportion_eq_sum]
  congr 1
  have hcell (a : Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)) :
      ReadField.hits (fullArithmeticPath d r C Y η s n) a = 0 ↔
        innerEmpty d r (coverIndex (wholeCell C Y η a).1 n)
          (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (wholeCell C Y η a).2 := by
    have hh := fullArithmeticPath_empty_iff d r C Y η s n a
    simpa only [emptyCells, mem_filter, mem_univ, true_and] using hh
  simp_rw [hcell]
  exact sum_cells_encoding (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
    (fun a => if innerEmpty d r (coverIndex a.1 n)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) a.2 then (1 : ℝ) else 0)

theorem arithmeticPath_eq_ite (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) :
    arithmeticPath d r C Y η good s n i =
      if retained Y good s i.val then fullArithmeticPath d r C Y η s n i else ∅ := by
  by_cases hi : retained Y good s i.val <;>
    simp [arithmeticPath, fullArithmeticPath, arithmeticList, rawArithmeticList, hi,
      encode_list_empty]

theorem retained_empty_le_full (r C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (arithmeticPath d r C Y η (goodClass C Y) s n) ≤
      emptyProportion (fullArithmeticPath d r C Y η s n) +
      (if ¬goodClass C Y s then 1 else 0) +
      deletionSum C Y η s / LambertDigits.Additive.Model.TameParameters.J C Y η := by
  by_cases hs : goodClass C Y s
  · simp only [hs, not_true_eq_false, if_false, add_zero]
    have hcard := empty_loss_le_lists_differences
      (arithmeticPath d r C Y η (goodClass C Y) s n)
      (fullArithmeticPath d r C Y η s n)
    have hsum : (∑ i : Fin (k C Y), (fullArithmeticPath d r C Y η s n i \
        arithmeticPath d r C Y η (goodClass C Y) s n i).card) ≤
      ∑ i : Fin (k C Y), if retained Y (goodClass C Y) s i.val then 0 else
        (shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val).card := by
      apply sum_le_sum
      intro i hi
      rw [arithmeticPath_eq_ite]
      by_cases hk : retained Y (goodClass C Y) s i.val
      · simp [hk]
      · simp only [hk, if_false, sdiff_empty]
        exact arithmeticList_card_le d r _ _ _ _ _ _ _ _
    have hreal : ((emptyCells (arithmeticPath d r C Y η (goodClass C Y) s n)).card : ℝ) ≤
        ((emptyCells (fullArithmeticPath d r C Y η s n)).card : ℝ) + deletionSum C Y η s := by
      rw [← deletion_sum_eq_on_good_class C Y η s hs]
      exact_mod_cast hcard.trans (Nat.add_le_add_left hsum _)
    unfold emptyProportion
    rw [← add_div]
    exact div_le_div_of_nonneg_right hreal (Nat.cast_nonneg _)
  · simp only [hs, not_false_eq_true, if_true]
    have hdel := div_nonneg (deletionSum_nonneg C Y η s)
      (Nat.cast_nonneg (LambertDigits.Additive.Model.TameParameters.J C Y η))
    linarith [empty_proportion_nonneg (fullArithmeticPath d r C Y η s n),
      empty_proportion_le_one (arithmeticPath d r C Y η (goodClass C Y) s n)]

theorem empirical_empty_le_retained (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    emptyProportion (empiricalPath d r C Y η (goodClass C Y) s n) ≤
      emptyProportion (arithmeticPath d r C Y η (goodClass C Y) s n) +
      (if remainderCapping C Y n then 1 else 0) + (if squareError C Y n then 1 else 0) := by
  have hb := empty_proportion_le_one (empiricalPath d r C Y η (goodClass C Y) s n)
  have ha := empty_proportion_nonneg (arithmeticPath d r C Y η (goodClass C Y) s n)
  by_cases hrst : remainderCapping C Y n
  · simp only [hrst, if_true]
    split_ifs <;> linarith
  by_cases hsq : squareError C Y n
  · simp only [hrst, hsq, if_false, if_true]
    linarith
  simp only [hrst, hsq, if_false, add_zero]
  rw [empiricalPath_eq_arithmeticPath d r C hr Y η s n hn hdQ hPU]
  · intro i
    by_contra h
    exact hrst ⟨i.val, mem_range.mpr i.isLt, Nat.lt_of_not_ge h⟩
  · intro i p hp hpP hdiv
    exact hsq ⟨i.val, mem_range.mpr i.isLt, p, hp, hpP, hdiv⟩
  · exact hS

#print axioms fullArithmeticPath_empty_iff
#print axioms full_arithmetic_path_empty_eq
#print axioms retained_empty_le_full
#print axioms empirical_empty_le_retained
end LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
