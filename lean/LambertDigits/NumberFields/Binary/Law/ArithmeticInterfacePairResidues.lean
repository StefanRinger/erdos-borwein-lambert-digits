import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairClosure
import LambertDigits.NumberFields.Galois.PairTransferMarks
import LambertDigits.NumberFields.Galois.ResidueClassesSources

/-! # Actual pairs of the shared complete residue-class field -/

noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveMarkField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem residue_classes_label_original (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y)
    (i : Fin (k C Y)) (b : Fin (cellCount r C Y η)) :
    (residueClassesLabel r C L hL Y η s i b).val =
      ((n + i.val) / (physicalCell r C Y η b).1) % L := by
  have ha : (physicalCell r C Y η b).1 ∈ words Y η :=
    (mem_product.mp ((cellsEncoding (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y)).symm b).property).1
  have hmod : Nat.ModEq (Q Y) n s.val := by
    change n % Q Y = s.val % Q Y
    rw [Nat.mod_eq_of_lt s.isLt, hn]
  exact (quotient_residue_eq_of_modEq (hdQL _ ha) hmod i.val).symm

def residueSourcePairs (r C L : ℕ) (Y η : ℝ) (n : ℕ) : ℝ :=
  2 * ∑ a ∈ words Y η, ∑ ξ : Fin L,
    ((PairTransfer.orderedPairs (physicalHeight d r) (fun q => q % L = ξ.val)
      (Ioc (coverIndex a n)
        (coverIndex a n + LambertDigits.Additive.Model.TameParameters.LPrime C Y))).card : ℝ)

theorem residueSourcePairs_nonneg (r C L : ℕ) (Y η : ℝ) (n : ℕ) :
    0 ≤ residueSourcePairs d r C L Y η n := by unfold residueSourcePairs; positivity

theorem empirical_residue_classes_good_pairs_le (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ i : Fin (k C Y), ((n + i.val).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsquare : ∀ i : Fin (k C Y), ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + i.val)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    pairStatistic (empiricalPath d r C Y η (goodClass C Y)
      (residueClassesLabel r C L hL Y η) s n) ≤ residueSourcePairs d r C L Y η n := by
  unfold empiricalPath readLists
  rw [PairTransfer.marked_pairStatistic_eq]
  calc
    _ ≤ ∑ ξ : Fin L, 2 * ∑ a ∈ words Y η,
        ((PairTransfer.orderedPairs (physicalHeight d r) (fun q => q % L = ξ.val)
          (Ioc (coverIndex a n)
            (coverIndex a n + LambertDigits.Additive.Model.TameParameters.LPrime C Y))).card : ℝ) := by
      apply sum_le_sum
      intro ξ hξ
      apply arithmetic_subpath_pair_le d r C Y η (goodClass C Y) s n hn hdQ
      · intro i b hb
        have hh := (mem_filter.mp hb).1
        rw [empiricalList_eq_arithmetic_good d r C Y η s n i hn hdQ hPU
          (hrest i) (hsquare i) hS] at hh
        exact hh
      · intro i b hb
        have he := congrArg Fin.val (mem_filter.mp hb).2
        rwa [residue_classes_label_original r C L hL Y η s n hn hdQL i b] at he
    _ = _ := by unfold residueSourcePairs; rw [← mul_sum, sum_comm]

theorem empirical_residue_classes_pairs_le (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    pairStatistic (empiricalPath d r C Y η (goodClass C Y)
      (residueClassesLabel r C L hL Y η) s n) ≤
      residueSourcePairs d r C L Y η n +
        ((LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η) *
          PartiallyActiveClassField.sourceError C Y n := by
  have hb := readLists_pair_le d r C Y η (goodClass C Y)
    (residueClassesLabel r C L hL Y η) s
    (DataSourceModel.arithmeticReadPath d C Y
      (fun i => read C Y η (goodClass C Y) s i.val) n)
  have hg := residueSourcePairs_nonneg d r C L Y η n
  have hV : (0 : ℝ) ≤ (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) *
      LambertDigits.Additive.Model.TameParameters.I C Y η := by positivity
  by_cases hr : LambertDigits.Additive.Model.TameModel.remainderCapping C Y n
  · unfold PartiallyActiveClassField.sourceError
    rw [if_pos hr]
    split_ifs <;> dsimp only [empiricalPath] at * <;> nlinarith
  · by_cases hq : squareError C Y n
    · unfold PartiallyActiveClassField.sourceError
      rw [if_neg hr, if_pos hq]
      dsimp only [empiricalPath] at *
      linarith
    · simp only [PartiallyActiveClassField.sourceError, if_neg hr, if_neg hq,
        add_zero, mul_zero]
      apply empirical_residue_classes_good_pairs_le d r C L hL Y η s n hn hdQ hdQL hPU
      · intro i
        apply le_of_not_gt
        intro h
        exact hr ⟨i.val, mem_range.mpr i.isLt, h⟩
      · intro i p hp hpP hdiv
        exact hq ⟨i.val, mem_range.mpr i.isLt, p, hp, hpP, hdiv⟩
      · exact hS

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveMarkField
