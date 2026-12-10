import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairWindows
import LambertDigits.NumberFields.Binary.Law.ResonanceFTarget
import LambertDigits.Additive.Model.TameCouplingMean

/-!
# Actual Γ-classes in the pair transfer

On the original good sources, the predetermined local U-mark is
reconstructed exactly as the U of the actual coefficient series.
The pair counter is therefore exactly the one in the new target
statements of 3.45(i).
-/

noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

def actualUnitClass (r R γ n : ℕ) : Prop :=
  d.unitMark n ≠ 0 ∧ d.unitMark n % ((c ^ r) ^ R : ℕ) = γ

theorem physicalHeight_eq_iff (r n n' : ℕ) :
    PartiallyActiveField.physicalHeight d r n = PartiallyActiveField.physicalHeight d r n' ↔
      (d.exponent n' : ℤ) - d.exponent n = (r : ℤ) * ((n' : ℤ) - n) := by
  unfold PartiallyActiveField.physicalHeight
  constructor <;> intro h <;> nlinarith

theorem physicalCollision_actualUnitClass (r R γ : ℕ) (u : ℝ) :
    d.physicalCollision r (d.actualUnitClass r R γ) u = d.collision r R γ u := by
  unfold physicalCollision collision collisionCount PairTransfer.intervalPairs
  congr 1
  apply congrArg (fun n : ℕ => (n : ℝ))
  apply congrArg Finset.card
  ext p
  simp only [PairTransfer.orderedPairs, mem_filter, mem_product]
  simp only [IsClassPair, actualUnitClass, d.physicalHeight_eq_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hlt, heq, hP, hP'⟩
    exact ⟨mem_product.mpr ⟨h₁, h₂⟩, hlt, hP.1, hP'.1, hP.2, hP'.2, heq⟩
  · rintro ⟨hm, hlt, hP, hP', hmP, hmP', heq⟩
    exact ⟨mem_product.mp hm, hlt, heq, ⟨hP, hmP⟩, hP', hmP'⟩

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def empiricalClassPath (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) :=
  markedPath d r C R γ Y η good s
    (DataSourceModel.arithmeticReadPath d C Y
      (fun i => read C Y η good s i.val) n)

theorem classRead_pair_le (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (ys : Fin (k C Y) → ℕ) :
    pairStatistic (markedPath d r C R γ Y η good s ys) ≤
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η :=
  (pairStatistic_mono (fun i => filter_subset _ _)).trans
    (sourcePath_pair_le d r C Y η good s ys)

theorem modelClass_pair_le (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : DataSourceModel.Coupling d C Y s) :
    K.law.mean (fun nz => pairStatistic (modelMarkedPath d r C R γ Y η good s nz)) ≤
      (∑ n ∈ classSample Y s,
        sampleWeight Y s n * pairStatistic (empiricalClassPath d r C R γ Y η good s n)) +
      ((LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η) *
        (4 / lambda Y ^ 4) := by
  exact DataSourceModel.read_statistic_compare d K (fun i => read C Y η good s i.val)
    (fun ys => pairStatistic (markedPath d r C R γ Y η good s ys)) _ (by positivity)
    (fun ys => pairStatistic_nonneg _) (classRead_pair_le d r C R γ Y η good s)

def classSourcePairs (r C R γ : ℕ) (Y η : ℝ) (n : ℕ) : ℝ :=
  2 * ∑ a ∈ words Y η,
    ((PairTransfer.orderedPairs (PartiallyActiveField.physicalHeight d r) (d.actualUnitClass r R γ)
      (Ioc (coverIndex a n)
        (coverIndex a n + LambertDigits.Additive.Model.TameParameters.LPrime C Y))).card : ℝ)

theorem classSourcePairs_nonneg (r C R γ : ℕ) (Y η : ℝ) (n : ℕ) :
    0 ≤ classSourcePairs d r C R γ Y η n := by unfold classSourcePairs; positivity

theorem empiricalClass_good_pairs_le (r C R γ : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ i : Fin (k C Y), ((n + i.val).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsquare : ∀ i : Fin (k C Y), ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + i.val)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    pairStatistic (empiricalClassPath d r C R γ Y η (goodClass C Y) s n) ≤
      classSourcePairs d r C R γ Y η n := by
  apply arithmetic_subpath_pair_le d r C Y η (goodClass C Y) s n hn hdQ
  · intro i a ha
    have hm := (mem_filter.mp ha).1
    rw [empiricalList_eq_arithmetic_good d r C Y η s n i hn hdQ hPU
      (hrest i) (hsquare i) hS] at hm
    exact hm
  · intro i cell hcell
    obtain ⟨hm, hclass⟩ := mem_filter.mp hcell
    have hraw := (mem_encode_list_iff _ cell).mp hm
    obtain ⟨hk, ha, _, _, j, hj0, hj1, hji, _⟩ := PureLists.mem_rawList_iff.mp hraw
    let a := (PartiallyActiveField.physicalCell r C Y η cell).1
    have hs : goodClass C Y s := hk.1
    have hu := (source_landing_marks d C Y η (goodClass C Y) s n i a j hn ha
      hj0 hj1 hji hk (hdQ a ha) hPU (hrest i)
      (nonsaturation_on_source C Y s n i.val hn hs (mem_range.mpr i.isLt))
      (hsquare i) hS).2
    change d.unitMark (smallPartial Y s i.val / a) ≠ 0 ∧
      d.unitMark (smallPartial Y s i.val / a) % ((c ^ r) ^ R : ℕ) = γ at hclass
    change d.actualUnitClass r R γ ((n + i.val) / a)
    unfold PartiallyActiveData.actualUnitClass
    rwa [hu]

def sourceError (C : ℕ) (Y : ℝ) (n : ℕ) : ℝ :=
  (if remainderCapping C Y n then 1 else 0) + (if squareError C Y n then 1 else 0)

theorem empiricalClass_pairs_le (r C R γ : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    pairStatistic (empiricalClassPath d r C R γ Y η (goodClass C Y) s n) ≤
      classSourcePairs d r C R γ Y η n +
        ((LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η) *
          sourceError C Y n := by
  have hb := classRead_pair_le d r C R γ Y η (goodClass C Y) s
    (DataSourceModel.arithmeticReadPath d C Y
      (fun i => read C Y η (goodClass C Y) s i.val) n)
  have hg := classSourcePairs_nonneg d r C R γ Y η n
  have hR : (0 : ℝ) ≤ (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) *
      LambertDigits.Additive.Model.TameParameters.I C Y η := by positivity
  by_cases hr : remainderCapping C Y n
  · unfold sourceError
    rw [if_pos hr]
    split_ifs <;> dsimp only [empiricalClassPath] at * <;> nlinarith
  · by_cases hq : squareError C Y n
    · unfold sourceError
      rw [if_neg hr, if_pos hq]
      dsimp only [empiricalClassPath] at *
      linarith
    · simp only [sourceError, if_neg hr, if_neg hq, zero_add, mul_zero, add_zero]
      apply empiricalClass_good_pairs_le d r C R γ Y η s n hn hdQ hPU
      · intro i
        apply le_of_not_gt
        intro h
        exact hr ⟨i.val, mem_range.mpr i.isLt, h⟩
      · intro i p hp hpP hdiv
        exact hq ⟨i.val, mem_range.mpr i.isLt, p, hp, hpP, hdiv⟩
      · exact hS

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
