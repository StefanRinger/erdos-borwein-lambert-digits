import LambertDigits.NumberFields.Galois.ResonanceEmptyRecovery
import LambertDigits.NumberFields.Galois.PairTransferMean
import LambertDigits.Additive.Model.TamePositions

/-! # Finite transfer of averages to the actual full empty-cell heights -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

/-- The unchanged two-stage sample average. -/
def sampleMean (Y : ℝ) (f : Fin (Q Y) → ℕ → ℝ) : ℝ :=
  ∑ s, initialWeight Y s * ∑ n ∈ classSample Y s, sampleWeight Y s n * f s n

theorem sampleMean_add (Y : ℝ) (f g : Fin (Q Y) → ℕ → ℝ) :
    sampleMean Y (fun s n => f s n + g s n) = sampleMean Y f + sampleMean Y g := by
  simp only [sampleMean, mul_add, sum_add_distrib]

theorem sampleMean_mono (Y : ℝ) {f g : Fin (Q Y) → ℕ → ℝ}
    (h : ∀ s, ∀ n ∈ classSample Y s, f s n ≤ g s n) : sampleMean Y f ≤ sampleMean Y g := by
  exact sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left
    (sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (h s n hn)
      (sample_weight_nonneg Y s n))) (initial_weight_nonneg Y s))

theorem sampleMean_source (Y : ℝ) (f : ℕ → ℝ) :
    sampleMean Y (fun _ n => f n) = ∑ n ∈ probe Y, totalWeight Y n * f n :=
  PairTransfer.weighted_class_sum Y f

theorem sampleMean_class (Y : ℝ) (hN : 2 * (Q Y : ℝ) ≤ N Y) (f : Fin (Q Y) → ℝ) :
    sampleMean Y (fun s _ => f s) = ∑ s, initialWeight Y s * f s := by
  unfold sampleMean
  simp_rw [← sum_mul, sample_weight_sum Y _ (class_sample_nonempty Y _ hN), one_mul]

variable {c t : ℕ} (d : PartiallyActiveData c t)

def outerCellTest (r C : ℕ) (Y η : ℝ) (n : ℕ) : ℝ :=
  (∑ a ∈ cells (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y),
    if outerHit d r (coverIndex a.1 n) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) a.2
    then (1 : ℝ) else 0) / LambertDigits.Additive.Model.TameParameters.J C Y η

def outerMean (r C : ℕ) (Y η : ℝ) : ℝ :=
  ∑ n ∈ probe Y, totalWeight Y n * outerCellTest d r C Y η n

theorem full_empty_le_cell (r C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (fullArithmeticPath d r C Y η s n) ≤
      cellTest (emptyIndicator d r) C Y η n + outerCellTest d r C Y η n := by
  rw [full_arithmetic_path_empty_eq]
  unfold LambertDigits.Additive.Model.TameModel.cellTest outerCellTest
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun a ha => innerEmpty_indicator_le d r _ _ _)) (Nat.cast_nonneg _)

theorem full_sample_le_cell (r C : ℕ) (Y η : ℝ) :
    sampleMean Y (fun s n => emptyProportion (fullArithmeticPath d r C Y η s n)) ≤
      arithCellMean (emptyIndicator d r) C Y η + outerMean d r C Y η := by
  apply (sampleMean_mono Y (fun s n hn => full_empty_le_cell d r C Y η s n)).trans_eq
  rw [sampleMean_add, sampleMean_source, sampleMean_source]
  rfl

theorem field_empty_le_full_sample (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (hN : 2 * (Q Y : ℝ) ≤ N Y)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    (field d r C Y η (goodClass C Y) K).empty ≤
      sampleMean Y (fun s n => emptyProportion (fullArithmeticPath d r C Y η s n)) +
        badClassMass C Y + deletionMass C Y η + restCapMass C Y + squareMass C Y +
        4 / lambda Y ^ 4 := by
  have hp : ∀ s, ∀ n ∈ classSample Y s,
      emptyProportion (empiricalPath d r C Y η (goodClass C Y) s n) ≤
        emptyProportion (fullArithmeticPath d r C Y η s n) +
        (if ¬goodClass C Y s then 1 else 0) +
        deletionSum C Y η s / LambertDigits.Additive.Model.TameParameters.J C Y η +
        (if remainderCapping C Y n then 1 else 0) + (if squareError C Y n then 1 else 0) := by
    intro s n hn
    have h₁ := empirical_empty_le_retained d r C hr Y η s n (mem_filter.mp hn).2 hdQ hPU hS
    have h₂ := retained_empty_le_full d r C Y η s n
    linarith
  have hm := sampleMean_mono Y hp
  simp only [sampleMean_add] at hm
  rw [sampleMean_class Y hN, sampleMean_class Y hN, sampleMean_source, sampleMean_source] at hm
  have hdel : (∑ s, initialWeight Y s *
      (deletionSum C Y η s / LambertDigits.Additive.Model.TameParameters.J C Y η)) = deletionMass C Y η := by
    simp only [LambertDigits.Additive.Model.TameModel.deletionMass, ← mul_div_assoc, ← sum_div]
  rw [hdel] at hm
  have hmod := field_empty_le_empirical d r C Y η (goodClass C Y) K
  change _ ≤ sampleMean Y _ + _ at hmod
  have hrst : (∑ n ∈ probe Y, totalWeight Y n *
      (if remainderCapping C Y n then (1 : ℝ) else 0)) = restCapMass C Y := by
    unfold LambertDigits.Additive.Model.TameModel.restCapMass
    apply sum_congr rfl
    intro n hn
    congr 1
    unfold LambertDigits.Additive.Model.TameModel.remainderCapping
    split_ifs <;> rfl
  have hsq : (∑ n ∈ probe Y, totalWeight Y n *
      (if squareError C Y n then (1 : ℝ) else 0)) = squareMass C Y := by
    unfold LambertDigits.Additive.Model.TameModel.squareMass
    apply sum_congr rfl
    intro n hn
    congr 1
    unfold LambertDigits.Additive.Model.TameModel.squareError
    split_ifs <;> rfl
  rw [hrst, hsq] at hm
  change _ ≤ _ + badClassMass C Y + deletionMass C Y η + restCapMass C Y + squareMass C Y at hm
  linarith

theorem restoration_finite (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (hN : 2 * (Q Y : ℝ) ≤ N Y)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    (field d r C Y η (goodClass C Y) K).empty ≤
      arithCellMean (emptyIndicator d r) C Y η + outerMean d r C Y η +
        badClassMass C Y + deletionMass C Y η + restCapMass C Y + squareMass C Y +
        4 / lambda Y ^ 4 := by
  have h₁ := field_empty_le_full_sample d r C hr Y η hN K hdQ hPU hS
  have h₂ := full_sample_le_cell d r C Y η
  linarith

#print axioms full_sample_le_cell
#print axioms field_empty_le_full_sample
#print axioms restoration_finite
end LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
