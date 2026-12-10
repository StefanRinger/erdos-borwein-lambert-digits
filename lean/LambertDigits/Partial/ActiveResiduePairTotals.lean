
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfacePairResidues

/-! # The original weighted pair upper bound for all Fin-L marks -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
variable {c t : ℕ} (d : PartiallyActiveData c t)

def residueClassesCollisionMean (r L : ℕ) (η Y : ℝ) : ℝ :=
  (∑ a ∈ words Y η, ∑ ξ : Fin L,
    d.physicalCollision r (fun n => n % L = ξ.val) (N Y / a)) / M Y η

end LambertDigits.NumberFields.Galois.PartiallyActiveData

namespace LambertDigits.NumberFields.Galois.PartiallyActiveMarkField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem residue_classes_ptwo_le_source_sample (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    (field d r C Y η (goodClass C Y) K (residueClassesLabel r C L hL Y η)).Ptwo ≤
      (∑ n ∈ probe Y, totalWeight Y n * residueSourcePairs d r C L Y η n) +
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η *
        (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) := by
  let V : ℝ := (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η
  have hb := PairTransfer.weighted_sample_majorant Y
    (fun s n => pairStatistic (empiricalPath d r C Y η (goodClass C Y)
      (residueClassesLabel r C L hL Y η) s n))
    (fun n => residueSourcePairs d r C L Y η n + V * PartiallyActiveClassField.sourceError C Y n)
    (fun s n hn => empirical_residue_classes_pairs_le d r C L hL Y η s n
      (mem_filter.mp hn).2 hdQ hdQL hPU hS)
  refine (field_Ptwo_le_empirical d r C Y η (goodClass C Y) K
    (residueClassesLabel r C L hL Y η)).trans ((add_le_add hb le_rfl).trans_eq ?_)
  simp only [mul_add, sum_add_distrib]
  have he : (∑ n ∈ probe Y, totalWeight Y n * (V * PartiallyActiveClassField.sourceError C Y n)) =
      V * (restCapMass C Y + squareMass C Y) := by
    rw [← PartiallyActiveClassField.sourceError_mean C Y, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he]
  dsimp [V]
  ring

theorem residueSourceSample_pair_transfer (r C L : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (hN : 4 * (Q Y : ℝ) ≤ N Y) :
    (∑ n ∈ probe Y, totalWeight Y n * residueSourcePairs d r C L Y η n) ≤
      2 * (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * (1 + 4 * Q Y / N Y) *
        ∑ a ∈ words Y η, ∑ ξ : Fin L,
          (d.physicalCollision r (fun n => n % L = ξ.val) (N Y / a) +
            d.physicalBoundary C (N Y / a) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)) := by
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  calc
    _ = 2 * ∑ a ∈ words Y η, ∑ ξ : Fin L, ∑ n ∈ sample (N Y), pointMass (N Y) (Q Y) n *
        PairTransfer.intervalPairs (physicalHeight d r) (fun q => q % L = ξ.val)
          (coverIndex a n) (coverIndex a n + LambertDigits.Additive.Model.TameParameters.LPrime C Y) := by
      unfold residueSourcePairs PairTransfer.intervalPairs
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
    _ ≤ 2 * ∑ a ∈ words Y η, ∑ ξ : Fin L,
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * (1 + 4 * Q Y / N Y) *
          (d.physicalCollision r (fun n => n % L = ξ.val) (N Y / a) +
            d.physicalBoundary C (N Y / a) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro ξ hξ
      exact d.physical_probe_windows_le hr hC (fun n => n % L = ξ.val) (Q_pos Y) hN
        (dilations_pos ha) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
    _ = _ := by simp only [← mul_sum]; ring

theorem residue_classes_ptwo_transfer_finite (r C L : ℕ) (hL : 0 < L)
    (hr : 0 < r) (hC : d.C ≤ (C : ℝ)) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    (field d r C Y η (goodClass C Y) K (residueClassesLabel r C L hL Y η)).Ptwo ≤
      2 * (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * (1 + 4 * Q Y / N Y) *
        (∑ a ∈ words Y η, ∑ ξ : Fin L,
          (d.physicalCollision r (fun n => n % L = ξ.val) (N Y / a) +
            d.physicalBoundary C (N Y / a) (LambertDigits.Additive.Model.TameParameters.LPrime C Y))) +
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η *
        (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) :=
  (residue_classes_ptwo_le_source_sample d r C L hL Y η K hdQ hdQL hPU hS).trans
    (add_le_add (residueSourceSample_pair_transfer d r C L hr hC Y η hN) le_rfl)

end LambertDigits.NumberFields.Galois.PartiallyActiveMarkField

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveMarkField.residue_classes_ptwo_transfer_finite
