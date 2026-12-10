import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.PairTransferLists

/-!
# One global pair comparison under the actual source coupling

The empirical side uses the actual active middle count and the original
capped remainder. The error is a single coupling event, without an extra
factor for the number of coordinates. Identification with E and U is
performed separately through source decomposition.
-/

noncomputable section
open LambertDigits.NumberFields.Galois
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

namespace PartiallyActiveMarkField
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def empiricalPath (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (n : ℕ) : Fin (k C Y) → Finset (Fin (cellCount r C Y η * G)) :=
  readLists d r C Y η good label s
    (DataSourceModel.arithmeticReadPath d C Y
      (fun i => read C Y η good s i.val) n)

theorem coupled_pair_le (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (K : DataSourceModel.Coupling d C Y s) :
    K.law.mean (fun nz => pairStatistic (coupledPath d r C Y η good label s nz)) ≤
      (∑ n ∈ classSample Y s,
        sampleWeight Y s n * pairStatistic (empiricalPath d r C Y η good label s n)) +
      ((LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η) *
        (4 / lambda Y ^ 4) := by
  exact DataSourceModel.read_statistic_compare d K (fun i => read C Y η good s i.val)
    (fun ys => pairStatistic (readLists d r C Y η good label s ys)) _ (by positivity)
    (fun ys => pairStatistic_nonneg _) (readLists_pair_le d r C Y η good label s)

theorem field_Ptwo_le_empirical (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G) :
    (field d r C Y η good K label).Ptwo ≤
      (∑ s, initialWeight Y s * ∑ n ∈ classSample Y s,
        sampleWeight Y s n * pairStatistic (empiricalPath d r C Y η good label s n)) +
      ((LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η) *
        (4 / lambda Y ^ 4) := by
  rw [field_Ptwo_eq]
  have hs : (∑ s : Fin (Q Y), initialWeight Y s) = 1 :=
    (field d r C Y η good K label).π_sum
  calc
    _ ≤ ∑ s, initialWeight Y s *
        ((∑ n ∈ classSample Y s,
          sampleWeight Y s n * pairStatistic (empiricalPath d r C Y η good label s n)) +
        ((LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η) *
          (4 / lambda Y ^ 4)) :=
      sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left
        (coupled_pair_le d r C Y η good label s (K s))
        ((field d r C Y η good K label).π_nonneg s))
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul]

end PartiallyActiveMarkField
end LambertDigits.NumberFields.Binary.Law
