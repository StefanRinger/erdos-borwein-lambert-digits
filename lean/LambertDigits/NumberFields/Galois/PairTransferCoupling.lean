import LambertDigits.NumberFields.Galois.PairTransferLists

/-!
# One global pair comparison under the actual source coupling

The empirical side uses the actual active middle count and the original
capped remainder. The error is a single coupling event, without an extra
factor for the number of coordinates. Identification with E and U is
performed separately through source decomposition.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

namespace ActiveSourceModel

def arithmeticReadPath (P₀ : Set ℕ) (C : ℕ) (Y : ℝ) (mask : Fin (k C Y) → Prop)
    (n : ℕ) (i : Fin (k C Y)) : ℕ :=
  activePrimeCount P₀ Y n i.val + remainderPath P₀ C Y mask n i

def countError (P₀ : Set ℕ) (C : ℕ) (Y : ℝ)
    (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y → ℕ)) : Prop :=
  (fun v : LambertDigits.Additive.Model.TameParameters.Offset C Y => activePrimeCount P₀ Y nz.1 v.val) ≠ nz.2

theorem readPath_eq_arithmetic {P₀ : Set ℕ} {C : ℕ} {Y : ℝ}
    (mask : Fin (k C Y) → Prop)
    (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y → ℕ))
    (h : ¬countError P₀ C Y nz) :
    readPath (P₀ := P₀) mask nz = arithmeticReadPath P₀ C Y mask nz.1 := by
  have hz : (fun v : LambertDigits.Additive.Model.TameParameters.Offset C Y => activePrimeCount P₀ Y nz.1 v.val) = nz.2 :=
    not_ne_iff.mp h
  funext i
  change nz.2 (offsetEquiv C Y i) + _ = _
  rw [← hz]
  rfl

theorem Coupling.countError_mass_le {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) :
    K.law.eventMass (countError P₀ C Y) ≤ 4 / lambda Y ^ 4 := by
  unfold DiscreteDistribution.eventMass
  convert K.error using 1
  apply tsum_congr
  intro nz
  by_cases h : (fun v : LambertDigits.Additive.Model.TameParameters.Offset C Y => activePrimeCount P₀ Y nz.1 v.val) = nz.2
  · simp only [countError, h, ne_eq, not_true_eq_false, if_false]
  · simp only [countError, ne_eq, h, not_false_eq_true, if_true]

/-- A statistic of the whole read vector, not independent coordinate tests. -/
theorem Coupling.read_statistic_compare {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (mask : Fin (k C Y) → Prop)
    (F : (Fin (k C Y) → ℕ) → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hF0 : ∀ y, 0 ≤ F y) (hFR : ∀ y, F y ≤ R) :
    K.law.mean (fun nz => F (readPath (P₀ := P₀) mask nz)) ≤
      (∑ n ∈ classSample Y s, sampleWeight Y s n * F (arithmeticReadPath P₀ C Y mask n)) +
        R * (4 / lambda Y ^ 4) := by
  have hh := K.law.mean_global_error_bounded
    (fun nz => F (readPath (P₀ := P₀) mask nz))
    (fun nz => F (arithmeticReadPath P₀ C Y mask nz.1))
    (countError P₀ C Y) R
    (fun nz => hF0 _) (fun nz => hFR _) (fun nz => hF0 _) (fun nz => hFR _)
    (fun nz hnz hgood => congrArg F (readPath_eq_arithmetic mask nz hgood))
  rw [arithmetic_mean K _ R (fun n => hF0 _) (fun n => hFR _)] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left K.countError_mass_le hR)
  have hs := le_abs_self (K.law.mean (fun nz => F (readPath (P₀ := P₀) mask nz)) -
    ∑ n ∈ classSample Y s, sampleWeight Y s n * F (arithmeticReadPath P₀ C Y mask n))
  linarith

end ActiveSourceModel

namespace PartiallyActiveMarkField
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def empiricalPath (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (n : ℕ) : Fin (k C Y) → Finset (Fin (cellCount r C Y η * G)) :=
  readLists d r C Y η good label s
    (ActiveSourceModel.arithmeticReadPath d.factors.P₀ C Y
      (fun i => read C Y η good s i.val) n)

theorem coupled_pair_le (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (K : ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    K.law.mean (fun nz => pairStatistic (coupledPath d r C Y η good label s nz)) ≤
      (∑ n ∈ classSample Y s,
        sampleWeight Y s n * pairStatistic (empiricalPath d r C Y η good label s n)) +
      ((LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η) *
        (4 / lambda Y ^ 4) := by
  exact K.read_statistic_compare (fun i => read C Y η good s i.val)
    (fun ys => pairStatistic (readLists d r C Y η good label s ys)) _ (by positivity)
    (fun ys => pairStatistic_nonneg _) (readLists_pair_le d r C Y η good label s)

theorem field_Ptwo_le_empirical (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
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
end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.ActiveSourceModel.Coupling.read_statistic_compare
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveMarkField.field_Ptwo_le_empirical
