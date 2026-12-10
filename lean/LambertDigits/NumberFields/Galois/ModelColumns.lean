import LambertDigits.NumberFields.Galois.TypesBudget
import LambertDigits.Foundations.Canonical.Binary.ModelTruncation

/-!
# Continuity of type models with jointly bounded local factors

The existing bilateral type construction also permits the new valuation
cap. The entire column is summed first; the majorant is the already
established integrable type weight π(T) D*(T).
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology NNReal
namespace LambertDigits.NumberFields.Galois
open LambertDigits.Binary

theorem typeDensity_eq_of_exceptional_eq {a : ℕ} (D D' : GeneralLocalData a)
    (hS : D'.S₀ = D.S₀) (q : ℕ) (T : LocalType) :
    typeDensity D' q T = typeDensity D q T := by
  unfold typeDensity
  congr 1
  funext N
  simp only [sourceTypeFrequency, sourceType, hS]
  rfl

theorem proxyRate_eq_of_exceptional_eq {c t r : ℕ}
    (D D' : GeneralLocalData (c ^ t)) (hS : D'.S₀ = D.S₀) (ψ : ℕ) (i : ProxyIndex r) :
    proxyRate D' ψ i = proxyRate D ψ i := by
  simp only [proxyRate, typeDensity_eq_of_exceptional_eq D D' hS]

def typeColumnDifference {c t r : ℕ} (D D' : GeneralLocalData (c ^ t))
    (ψ : ℕ) (h : ℤ) (ρ : Fin r) (T : LocalType) : ℂ :=
  ∑' j : ℤ, (proxyFourierTerm D ψ h (j, ρ, T) - proxyFourierTerm D' ψ h (j, ρ, T))

theorem typeColumnDifference_zero {c t r : ℕ} (D D' : GeneralLocalData (c ^ t))
    (hS : D'.S₀ = D.S₀) (ψ : ℕ) (h : ℤ) (ρ : Fin r) (T : LocalType)
    (hw : typeWeight D' T = typeWeight D T) : typeColumnDifference D D' ψ h ρ T = 0 := by
  simp only [typeColumnDifference, proxyFourierTerm, proxyJump,
    proxyRate_eq_of_exceptional_eq D D' hS, hw, sub_self, tsum_zero]

theorem typeColumnDifference_zero_of_density {c t r : ℕ}
    (D D' : GeneralLocalData (c ^ t)) (hS : D'.S₀ = D.S₀)
    (ψ : ℕ) (h : ℤ) (ρ : Fin r) (T : LocalType)
    (hzero : typeDensity D (phasePeriod r t) T = 0) :
    typeColumnDifference D D' ψ h ρ T = 0 := by
  simp [typeColumnDifference, proxyFourierTerm, proxyRate,
    typeDensity_eq_of_exceptional_eq D D' hS, hzero]

/-- The family majorant uses the original type-height summability unchanged. -/
theorem exists_typeColumnDifference_bound {c t : ℕ} (D : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (r : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) (h : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D' : GeneralLocalData (c ^ t), D'.S₀ = D.S₀ →
      D'.K ≤ D.K → exceptionalGrowthConstant D' ≤ exceptionalGrowthConstant D →
      ∀ (ρ : Fin r) (T : LocalType), ‖typeColumnDifference D D' ψ h ρ T‖ ≤
        C * (typeDensity D (phasePeriod r t) T * typeHeight T) := by
  obtain ⟨K, hK, hbudget⟩ := exists_type_family_orbit_budget D hc r hr h
  refine ⟨((t : ℝ) / r) * K, by positivity, ?_⟩
  intro D' hS hK' hE' ρ T
  by_cases hz : typeDensity D (phasePeriod r t) T = 0
  · rw [typeColumnDifference_zero_of_density D D' hS ψ h ρ T hz, norm_zero, hz]
    simp
  · have hp : ∀ p ∈ T.1.support, Nat.Prime p :=
      fun p hpm => typeDensity_ne_zero_support_prime D (phasePeriod_pos ht) hz hpm
    obtain ⟨hs, hsum⟩ := hbudget D' hK' hE' ρ T hp
    let w : ℝ := (c : ℝ) ^ ρ.val * ((typeWeight D T : ℝ) - (typeWeight D' T : ℝ))
    let f : ℤ → ℝ := fun j => ‖LambertDigits.Digits.Laws.phaseChar
      ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ j * w)) - 1‖
    have hsf : Summable (fun j : ℤ => f (-j)) := hs.comp_injective (Equiv.neg ℤ).injective
    have hsumf : (∑' j : ℤ, f (-j)) ≤ K * typeHeight T := by
      calc
        _ = ∑' j : ℤ, f j := (Equiv.neg ℤ).tsum_eq f
        _ ≤ _ := hsum
    let A : ℝ := ((t : ℝ) / r) * typeDensity D (phasePeriod r t) T
    have hA : 0 ≤ A := mul_nonneg (by positivity) (typeDensity_nonneg D _ _)
    have hpoint (j : ℤ) :
        ‖proxyFourierTerm D ψ h (j, ρ, T) - proxyFourierTerm D' ψ h (j, ρ, T)‖ ≤ A * f (-j) := by
      have heq : proxyFourierTerm D ψ h (j, ρ, T) - proxyFourierTerm D' ψ h (j, ρ, T) =
          (proxyRate D ψ (j, ρ, T) : ℂ) *
            (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyJump D (j, ρ, T)) -
             LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyJump D' (j, ρ, T))) := by
        simp only [proxyFourierTerm, proxyRate_eq_of_exceptional_eq D D' hS]
        ring
      have hjump : proxyJump D (j, ρ, T) - proxyJump D' (j, ρ, T) =
          ((c ^ r : ℕ) : ℝ) ^ (-j) * w := by dsimp [proxyJump, w]; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (NNReal.coe_nonneg _), norm_phaseChar_difference, ← mul_sub, hjump]
      exact mul_le_mul_of_nonneg_right (proxyRate_le_density D ψ (j, ρ, T)) (norm_nonneg _)
    have hnorm := Summable.of_nonneg_of_le (fun j : ℤ => norm_nonneg _)
      hpoint (hsf.mul_left A)
    calc
      _ ≤ ∑' j : ℤ, ‖proxyFourierTerm D ψ h (j, ρ, T) -
          proxyFourierTerm D' ψ h (j, ρ, T)‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' j : ℤ, A * f (-j) := hnorm.tsum_le_tsum hpoint (hsf.mul_left A)
      _ = A * ∑' j : ℤ, f (-j) := tsum_mul_left
      _ ≤ A * (K * typeHeight T) := mul_le_mul_of_nonneg_left hsumf hA
      _ = _ := by dsimp only [A]; ring

#print axioms exists_typeColumnDifference_bound
end LambertDigits.NumberFields.Galois
