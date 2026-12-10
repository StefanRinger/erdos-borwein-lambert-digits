import LambertDigits.Resonance.LinearInterface
import LambertDigits.Resonance.PositiveTransfer
import LambertDigits.Resonance.SplitMeans

/-! # Passing either prime mass hypothesis to the linear card estimate -/

noncomputable section
open Filter
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open LambertDigits.Resonance.WeightedLambert ZeroBlocks
open LambertDigits.Resonance.Geometry.Converse

/-- The full prime set satisfies the first hypothesis without any complementary mass. -/
theorem positive_all : positiveMass {p : ℕ | p.Prime} := by
  have ht : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨C, hC, hM⟩ := activeMertens_all_primes
  have h : ∀ᶠ x : ℝ in atTop, activePrimeReciprocalSum {p : ℕ | p.Prime} x /
      Real.log (Real.log x) ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    filter_upwards [hM, ht.eventually_ge_atTop (2*C + 1)] with x hm hx
    have hp : 0 < Real.log (Real.log x) := by linarith
    obtain ⟨h₀, h₁⟩ := abs_le.mp hm
    exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩
  unfold positiveMass
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (h.mono fun _ h => h.2))
      (h.mono fun _ h => h.1))

theorem cards_of_mass (hl : LinearCards) {B : ℕ} (hB : 2 ≤ B)
    (hi : MultiplicativelyIndependent 2 B)
    (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ)))
    (hall : d.P₀ = {p : ℕ | p.Prime})
    (hm : positiveMass (d.P 0) ∨ twoSidedMass (d.P 0)) :
    CardInputs d hB 0 (fun n => (n : ℤ)) := by
  rcases hm with h | ⟨δ,hδ,hm⟩
  · obtain ⟨κ,hκ,_,hw⟩ := positive_window d hall h
    apply hl hB hi d (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hw, mu_bounds_eventually d.majorantModel,
      (Real.tendsto_sqrt_atTop.comp (lambda_tendsto d.majorantModel)).eventually_ge_atTop
        (1 / κ)] with Y hy hμ hs
    have h₁ : 1 ≤ κ * Real.sqrt (lambda d.majorantModel Y) := by
      rw [mul_comm]
      exact (div_le_iff₀ hκ).mp hs
    have h₀ : 0 ≤ lambda d.majorantModel Y :=
      (by norm_num : (0 : ℝ) ≤ 2).trans (d.activeMass_ge_two Y)
    have hh := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (lambda d.majorantModel Y))
    rw [one_mul, mul_assoc, Real.mul_self_sqrt h₀] at hh
    rw [← Real.sqrt_eq_rpow]
    linarith [mul_le_mul_of_nonneg_left hμ.1 hκ.le]
  · have hsplit : SplitMass d.P₀ (d.P 0) (δ / 2) := by
      rw [hall]
      exact splitMassOfLogLog hδ hm
    exact hl hB hi d (half_pos hδ) ((splitMeans d (half_pos hδ) hsplit).mono
      fun _ hy => hy.trans (min_le_left _ _))

end LambertDigits.Resonance.Lattice.Linear
