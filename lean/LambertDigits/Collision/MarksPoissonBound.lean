import LambertDigits.Collision.MarksPoissonApproximation
import LambertDigits.Collision.MarksAutocorrelation
import LambertDigits.Collision.PeriodicPoissonLimit

/-!
# The actual marked Poisson limit

First K is fixed, and only then
X tends to infinity. The absolute weight mass is uniformly bounded,
so mark approximation costs O(1/K), and the empirical period error
costs O(q/u). The fixed period average subsequently converges to the
existing canonical mark density.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem periods_density_poisson_sum_eq (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (X u : ℝ) :
    periodsDensityPoissonSum K R γ X u =
      periodicPoissonKernelSum (marksAutocorrelation K R γ)
        (ModelImport.mean (twoShiftPrimeWindow X u)) (L₀ X) (H X) := by
  unfold periodsDensityPoissonSum periodicPoissonKernelSum
  apply sum_congr rfl
  intro b hb
  have ha : marksAutocorrelation K R γ (b : ℤ) =
      (periodicPairClassDensity K R γ b : ℂ) := by
    have hc : @Nat.count (fun n =>
        LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val ∧
        LambertDigits.Digits.Laws.periodicMark K (n + 1 + b) % 2 ^ R = γ.val.val)
        (fun n => Classical.propDecidable _) (LambertDigits.Digits.Laws.markPeriod K) =
        Nat.count (fun n =>
          LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val ∧
          LambertDigits.Digits.Laws.periodicMark K (n + 1 + b) % 2 ^ R = γ.val.val)
          (LambertDigits.Digits.Laws.markPeriod K) := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1 <;> ext n <;> simp only [mem_filter]
    simpa only [periodicPairClassDensity, hc, Complex.ofReal_div] using marks_autocorrelation_nat_count K R γ b
  rw [← ha]
  exact mul_comm _ _

theorem periods_density_poisson_sum_uniform (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖periodsDensityPoissonSum K R γ X u - (periodicClassDensity K R γ : ℂ) ^ 2 / 2‖ ≤ ε := by
  have hh := periodic_poisson_kernel_sum_uniform (LambertDigits.Digits.Laws.markPeriod_pos K)
    (marksAutocorrelation K R γ) (marks_autocorrelation_periodic K R γ)
    (marks_autocorrelation_norm_le_one K R γ) (marks_autocorrelation_even K R γ) ε hε
  filter_upwards [hh] with X hX
  intro u hu
  rw [periods_density_poisson_sum_eq]
  simpa only [marks_autocorrelation_mean] using hX u hu

/-- The positive marked Poisson value π_γ²/2, without an additional
literature or model assumption. The sole dependence on u is the explicit
middle prime sum; all limits are uniform over the u band. -/
theorem marks_poisson_sum_uniform (R : ℕ) (hR : 1 ≤ R)
    (γ : LambertDigits.Digits.Laws.OddResidue R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖marksPoissonSum R γ X u - (LambertDigits.Digits.Laws.elementaryMarkDensity R γ : ℂ) ^ 2 / 2‖ ≤ ε := by
  obtain ⟨C, hC, hweights⟩ := poisson_kernel_weight_norm_sum_bound
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have happrox : Tendsto (fun K : ℕ => (6 / (K : ℝ)) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop :
        Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop)).mul_const C
  have hdensity : Tendsto (fun K : ℕ =>
      |periodicClassDensity K R γ ^ 2 - LambertDigits.Digits.Laws.elementaryMarkDensity R γ ^ 2| / 2)
      atTop (𝓝 0) := by
    have hh := ((periodicClassDensity_sq_tendsto R hR γ).sub_const
      (LambertDigits.Digits.Laws.elementaryMarkDensity R γ ^ 2)).abs.div_const 2
    simpa only [sub_self, abs_zero, zero_div] using hh
  have hKevent : ∀ᶠ K : ℕ in atTop, 1 ≤ K ∧ (6 / (K : ℝ)) * C ≤ δ ∧
      |periodicClassDensity K R γ ^ 2 - LambertDigits.Digits.Laws.elementaryMarkDensity R γ ^ 2| / 2 ≤ δ := by
    filter_upwards [eventually_ge_atTop 1, happrox.eventually (ge_mem_nhds hδ),
      hdensity.eventually (ge_mem_nhds hδ)] with K hK h₁ h₂
    exact ⟨hK, h₁, h₂⟩
  obtain ⟨K, hK, hKapprox, hKdensity⟩ := hKevent.exists
  have hperiod : Tendsto (fun X : ℝ =>
      ((2 * (LambertDigits.Digits.Laws.markPeriod K : ℝ) + 1) / sqrt X) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop).mul_const C
  filter_upwards [periods_density_poisson_sum_uniform K R γ δ hδ,
    hperiod.eventually (ge_mem_nhds hδ), L₀_tendsto.eventually_ge_atTop 1,
    tendsto_sqrt_atTop.eventually_ge_atTop 1, eventually_H_le_sqrt]
    with X hmodel hqerror hL hsqrt hH
  intro u hu
  have hu1 : 1 ≤ u := hsqrt.trans hu.1
  have hup : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hsqrtp : 0 < sqrt X := lt_of_lt_of_le zero_lt_one hsqrt
  have hH' : (H X : ℝ) ≤ u := hH.trans hu.1
  have hw := hweights X u hL
  have he₁ : ‖marksPoissonSum R γ X u - periodicMarksPoissonSum K R γ X u‖ ≤ δ := by
    refine (marks_poisson_sum_periodic_error hK R γ hu1 hH').trans ?_
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans hKapprox
  have he₂ : ‖periodicMarksPoissonSum K R γ X u - periodsDensityPoissonSum K R γ X u‖ ≤ δ := by
    refine (periodic_marks_poisson_sum_density_error K R γ hu1).trans ?_
    calc
      _ ≤ ((2 * (LambertDigits.Digits.Laws.markPeriod K : ℝ) + 1) / u) * C :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ ((2 * (LambertDigits.Digits.Laws.markPeriod K : ℝ) + 1) / sqrt X) * C :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) hsqrtp hu.1) hC.le
      _ ≤ δ := hqerror
  have he₃ := hmodel u hu
  have he₄ : ‖(periodicClassDensity K R γ : ℂ) ^ 2 / 2 -
      (LambertDigits.Digits.Laws.elementaryMarkDensity R γ : ℂ) ^ 2 / 2‖ ≤ δ := by
    have he : (periodicClassDensity K R γ : ℂ) ^ 2 / 2 -
        (LambertDigits.Digits.Laws.elementaryMarkDensity R γ : ℂ) ^ 2 / 2 =
        (((periodicClassDensity K R γ ^ 2 - LambertDigits.Digits.Laws.elementaryMarkDensity R γ ^ 2) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hKdensity
  have h₁ := norm_sub_le_norm_sub_add_norm_sub
    (marksPoissonSum R γ X u) (periodicMarksPoissonSum K R γ X u)
    (periodsDensityPoissonSum K R γ X u)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub
    (periodsDensityPoissonSum K R γ X u) ((periodicClassDensity K R γ : ℂ) ^ 2 / 2)
    ((LambertDigits.Digits.Laws.elementaryMarkDensity R γ : ℂ) ^ 2 / 2)
  have h₃ := norm_sub_le_norm_sub_add_norm_sub
    (marksPoissonSum R γ X u) (periodsDensityPoissonSum K R γ X u)
    ((LambertDigits.Digits.Laws.elementaryMarkDensity R γ : ℂ) ^ 2 / 2)
  dsimp only [δ] at he₁ he₂ he₃ he₄
  linarith

#print axioms periods_density_poisson_sum_uniform
#print axioms marks_poisson_sum_uniform

end LambertDigits.Collision
