import LambertDigits.Collision.PoissonDifference
import LambertDigits.Collision.GlobalMertens
import LambertDigits.Collision.TwoShiftModel

/-!
# Uniform Poisson tail on the actual model windows

The mean comes literally from the
two-shift coupling. Its upper bound is obtained from the full prime
reciprocal sum; the tail needs neither an asymptotic identification
µ∼λ nor a local limit theorem.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

/-- The ordinary Mertens limit suffices for the upper order of magnitude. -/
theorem primeReciprocal_eventually_le_two_lambda :
    ∀ᶠ X : ℝ in atTop, primeReciprocal X ≤ 2 * lambda X := by
  obtain ⟨B, hB⟩ := exists_tendsto_primeReciprocal_sub_log_log
  filter_upwards [hB.eventually (ge_mem_nhds (show B < B + 1 by linarith)),
    lambda_tendsto.eventually_ge_atTop (B + 1)] with X hM hlam
  change primeReciprocal X - lambda X ≤ B + 1 at hM
  linarith

/-- Embedding the actual model mean in the prime reciprocal sum up to X. -/
theorem two_shift_mean_le_prime_reciprocal {X u : ℝ}
    (hlam : 1 ≤ lambda X) (hu : 1 ≤ u) (huX : u ≤ X) :
    ModelImport.mean (twoShiftPrimeWindow X u) ≤ primeReciprocal X := by
  have hX : 0 ≤ X := (show 0 ≤ u by linarith).trans huX
  have hsub : twoShiftPrimeWindow X u ⊆ (⌊X⌋₊).primesLE := by
    intro p hp
    have hmem := two_shift_prime_window_mem (show 0 ≤ u by linarith) hp
    refine Nat.mem_primesLE.mpr ⟨?_, hmem.1⟩
    apply (Nat.le_floor_iff hX).mpr
    have hpT : (p : ℝ) ≤ meanBound X u := hmem.2.2.1
    exact hpT.trans ((mean_bound_le_u hlam hu).trans huX)
  unfold ModelImport.mean primeReciprocal PrimeGapNormality.Prime.mertensPrimeReciprocalSum
  simp only [one_div]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)

/-- An upper mean bound for all inner scales and gaps. -/
theorem two_shift_mean_uniform_le_two_lambda :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ModelImport.mean (twoShiftPrimeWindow X u) ≤ 2 * lambda X := by
  filter_upwards [primeReciprocal_eventually_le_two_lambda,
    lambda_tendsto.eventually_ge_atTop 1, tendsto_sqrt_atTop.eventually_ge_atTop 1]
    with X hprime hlam hsqrt
  intro u hu
  exact (two_shift_mean_le_prime_reciprocal hlam (hsqrt.trans hu.1) hu.2).trans hprime

/-- A concrete rate for every mean at most Mλ; H is ceil(λ²). -/
theorem poisson_difference_tail_le_scale_rate {X μ M : ℝ}
    (hlam : 1 ≤ lambda X) (hM : 0 ≤ M) (hμ : 0 ≤ μ) (hμM : μ ≤ M * lambda X) :
    poissonDifferenceTail μ ((H X : ℝ) / 2) ≤ 8 * M / lambda X ^ (3 : ℕ) := by
  have hlam0 : 0 < lambda X := by linarith
  have hH : lambda X ^ (2 : ℕ) ≤ (H X : ℝ) := Nat.le_ceil _
  have hH0 : (0 : ℝ) < H X := (sq_pos_of_pos hlam0).trans_le hH
  have hHsq : lambda X ^ (4 : ℕ) ≤ (H X : ℝ) ^ (2 : ℕ) := by
    calc
      lambda X ^ (4 : ℕ) = (lambda X ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ ≤ _ := by gcongr
  calc
    poissonDifferenceTail μ ((H X : ℝ) / 2) ≤ 8 * μ / (H X : ℝ) ^ (2 : ℕ) :=
      poisson_difference_tail_half_le hμ hH0
    _ ≤ 8 * (M * lambda X) / (H X : ℝ) ^ (2 : ℕ) :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ 8 * (M * lambda X) / lambda X ^ (4 : ℕ) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlam0 4) hHsq
    _ = 8 * M / lambda X ^ (3 : ℕ) := by
      field_simp
      <;> ring

theorem poisson_difference_scale_rate_tendsto (M : ℝ) :
    Tendsto (fun X => 8 * M / lambda X ^ (3 : ℕ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp lambda_tendsto)

/-- Exactly the actual Poisson coordinates of the model coupling have
a vanishing tail simultaneously on all inner scales. -/
theorem two_shift_poisson_tail_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      poissonDifferenceTail (ModelImport.mean (twoShiftPrimeWindow X u))
        ((H X : ℝ) / 2) ≤ ε := by
  filter_upwards [two_shift_mean_uniform_le_two_lambda,
    lambda_tendsto.eventually_ge_atTop 1,
    (poisson_difference_scale_rate_tendsto 2).eventually (ge_mem_nhds hε)]
    with X hμ hlam hrate
  intro u hu
  exact (poisson_difference_tail_le_scale_rate hlam (by norm_num : (0 : ℝ) ≤ 2)
    (ModelImport.mean_nonneg _) (hμ u hu)).trans hrate

#print axioms two_shift_mean_uniform_le_two_lambda
#print axioms poisson_difference_tail_le_scale_rate
#print axioms two_shift_poisson_tail_uniform

end LambertDigits.Collision
