import LambertDigits.Collision.GlobalEvent
import LambertDigits.Arithmetic.Model.ClassesExceptions

/-!
# Uniform prime windows for the global good event

Mertens is applied with one fixed
threshold valid for every inner scale √X ≤ u ≤ X. The small prime part
needs only the coarser harmonic bound O(log λ), supplied by the
established theorem `small_prime_reciprocal_le`.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

/-- A common representation of the inner window endpoint. -/
theorem mean_bound_eq_exp (X : ℝ) {u : ℝ} (hu : 0 < u) :
    meanBound X u = exp (log u / lambda X ^ (4 : ℕ)) := by
  rw [meanBound, rpow_def_of_pos hu, div_eq_mul_inv]

/-- The lower window endpoint tends to infinity for every admissible inner
scale. Here λ(X) really remains tied to the outer X. -/
theorem mean_lower_bound_tendsto :
    Tendsto (fun X => exp (log X / (2 * lambda X ^ (4 : ℕ)))) atTop atTop := by
  apply tendsto_exp_atTop.comp
  have hh := ((tendsto_exp_div_pow_atTop 4).comp lambda_tendsto).atTop_div_const
    (by norm_num : (0 : ℝ) < 2)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  simp only [Function.comp_apply, lambda, exp_log (log_pos hX)]
  ring

/-- A common lower bound for all u in the integration band. -/
theorem mean_lower_bound_le {X u : ℝ} (hX : 0 < X) (hu : sqrt X ≤ u) :
    exp (log X / (2 * lambda X ^ (4 : ℕ))) ≤ meanBound X u := by
  have hsqrt : 0 < sqrt X := sqrt_pos.mpr hX
  have hu0 : 0 < u := hsqrt.trans_le hu
  rw [mean_bound_eq_exp X hu0]
  apply exp_le_exp.mpr
  have hlog := log_le_log hsqrt hu
  rw [log_sqrt hX.le] at hlog
  simpa only [div_div] using div_le_div_of_nonneg_right hlog
    (show 0 ≤ lambda X ^ (4 : ℕ) by positivity)

/-- The middle window ends no later than the sample scale. -/
theorem mean_bound_le_u {X u : ℝ} (hlam : 1 ≤ lambda X) (hu : 1 ≤ u) :
    meanBound X u ≤ u := by
  have hlam0 : 0 < lambda X := by linarith
  have hu0 : 0 < u := by linarith
  have hp : (1 : ℝ) ≤ lambda X ^ (4 : ℕ) := one_le_pow₀ hlam
  have hdiv : log u / lambda X ^ (4 : ℕ) ≤ log u := by
    apply (div_le_iff₀ (pow_pos hlam0 4)).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (log_nonneg hu)
  rw [mean_bound_eq_exp X hu0]
  simpa only [exp_log hu0] using exp_le_exp.mpr hdiv

/-- The exact size of the window after taking two logarithms. -/
theorem log_log_mean_bound {X u : ℝ} (hu : 1 < u) (hlam : 0 < lambda X) :
    log (log (meanBound X u)) = log (log u) - 4 * log (lambda X) := by
  rw [mean_bound_eq_exp X (by linarith), log_exp,
    log_div (log_pos hu).ne' (pow_ne_zero 4 hlam.ne'), log_pow]
  norm_num

/-- The Mertens difference over the upper window is uniformly O(log λ).
The same Mertens threshold is used for every u. -/
theorem restPrimeWindow_uniform :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u →
      primeWindow (meanBound X u) (3 * u) ≤ 6 * log (lambda X) := by
  obtain ⟨V, hV, hM⟩ := mertens_window_threshold 1 (by norm_num)
  filter_upwards [mean_lower_bound_tendsto.eventually_ge_atTop V,
    tendsto_sqrt_atTop.eventually_ge_atTop 3,
    lambda_tendsto.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp lambda_tendsto).eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with X hlow hsqrt hlam hnu hX
  intro u hu
  have hu3 : 3 ≤ u := hsqrt.trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 < u := by linarith
  have hlam0 : 0 < lambda X := by linarith
  have horder : meanBound X u ≤ 3 * u :=
    (mean_bound_le_u hlam (by linarith)).trans (by linarith)
  have hm := hM (meanBound X u) (3 * u)
    (hlow.trans (mean_lower_bound_le hX hu)) horder
  rw [log_log_mean_bound hu1 hlam0] at hm
  have hlog3 : log 3 ≤ log u := log_le_log (by norm_num) hu3
  have hlogup : log (3 * u) ≤ 2 * log u := by
    rw [log_mul (by norm_num : (3 : ℝ) ≠ 0) hu0.ne']
    linarith
  have hup : log (log (3 * u)) ≤ log (log u) + log 2 := by
    have hh := log_le_log (log_pos (by linarith : 1 < 3 * u)) hlogup
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (log_pos hu1).ne'] at hh
    linarith
  have htwo : log 2 ≤ 1 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hh := (abs_le.mp hm).2
  change 1 ≤ log (lambda X) at hnu
  linarith

/-- The two outer prime windows are counted only once. The upper bound may
allow them to overlap, so no ordering P≤T is required here. -/
theorem outside_prime_sum_le_split (X u : ℝ) :
    outsidePrimeSum X u ≤ (∑ p ∈ (P X).primesLE, (p : ℝ)⁻¹) +
      primeWindow (meanBound X u) (3 * u) := by
  let S : Finset ℕ := (⌊3 * u⌋₊).primesLE
  have hsplit :
      (∑ p ∈ S.filter (fun p => p ∈ outsidePrimes X u), (p : ℝ)⁻¹) ≤
      (∑ p ∈ S.filter (fun p => p ≤ P X), (p : ℝ)⁻¹) +
      ∑ p ∈ S.filter (fun p : ℕ => meanBound X u < (p : ℝ)), (p : ℝ)⁻¹ := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    by_cases hlo : p ≤ P X <;> by_cases hhi : meanBound X u < (p : ℝ) <;>
      simp [outsidePrimes, hlo, hhi]
  have hsub : S.filter (fun p => p ≤ P X) ⊆ (P X).primesLE := by
    intro p hp
    have hh := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hh.2, (Nat.mem_primesLE.mp hh.1).2⟩
  exact hsplit.trans (add_le_add
    (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹)
      hsub (fun p _ _ => by positivity)) (le_refl _))

/-- The complete uniform O(log λ) bound in the moment of the good event. -/
theorem outside_prime_sum_uniform :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u →
      outsidePrimeSum X u ≤ 20 * log (lambda X) := by
  filter_upwards [restPrimeWindow_uniform, lambda_tendsto.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp lambda_tendsto).eventually_ge_atTop 1]
    with X hrest hlam hnu
  intro u hu
  have hsmall : (∑ p ∈ (P X).primesLE, (p : ℝ)⁻¹) ≤ 14 * log (lambda X) :=
    LambertDigits.Arithmetic.Model.PaperArray.small_prime_reciprocal_le X hlam hnu
  exact (outside_prime_sum_le_split X u).trans (by linarith [hrest u hu])

/-- Eventually, the entire gap set lies within every inner scale. -/
theorem H_div_sqrt_tendsto : Tendsto (fun X => (H X : ℝ) / sqrt X) atTop (𝓝 0) := by
  have hlog : Tendsto (fun X : ℝ => 2 * (log X ^ (2 : ℕ) / sqrt X)) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    simpa only [rpow_ofNat, sqrt_eq_rpow, mul_zero] using hh.const_mul 2
  apply squeeze_zero'
    (Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _)) ?_ hlog
  filter_upwards [eventually_H_le_two_sq, eventually_gt_atTop (1 : ℝ),
    lambda_tendsto.eventually_ge_atTop 0] with X hH hX hlam
  have hll : lambda X ≤ log X := log_le_self (log_pos hX).le
  have hpow : lambda X ^ (2 : ℕ) ≤ log X ^ (2 : ℕ) := by gcongr
  calc
    (H X : ℝ) / sqrt X ≤ (2 * log X ^ (2 : ℕ)) / sqrt X :=
      div_le_div_of_nonneg_right (hH.trans (by linarith)) (sqrt_nonneg X)
    _ = _ := by ring

theorem eventually_H_le_sqrt : ∀ᶠ X : ℝ in atTop, (H X : ℝ) ≤ sqrt X := by
  filter_upwards [H_div_sqrt_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ)] with X hh hX
  exact (div_le_one (sqrt_pos.mpr hX)).mp hh.le

/-- Exactly the rate of the summed source endpoint boundary. -/
theorem H_sq_div_sqrt_tendsto :
    Tendsto (fun X => (H X : ℝ) ^ (2 : ℕ) / sqrt X) atTop (𝓝 0) := by
  have hlog : Tendsto (fun X : ℝ => 4 * (log X ^ (4 : ℕ) / sqrt X)) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop 4
      (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    simpa only [rpow_ofNat, sqrt_eq_rpow, mul_zero] using hh.const_mul 4
  apply squeeze_zero'
    (Eventually.of_forall fun X => div_nonneg (sq_nonneg _) (sqrt_nonneg _)) ?_ hlog
  filter_upwards [eventually_H_le_two_sq, eventually_gt_atTop (1 : ℝ),
    lambda_tendsto.eventually_ge_atTop 0] with X hH hX hlam
  have hll : lambda X ≤ log X := log_le_self (log_pos hX).le
  have hpow : lambda X ^ (2 : ℕ) ≤ log X ^ (2 : ℕ) := by gcongr
  have hHlog : (H X : ℝ) ≤ 2 * log X ^ (2 : ℕ) := hH.trans (by linarith)
  have hsq : (H X : ℝ) ^ (2 : ℕ) ≤ 4 * log X ^ (4 : ℕ) := by
    calc
      (H X : ℝ) ^ (2 : ℕ) ≤ (2 * log X ^ (2 : ℕ)) ^ (2 : ℕ) := by gcongr
      _ = _ := by ring
  calc
    (H X : ℝ) ^ (2 : ℕ) / sqrt X ≤ (4 * log X ^ (4 : ℕ)) / sqrt X :=
      div_le_div_of_nonneg_right hsq (sqrt_nonneg X)
    _ = _ := by ring

#print axioms mean_lower_bound_tendsto
#print axioms restPrimeWindow_uniform
#print axioms outside_prime_sum_uniform
#print axioms eventually_H_le_sqrt
#print axioms H_sq_div_sqrt_tendsto

end LambertDigits.Collision
