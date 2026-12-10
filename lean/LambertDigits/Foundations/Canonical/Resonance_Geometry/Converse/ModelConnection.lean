import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ModelComparison

/-! # Actual model approximation from numerical size conditions

The only inputs are growth and finite arithmetic window conditions.
The vanishing TV statement is proved from the already closed uniform
theorem on the very same complete Fin-indexed count source.
-/

namespace LambertDigits.Resonance.Geometry.Converse

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
noncomputable section

namespace ExponentialData

variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

/-- Pure numerical and arithmetic conditions for the proved model theorem. -/
structure NumericalModelConditions (xi : ℕ → ℝ) : Prop where
  scale_large : Tendsto (fun Y => (C.scale Y : ℝ)) atTop atTop
  xi_large : Tendsto xi atTop atTop
  xi_upper : ∀ᶠ Y in atTop, xi Y ≤ 2 * log (log (C.scale Y : ℝ))
  modulus_pos : ∀ᶠ Y in atTop, 0 < C.Q Y
  modulus_small : ∀ᶠ Y in atTop, (C.Q Y : ℝ) ≤ (C.scale Y : ℝ) ^ (1 / 8 : ℝ)
  dimension_small : ∀ᶠ Y in atTop, ((C.D Y * (C.J Y + 1) + 1 : ℕ) : ℝ) ≤ xi Y ^ 3
  prime_window : ∀ᶠ Y in atTop, ∀ p ∈ C.primes Y,
    p.Prime ∧ xi Y ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ (C.scale Y : ℝ) ^ ((xi Y ^ 4)⁻¹) ∧ p.Coprime (C.Q Y)

theorem meanTV_nonneg (Y : ℕ) : 0 ≤ C.meanTV Y := by
  unfold meanTV countableTV
  positivity

/-- Uniform over every original residue, before taking the residue mean. -/
theorem actual_model_bound_eventually (xi : ℕ → ℝ)
    (h : C.NumericalModelConditions xi) :
    ∀ᶠ Y in atTop, ∀ s : Fin (C.Q Y),
      countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s.val)
        (C.reference Y) ≤ 4 / xi Y ^ 4 := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hm⟩ := ModelComparison.fullCounts_model_uniform
  filter_upwards [h.scale_large.eventually_ge_atTop N₀, h.xi_large.eventually_ge_atTop xi₀,
    h.xi_upper, h.modulus_pos, h.modulus_small, h.dimension_small, h.prime_window]
      with Y hN hxi hlog hQ hQS hR hP
  intro s
  exact hm (C.scale Y) (xi Y) hN hxi hlog (C.Q Y) hQ hQS
    (C.D Y * (C.J Y + 1) + 1) (C.primes Y) hR hP s

theorem meanTV_bound_eventually (xi : ℕ → ℝ)
    (h : C.NumericalModelConditions xi) :
    ∀ᶠ Y in atTop, C.meanTV Y ≤ 4 / xi Y ^ 4 := by
  filter_upwards [C.actual_model_bound_eventually xi h, h.modulus_pos] with Y hb hQ
  unfold meanTV
  have hs : (∑ s ∈ range (C.Q Y),
      countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s) (C.reference Y)) ≤
      ∑ _s ∈ range (C.Q Y), 4 / xi Y ^ 4 := by
    apply sum_le_sum
    intro s hs
    exact hb ⟨s, mem_range.mp hs⟩
  have hh := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (C.Q Y) : (0 : ℝ) ≤ C.Q Y)
  have hQr : (C.Q Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hQr] using hh

/-- The current model contract is discharged by actual arithmetic scales;
no total-variation convergence is assumed. -/
theorem model_approximation_of_numerical_scales (xi : ℕ → ℝ)
    (h : C.NumericalModelConditions xi) : C.modelApproximation := by
  have he : Tendsto (fun Y => 4 / xi Y ^ 4) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp h.xi_large)).const_mul 4
    simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using hh
  exact squeeze_zero' (Eventually.of_forall C.meanTV_nonneg)
    (C.meanTV_bound_eventually xi h) he

#print axioms actual_model_bound_eventually
#print axioms meanTV_bound_eventually
#print axioms model_approximation_of_numerical_scales

end ExponentialData
end
end LambertDigits.Resonance.Geometry.Converse
