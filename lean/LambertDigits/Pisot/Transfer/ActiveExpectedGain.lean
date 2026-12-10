import LambertDigits.Pisot.Transfer.ActiveRecord
import LambertDigits.Pisot.Transfer.AdditiveWordAtoms

/-! # The actual mean gain in the encoded joint source

The full source remains the coupling. Only its proved Poisson marginals
are used for the central retention gain. Candidate counting and all
rounding and loss rates have already been proved.
-/

noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Sieve.PrimeClasses LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

def activeGainMean (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c β : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (W : Fin (frameworkModulus (activeD f Y)) → ℕ → ℕ) : ℝ :=
  (∑ s : Fin (frameworkModulus (activeD f Y)), ∑' ω : ℕ,
    activeMassNat f C c hbound Y s ω *
      activeGainNat f C hC c Y s (W s ω)
        (activeEtaNat f C hC c β Y s (W s ω) (activeZStarNat f C c Y s ω))) /
    (frameworkModulus (activeD f Y) : ℝ)

theorem active_gain_per_class {f : ℕ → ℤ} {C c β Y : ℝ} (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hmu : 36 ≤ activeModelMass f C hC Y) (hnu : 0 < activePoissonNu f C hC Y)
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y)
    (s : Fin (frameworkModulus (activeD f Y)))
    (hK : Nonempty (activeCoupling f C c hbound Y s)) (W : ℕ → ℕ) :
    ((activeCandidates f C hC β Y s).card : ℝ) *
      (1 - 1 / activePoissonNu f C hC Y ^ (2 : ℕ)) *
      (log (sqrt (activeModelMass f C hC Y) / 6) / log 2) ≤
      ∑' ω : ℕ, activeMassNat f C c hbound Y s ω *
        activeGainNat f C hC c Y s (W ω)
          (activeEtaNat f C hC c β Y s (W ω) (activeZStarNat f C c Y s ω)) := by
  have h := poisson_candidates_gain_expectation
    (activeMassNat f C c hbound Y s) (active_mass_nat_has_sum f C c hbound Y s)
    (fun ω t => ((activeSourcesCode f C c Y).decode ω).2 (t, activePivotColor f C hC Y))
    hmu hnu (activeCandidates f C hC β Y s) (activeCandidatesOffset f c Y s)
    (active_candidates_offset_inj_on hL hfit) (fun t _ n => ?_)
  · simpa only [active_gain_nat_at_source, activeRecordCoordinates] using h
  · rw [active_model_coordinate f C c hbound Y s hK,
      active_pivot_color_mean_eq f C hC hbound Y]

theorem active_gain_mean_lower {f : ℕ → ℤ} {C c β Y : ℝ} (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hmu : 36 ≤ activeModelMass f C hC Y) (hnu : 1 ≤ activePoissonNu f C hC Y)
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y)
    (hK : ∀ s : Fin (frameworkModulus (activeD f Y)), Nonempty (activeCoupling f C c hbound Y s))
    (W : Fin (frameworkModulus (activeD f Y)) → ℕ → ℕ) :
    ((dilations (activeD f Y)).card : ℝ) * (activeBlockCount f C hC β Y : ℝ) *
      (1 - 1 / ((activeL0 f Y : ℝ) * Roughness.rho (frameworkPrimes (activeD f Y)))) *
      (1 - 1 / activePoissonNu f C hC Y ^ (2 : ℕ)) *
      (log (sqrt (activeModelMass f C hC Y) / 6) / log 2) ≤
        activeGainMean f C hC c β hbound Y W := by
  let loss := 1 - 1 / activePoissonNu f C hC Y ^ (2 : ℕ)
  let gain := log (sqrt (activeModelMass f C hC Y) / 6) / log 2
  have hloss : 0 ≤ loss := by
    have hsquare : 1 ≤ activePoissonNu f C hC Y ^ (2 : ℕ) := by nlinarith
    have hh : 1 / activePoissonNu f C hC Y ^ (2 : ℕ) ≤ 1 :=
      (div_le_one (by positivity)).mpr hsquare
    dsimp [loss]
    linarith
  have hgain : 0 ≤ gain := by
    simpa only [poissonPivotGain, Nat.cast_one, one_mul] using poisson_pivot_gain_nonneg hmu 1
  have hsum : (∑ s : Fin (frameworkModulus (activeD f Y)),
      ((activeCandidates f C hC β Y s).card : ℝ) * loss * gain) ≤
      ∑ s : Fin (frameworkModulus (activeD f Y)), ∑' ω : ℕ,
        activeMassNat f C c hbound Y s ω *
          activeGainNat f C hC c Y s (W s ω)
            (activeEtaNat f C hC c β Y s (W s ω) (activeZStarNat f C c Y s ω)) := by
    apply sum_le_sum
    intro s _
    exact active_gain_per_class hC hbound hmu (by linarith) hL hfit s (hK s) (W s)
  have hc := mul_le_mul_of_nonneg_right (active_candidates_expectation (C := C) (hC := hC) (β := β) hL)
    (mul_nonneg hloss hgain)
  calc
    _ = (((dilations (activeD f Y)).card : ℝ) * (activeBlockCount f C hC β Y : ℝ) *
        (1 - 1 / ((activeL0 f Y : ℝ) * Roughness.rho (frameworkPrimes (activeD f Y))))) *
          (loss * gain) := by dsimp [loss, gain]; ring
    _ ≤ ((∑ s : Fin (frameworkModulus (activeD f Y)),
        ((activeCandidates f C hC β Y s).card : ℝ)) / (frameworkModulus (activeD f Y) : ℝ)) *
          (loss * gain) := hc
    _ = (∑ s : Fin (frameworkModulus (activeD f Y)),
        ((activeCandidates f C hC β Y s).card : ℝ) * loss * gain) /
          (frameworkModulus (activeD f Y) : ℝ) := by
      rw [← sum_mul, ← sum_mul]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

theorem active_gain_rate_mul_size {f : ℕ → ℤ} {C β Y : ℝ} (hC : 1 ≤ C)
    (hβ : 1 < β) (hL : 0 < activeL0 f Y) (hell : 0 < activeEll f Y) :
    activeGainRate f C hC β Y *
      (((dilations (activeD f Y)).card : ℝ) * activeEll f Y) * logb 2 β =
    ((dilations (activeD f Y)).card : ℝ) * (activeBlockCount f C hC β Y : ℝ) *
      (1 - 1 / ((activeL0 f Y : ℝ) * Roughness.rho (frameworkPrimes (activeD f Y)))) *
      (1 - 1 / activePoissonNu f C hC Y ^ (2 : ℕ)) *
      (log (sqrt (activeModelMass f C hC Y) / 6) / log 2) := by
  have alg (B L E R S g M h : ℝ) (hL : L ≠ 0) (hE : E ≠ 0) (hh : h ≠ 0) :
      ((B * L / E) * R * S * (g / (L * h))) * (M * E) * h = M * B * R * S * g := by
    field_simp
    <;> ring
  have hlen : (((activeK f C hC β Y + activeL0 f Y : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (show activeK f C hC β Y + activeL0 f Y ≠ 0 by omega)
  have hellR : (activeEll f Y : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hell
  have hlog : logb 2 β ≠ 0 := by
    rw [Real.logb]
    exact div_ne_zero (log_pos hβ).ne' (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold activeGainRate
  convert alg (activeBlockCount f C hC β Y)
    ((activeK f C hC β Y + activeL0 f Y : ℕ) : ℝ) (activeEll f Y)
    (1 - 1 / ((activeL0 f Y : ℝ) * Roughness.rho (frameworkPrimes (activeD f Y))))
    (1 - 1 / activePoissonNu f C hC Y ^ (2 : ℕ))
    (logb 2 (sqrt (activeModelMass f C hC Y) / 6))
    ((dilations (activeD f Y)).card) (logb 2 β) hlen hellR hlog using 1
  simp only [Real.logb]

theorem eventually_active_gain_mean_rate {f : ℕ → ℤ} {C c β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ W : Fin (frameworkModulus (activeD f Y)) → ℕ → ℕ,
      activeGainRate f C hC β Y *
        (((dilations (activeD f Y)).card : ℝ) * activeEll f Y) * logb 2 β ≤
        activeGainMean f C hC c β hbound Y W := by
  filter_upwards [(active_model_mass_tendsto hC hbound hdiv).eventually_ge_atTop 36,
    (active_poisson_nu_tendsto hC hbound hdiv).eventually_ge_atTop 1,
    (active_l0_tendsto hdiv).eventually_gt_atTop 0,
    (active_ell_tendsto hdiv).eventually_gt_atTop 0,
    eventually_active_boundaries_fit hβ hC hbound hdiv,
    eventually_active_model hc hbound hdiv] with Y hmu hnu hL hell hfit hK W
  rw [active_gain_rate_mul_size hC hβ hL hell]
  exact active_gain_mean_lower hC hbound hmu hnu hL hfit hK W

def activeGainError (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (β Y : ℝ) : ℝ :=
  |1 - activeGainRate f C hC β Y|

theorem active_gain_error_tendsto {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activeGainError f C hC β) atTop (𝓝 0) := by
  change Tendsto (fun Y => |1 - activeGainRate f C hC β Y|) atTop (𝓝 0)
  simpa only [sub_self, abs_zero] using
    ((active_gain_rate_tendsto hβ hC hbound hdiv).const_sub 1).abs

theorem eventually_active_gain_mean_framework {f : ℕ → ℤ} {C c β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ W : Fin (frameworkModulus (activeD f Y)) → ℕ → ℕ,
      (1 - activeGainError f C hC β Y) *
        (((dilations (activeD f Y)).card : ℝ) * activeEll f Y) * logb 2 β ≤
        activeGainMean f C hC c β hbound Y W := by
  filter_upwards [eventually_active_gain_mean_rate hβ hC hc hbound hdiv] with Y hY W
  have hr : 1 - activeGainError f C hC β Y ≤ activeGainRate f C hC β Y := by
    have hh := le_abs_self (1 - activeGainRate f C hC β Y)
    dsimp only [activeGainError]
    linarith
  have hlog : 0 ≤ logb 2 β := by
    rw [Real.logb]
    exact div_nonneg (log_pos hβ).le (log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (by positivity)) hlog).trans (hY W)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.active_gain_per_class
#print axioms LambertDigits.Pisot.Transfer.eventually_active_gain_mean_framework
#print axioms LambertDigits.Pisot.Transfer.active_gain_error_tendsto
