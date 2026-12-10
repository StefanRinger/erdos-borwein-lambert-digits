import LambertDigits.Pisot.Transfer.ActiveModel

/-! # Existence of the actual active Poisson model

All uniform side conditions from are proved from active prime divergence
and the concrete scales already checked.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

theorem eventually_active_model_primes_conditions {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ p ∈ activeModelPrimes f Y,
      p.Prime ∧ activeMass f Y ^ (12 : ℕ) < (p : ℝ) ∧
        (p : ℝ) ≤ activeN f Y ^ ((activeMass f Y ^ (4 : ℕ))⁻¹) ∧
        p.Coprime (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) := by
  filter_upwards [eventually_active_d_le_mass hdiv,
    eventually_gt_atTop (0 : ℝ)] with Y hD hY p hp
  have hU0 : 0 ≤ activeWindowUpper f Y :=
    (Real.rpow_pos_of_pos (active_n_pos f hY) _).le
  obtain ⟨hprime, hupper, hlower, _hactive⟩ :=
    (mem_active_window_primes hU0 p).mp hp
  have hA1 : 1 ≤ activeMass f Y := by linarith [active_mass_ge_two f Y]
  have hA12 : activeMass f Y ≤ activeMass f Y ^ (12 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hA1 (by decide : 1 ≤ 12)
  have hDp : activeD f Y < p := by
    have h := (hD.trans hA12).trans_lt hlower
    exact_mod_cast h
  exact ⟨hprime, hlower, hupper, prime_coprime_framework_modulus hprime hDp⟩

/-- The fully colored integer coupling, with error 4/A^4 and independent
of every subsequent partition shift. -/
theorem eventually_active_model {f : ℕ → ℤ} {C c : ℝ}
    (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)),
      Nonempty (LambertDigits.Sieve.PrimeClasses.IntegerColorModelCoupling
        (activeN f Y) (activeMass f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y))
        (activeShifts f c Y) (activeModelPrimes f Y)
        (activePrimeColor f C hbound Y) s) := by
  obtain ⟨N₀, xi₀, _hN₀, _hxi₀, hmodel⟩ := LambertDigits.Sieve.model_lemma26_integer_colored
  filter_upwards [(active_n_tendsto hdiv).eventually_ge_atTop N₀,
    (active_mass_tendsto_at_top hdiv).eventually_ge_atTop xi₀,
    eventually_active_mass_le_two_log_log_n f,
    eventually_active_modulus_le hdiv,
    eventually_active_shifts_card hc hdiv,
    eventually_active_shifts_diameter hc hdiv,
    eventually_active_model_primes_conditions hdiv]
    with Y hN hA hupper hQ hcard hdiam hprime
  exact hmodel (activeN f Y) (activeMass f Y) hN hA hupper
    (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y))
    (LambertDigits.Foundations.Entropy.framework_modulus_pos (activeD f Y)) hQ
    (activeShifts f c Y) (activeModelPrimes f Y) hcard hdiam hprime
    ↥(primeValueAlphabet C) (activePrimeColor f C hbound Y)

/-- The error term of the actual model, without factors for classes or
offsets. -/
theorem active_model_error {f : ℕ → ℤ} {C c Y : ℝ}
    {hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C}
    {s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y))}
    (K : LambertDigits.Sieve.PrimeClasses.IntegerColorModelCoupling
      (activeN f Y) (activeMass f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y))
      (activeShifts f c Y) (activeModelPrimes f Y)
      (activePrimeColor f C hbound Y) s) :
    K.law.eventMass (fun nz =>
      LambertDigits.Sieve.PrimeClasses.fullColorCount
        (activeShifts f c Y) (activeModelPrimes f Y)
        (activePrimeColor f C hbound Y) nz.1 ≠ nz.2) ≤
      4 / activeMass f Y ^ (4 : ℕ) := K.error

#print axioms eventually_active_model
#print axioms active_model_error

end LambertDigits.Pisot.Transfer
