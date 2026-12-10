import LambertDigits.Pisot.Transfer.ActiveScaleBounds

/-!
# The actual first moment of the strongly additive prime part

Truncation connects the finite prefix bound to the previously checked
Lambert prefix bound. Summability of the full active prime sum is not required.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

def activeFiniteCoefficients (f : ℕ → ℤ) (X q : ℕ) : ℤ :=
  if q ∈ activePrimes f (X : ℝ) then f q else 0

theorem active_finite_coefficients_summable (f : ℕ → ℤ) (X : ℕ) :
    Summable (fun q : ℕ => |(activeFiniteCoefficients f X q : ℝ)| / q) := by
  apply summable_of_ne_finset_zero (s := activePrimes f (X : ℝ))
  intro q hq
  simp [activeFiniteCoefficients, hq]

theorem active_finite_coefficients_mass {f : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (X : ℕ) :
    LambertDigits.Averages.reciprocalCoeffMass (activeFiniteCoefficients f X) ≤
      C * (activeMass f (X : ℝ) - 2) := by
  unfold LambertDigits.Averages.reciprocalCoeffMass
  rw [tsum_eq_sum (s := activePrimes f (X : ℝ))
    (fun q hq => by simp [activeFiniteCoefficients, hq])]
  calc
    _ ≤ ∑ p ∈ activePrimes f (X : ℝ), C * (p : ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have hpP := ((mem_active_primes (by positivity : (0 : ℝ) ≤ X) p).mp hp).1
      simp only [activeFiniteCoefficients, if_pos hp]
      simpa only [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right (hbound p hpP) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = _ := by rw [← mul_sum]; simp only [activeMass, add_sub_cancel_left]

/-- On a fixed positive prefix, finite active divisor coefficients recover
the actual strongly additive companion exactly. -/
theorem active_finite_coefficients_lambert {f : ℕ → ℤ} {X n : ℕ}
    (hn : 1 ≤ n) (hnX : n ≤ X) :
    LambertDigits.Averages.lambertDivisorSum (activeFiniteCoefficients f X) n =
      LambertDigits.Averages.stronglyAdditiveCompanion f n := by
  rw [← LambertDigits.Averages.lambertDivisorSum_primePartCoefficients f n]
  unfold LambertDigits.Averages.lambertDivisorSum
  apply sum_congr rfl
  intro q hq
  have hqX : q ≤ X := (Nat.le_of_dvd hn (Nat.mem_divisors.mp hq).1).trans hnX
  by_cases hqP : q.Prime
  · by_cases hfq : f q = 0
    · simp [activeFiniteCoefficients, LambertDigits.Averages.primePartCoefficients, hqP, hfq]
    · have hqa : q ∈ activePrimes f (X : ℝ) :=
        (mem_active_primes (by positivity : (0 : ℝ) ≤ X) q).mpr
          ⟨hqP, by exact_mod_cast hqX, hfq⟩
      simp [activeFiniteCoefficients, LambertDigits.Averages.primePartCoefficients, hqP, hqa]
  · have hqa : q ∉ activePrimes f (X : ℝ) := by
      intro hqa
      exact hqP ((mem_active_primes (by positivity : (0 : ℝ) ≤ X) q).mp hqa).1
    simp [activeFiniteCoefficients, LambertDigits.Averages.primePartCoefficients, hqP, hqa]

/-- The active-prime first moment on every genuine integer prefix. -/
theorem sum_abs_stronglyAdditiveCompanion_le {f : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, |(LambertDigits.Averages.stronglyAdditiveCompanion f n : ℝ)| ≤
      C * X * (activeMass f (X : ℝ) - 2) := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 X,
        |(LambertDigits.Averages.lambertDivisorSum (activeFiniteCoefficients f X) n : ℝ)| := by
      apply sum_congr rfl
      intro n hn
      rw [active_finite_coefficients_lambert (mem_Icc.mp hn).1 (mem_Icc.mp hn).2]
    _ ≤ (X : ℝ) * LambertDigits.Averages.reciprocalCoeffMass (activeFiniteCoefficients f X) :=
      LambertDigits.Averages.sum_abs_lambertDivisorSum_le (active_finite_coefficients_summable f X) X
    _ ≤ (X : ℝ) * (C * (activeMass f (X : ℝ) - 2)) :=
      mul_le_mul_of_nonneg_left (active_finite_coefficients_mass hbound X) (Nat.cast_nonneg X)
    _ = _ := by ring

theorem active_window_mass_zero (f : ℕ → ℤ) (Y : ℝ) :
    activeWindowMass f 0 Y = activeMass f Y - 2 := by
  have heq : activeWindowPrimes f 0 Y = activePrimes f Y := by
    ext p
    simp only [activeWindowPrimes, activePrimes, mem_filter]
    constructor
    · rintro ⟨hp, _, hf⟩
      exact ⟨hp, hf⟩
    · rintro ⟨hp, hf⟩
      exact ⟨hp, by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos, hf⟩
  simp only [activeWindowMass, heq, activeMass, add_sub_cancel_left]

theorem active_mass_difference_le {f : ℕ → ℤ} {X Y : ℝ}
    (hY : 0 ≤ Y) (hYX : Y ≤ X) :
    activeMass f X - activeMass f Y ≤ LambertDigits.Arithmetic.Model.primeWindow Y X := by
  have h := (active_window_loss f (L := 0) (by norm_num) hY hYX).2
  rw [active_window_mass_zero] at h
  have hz : LambertDigits.Arithmetic.Model.primeReciprocal 0 = 0 := by
    simp [LambertDigits.Arithmetic.Model.primeReciprocal, PrimeGapNormality.Prime.mertensPrimeReciprocalSum]
  rw [hz, zero_add] at h
  linarith

theorem active_mass_mono (f : ℕ → ℤ) : Monotone (activeMass f) := by
  intro X Y hXY
  have hsub : activePrimes f X ⊆ activePrimes f Y := by
    intro p hp
    obtain ⟨hp, hf⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.primesLE_mono (Nat.floor_mono hXY) hp, hf⟩
  have hsum := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ => (p : ℝ)⁻¹) (fun p _ _ => by positivity)
  dsimp only [activeMass]
  linarith

/-- Enlarging the genuine sample range to 4N costs only a constant of
active reciprocal mass. -/
theorem eventually_active_mass_four_n_le {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop,
      activeMass f (4 * activeN f Y) ≤ activeMass f Y + Real.log 3 + 1 := by
  obtain ⟨X₀, hX₀, hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  filter_upwards [eventually_active_d_le_y hdiv, eventually_ge_atTop X₀,
    eventually_ge_atTop (4 : ℝ)] with Y hD hY0 hY4
  have hY1 : 1 < Y := by linarith
  have hY : 0 < Y := by linarith
  have hN := active_n_pos f hY
  have hlow : Y ≤ 4 * activeN f Y := by linarith [y_le_active_n f hY.le]
  have hN2 : activeN f Y ≤ Y ^ (2 : ℕ) := by
    simpa only [activeN, pow_two] using mul_le_mul_of_nonneg_right hD hY.le
  have hhigh : 4 * activeN f Y ≤ Y ^ (3 : ℕ) := by
    nlinarith [mul_nonneg (sq_nonneg Y) (sub_nonneg.mpr hY4)]
  have hlog : Real.log (4 * activeN f Y) ≤ 3 * Real.log Y := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity : 0 < 4 * activeN f Y) hhigh
  have hlog0 : 0 < Real.log (4 * activeN f Y) := Real.log_pos (hY1.trans_le hlow)
  have hloglog := Real.log_le_log hlog0 hlog
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.log_pos hY1).ne'] at hloglog
  have hwindow := (abs_le.mp (hM Y (4 * activeN f Y) hY0 hlow)).2
  have hdiff := active_mass_difference_le (f := f) hY.le hlow
  linarith

theorem eventually_active_mass_four_n_le_double {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, activeMass f (4 * activeN f Y) ≤ 2 * activeMass f Y := by
  filter_upwards [eventually_active_mass_four_n_le hdiv,
    (active_mass_tendsto_at_top hdiv).eventually_ge_atTop (Real.log 3 + 1)] with Y hsum hA
  linarith

/-- The exact coefficient prefix used in bilateral truncation has O_C(NA)
mass, even when the active prime sum diverges arbitrarily slowly. -/
theorem eventually_sum_abs_companion_four_N_le {f : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop,
      ∑ n ∈ Finset.Icc 1 ⌊4 * activeN f Y⌋₊,
        |(LambertDigits.Averages.stronglyAdditiveCompanion f n : ℝ)| ≤
          8 * C * activeN f Y * activeMass f Y := by
  filter_upwards [eventually_active_mass_four_n_le_double hdiv,
    eventually_gt_atTop (0 : ℝ)] with Y hA hY
  have hN := active_n_pos f hY
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 4 * activeN f Y)
  have hAX := (active_mass_mono f hfloor).trans hA
  have hmass0 : 0 ≤ activeMass f (⌊4 * activeN f Y⌋₊ : ℝ) - 2 :=
    sub_nonneg.mpr (active_mass_ge_two f _)
  calc
    _ ≤ C * (⌊4 * activeN f Y⌋₊ : ℝ) *
        (activeMass f (⌊4 * activeN f Y⌋₊ : ℝ) - 2) :=
      sum_abs_stronglyAdditiveCompanion_le hbound _
    _ ≤ C * (4 * activeN f Y) * (2 * activeMass f Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfloor hC) (by linarith)
        hmass0 (by positivity)
    _ = _ := by ring

#print axioms sum_abs_stronglyAdditiveCompanion_le
#print axioms eventually_sum_abs_companion_four_N_le

end LambertDigits.Pisot.Transfer
