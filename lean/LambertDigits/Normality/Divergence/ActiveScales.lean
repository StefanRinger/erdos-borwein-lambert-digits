import LambertDigits.Normality.Divergence.Class
import LambertDigits.Pisot.Transfer.ActiveScaleBounds

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: par:orders, indicator used to instantiate
    the existing active-prime scale.
-/
def primeIndicator (P : Set ℕ) (n : ℕ) : ℤ :=
  if n ∈ P then 1 else 0

/-- Paper: par:orders, exact active-set identity.
-/
@[simp] theorem primeIndicator_ne_zero (P : Set ℕ) (p : ℕ) :
    primeIndicator P p ≠ 0 ↔ p ∈ P := by
  by_cases hp : p ∈ P <;> simp [primeIndicator, hp]

/-- Paper: par:orders, identity including the initial two.
-/
theorem primeIndicatorMass_eq (P : Set ℕ) (Y : ℝ) :
    LambertDigits.Pisot.Transfer.activeMass (primeIndicator P) Y = activeMass P Y := by
  simp only [LambertDigits.Pisot.Transfer.activeMass, LambertDigits.Pisot.Transfer.activePrimes,
    activeMass, LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum,
    primeIndicator_ne_zero]

/-- Paper: sec:frame (Section 2), prime-supported reciprocal function. -/
theorem primeIndicatorReciprocals_eq {P : Set ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) :
    LambertDigits.Averages.activePrimeReciprocals (primeIndicator P) =
      P.indicator (fun p : ℕ => (p : ℝ)⁻¹) := by
  funext p
  by_cases hp : p ∈ P
  · simp [LambertDigits.Averages.activePrimeReciprocals,
      primeIndicator, hp, hP p hp, Set.indicator, one_div]
  · simp [LambertDigits.Averages.activePrimeReciprocals,
      primeIndicator, hp, Set.indicator, one_div]

/-- Paper: sec:frame (Section 2), equivalence with the existing
    /divergence criterion, with no density parameter.
-/
theorem primeIndicator_divergence_iff {P : Set ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) :
    LambertDigits.Pisot.Geometry.ActivePrimeDivergence (primeIndicator P) ↔
      ActivePrimeDivergence P := by
  rw [LambertDigits.Pisot.Geometry.active_prime_divergence_iff_preparation]
  change (¬ Summable
    (LambertDigits.Averages.activePrimeReciprocals (primeIndicator P))) ↔
      ActivePrimeDivergence P
  rw [primeIndicatorReciprocals_eq hP,
    activePrimeDivergence_iff_not_summable hP]
  have hsub : Summable (fun p : P => (1 : ℝ) / (p.val : ℝ)) ↔
      Summable (P.indicator (fun p : ℕ => (p : ℝ)⁻¹)) := by
    simpa only [one_div, Function.comp_def] using
      (summable_subtype_iff_indicator
        (s := P) (f := fun p : ℕ => (p : ℝ)⁻¹))
  exact not_congr hsub.symm

namespace MStarDataDiv

variable {a : ℕ}

/-- Paper: par:orders, actual active scale.
-/
abbrev activeScale (d : MStarDataDiv a) (Y : ℝ) : ℝ :=
  activeMass d.P₀ Y

/-- Paper: par:orders, logarithm of the active scale.
-/
abbrev activeNu (d : MStarDataDiv a) (Y : ℝ) : ℝ :=
  LambertDigits.Pisot.Transfer.activeNu (primeIndicator d.P₀) Y

/-- Paper: par:orders, actual integer dilation cutoff.
-/
abbrev activeDilation (d : MStarDataDiv a) (Y : ℝ) : ℕ :=
  LambertDigits.Pisot.Transfer.activeD (primeIndicator d.P₀) Y

/-- Paper: par:orders, actual real sample size D Y.
-/
abbrev activeSampleSize (d : MStarDataDiv a) (Y : ℝ) : ℝ :=
  LambertDigits.Pisot.Transfer.activeN (primeIndicator d.P₀) Y

/-- Paper: par:orders, open lower prime boundary.
-/
abbrev activeWindowLower (d : MStarDataDiv a) (Y : ℝ) : ℝ :=
  LambertDigits.Pisot.Transfer.activeWindowLower (primeIndicator d.P₀) Y

/-- Paper: par:orders, closed upper prime boundary.
-/
abbrev activeWindowUpper (d : MStarDataDiv a) (Y : ℝ) : ℝ :=
  LambertDigits.Pisot.Transfer.activeWindowUpper (primeIndicator d.P₀) Y

/-- Paper: par:orders, the actual finite active window.
-/
abbrev activeWindowPrimes (d : MStarDataDiv a) (Y : ℝ) : Finset ℕ :=
  LambertDigits.Pisot.Transfer.activeWindowPrimes (primeIndicator d.P₀)
    (d.activeWindowLower Y) (d.activeWindowUpper Y)

/-- Paper: par:orders, full reciprocal mass of the window.
-/
abbrev activeWindowMass (d : MStarDataDiv a) (Y : ℝ) : ℝ :=
  LambertDigits.Pisot.Transfer.activeWindowMass (primeIndicator d.P₀)
    (d.activeWindowLower Y) (d.activeWindowUpper Y)

/-- Paper: par:orders, word length floor(A squared).
-/
def activeWordLength (d : MStarDataDiv a) (Y : ℝ) : ℕ :=
  ⌊d.activeScale Y ^ (2 : ℕ)⌋₊

/-- Paper: par:orders, integer sample size at an integer
    output scale; no floor of the product is substituted.
-/
def activeSampleSizeNat (d : MStarDataDiv a) (Y : ℕ) : ℕ :=
  d.activeDilation (Y : ℝ) * Y

/-- Paper: par:orders, divergence input for the core.
-/
theorem activeIndicator_divergence (d : MStarDataDiv a) :
    LambertDigits.Pisot.Geometry.ActivePrimeDivergence (primeIndicator d.P₀) :=
  (primeIndicator_divergence_iff d.P₀_prime).mpr d.active_divergence

/-- Paper: par:orders, positivity at every real scale.
-/
theorem activeScale_ge_two (d : MStarDataDiv a) (Y : ℝ) :
    2 ≤ d.activeScale Y := activeMass_ge_two d.P₀ Y

/-- Paper: par:orders, denominator positivity.
-/
theorem activeScale_pos (d : MStarDataDiv a) (Y : ℝ) :
    0 < d.activeScale Y :=
  lt_of_lt_of_le (by norm_num) (d.activeScale_ge_two Y)

/-- Paper: par:orders, literal definition of nu.
-/
theorem activeNu_eq (d : MStarDataDiv a) (Y : ℝ) :
    d.activeNu Y = Real.log (d.activeScale Y) := by
  exact congrArg Real.log (primeIndicatorMass_eq d.P₀ Y)

/-- Paper: par:orders, literal definition of D.
-/
theorem activeDilation_eq (d : MStarDataDiv a) (Y : ℝ) :
    d.activeDilation Y = ⌊Real.exp (Real.sqrt (d.activeNu Y))⌋₊ := rfl

/-- Paper: par:orders, literal definition of N.
-/
theorem activeSampleSize_eq (d : MStarDataDiv a) (Y : ℝ) :
    d.activeSampleSize Y = (d.activeDilation Y : ℝ) * Y := rfl

/-- Paper: par:orders, literal lower prime boundary.
-/
theorem activeWindowLower_eq (d : MStarDataDiv a) (Y : ℝ) :
    d.activeWindowLower Y = d.activeScale Y ^ (12 : ℕ) := by
  change LambertDigits.Pisot.Transfer.activeMass (primeIndicator d.P₀) Y ^ (12 : ℕ) = _
  rw [primeIndicatorMass_eq]

/-- Paper: par:orders, literal upper prime boundary.
-/
theorem activeWindowUpper_eq (d : MStarDataDiv a) (Y : ℝ) :
    d.activeWindowUpper Y =
      d.activeSampleSize Y ^ ((d.activeScale Y ^ (4 : ℕ))⁻¹) := by
  change d.activeSampleSize Y ^
    ((LambertDigits.Pisot.Transfer.activeMass (primeIndicator d.P₀) Y ^ (4 : ℕ))⁻¹) = _
  rw [primeIndicatorMass_eq]

/-- Paper: par:orders, literal definition of mu.
-/
theorem activeWindowMass_eq_sum_inv (d : MStarDataDiv a) (Y : ℝ) :
    d.activeWindowMass Y =
      ∑ p ∈ d.activeWindowPrimes Y, (p : ℝ)⁻¹ := rfl

/-- Paper: par:orders, exact finite filter at both boundaries.
-/
theorem activeWindowPrimes_eq_filter (d : MStarDataDiv a) (Y : ℝ) :
    d.activeWindowPrimes Y =
      (((⌊d.activeWindowUpper Y⌋₊).primesLE.filter
        (fun p => p ∈ d.P₀)).filter
        (fun p => ⌊d.activeScale Y ^ (12 : ℕ)⌋₊ < p)) := by
  change (⌊d.activeWindowUpper Y⌋₊).primesLE.filter
    (fun p : ℕ => d.activeWindowLower Y < (p : ℝ) ∧
      primeIndicator d.P₀ p ≠ 0) = _
  ext p
  simp only [Finset.mem_filter, primeIndicator_ne_zero,
    activeWindowLower_eq]
  have hL : 0 ≤ d.activeScale Y ^ (12 : ℕ) :=
    pow_nonneg (d.activeScale_pos Y).le _
  rw [Nat.floor_lt hL]
  constructor
  · rintro ⟨hp, hlow, hactive⟩
    exact ⟨⟨hp, hactive⟩, hlow⟩
  · rintro ⟨⟨hp, hactive⟩, hlow⟩
    exact ⟨hp, hlow, hactive⟩

/-- Paper: par:orders, nonnegative actual upper boundary.
-/
theorem activeWindowUpper_nonneg (d : MStarDataDiv a) {Y : ℝ}
    (hY : 0 ≤ Y) : 0 ≤ d.activeWindowUpper Y := by
  rw [activeWindowUpper_eq, activeSampleSize_eq]
  exact Real.rpow_nonneg
    (mul_nonneg (Nat.cast_nonneg _) hY) _

/-- Paper: par:orders, the precise open/closed real window.
-/
theorem mem_activeWindowPrimes (d : MStarDataDiv a) {Y : ℝ}
    (hY : 0 ≤ Y) (p : ℕ) :
    p ∈ d.activeWindowPrimes Y ↔
      Nat.Prime p ∧ p ∈ d.P₀ ∧
      d.activeScale Y ^ (12 : ℕ) < (p : ℝ) ∧
      (p : ℝ) ≤ d.activeSampleSize Y ^
        ((d.activeScale Y ^ (4 : ℕ))⁻¹) := by
  change p ∈ LambertDigits.Pisot.Transfer.activeWindowPrimes (primeIndicator d.P₀)
    (d.activeWindowLower Y) (d.activeWindowUpper Y) ↔ _
  rw [LambertDigits.Pisot.Transfer.mem_active_window_primes
      (d.activeWindowUpper_nonneg hY) p,
    primeIndicator_ne_zero, activeWindowLower_eq, activeWindowUpper_eq]
  constructor
  · rintro ⟨hp, hupper, hlower, hactive⟩
    exact ⟨hp, hactive, hlower, hupper⟩
  · rintro ⟨hp, hactive, hlower, hupper⟩
    exact ⟨hp, hupper, hlower, hactive⟩

/-- Paper: par:orders, nonnegative true window mass.
-/
theorem activeWindowMass_nonneg (d : MStarDataDiv a) (Y : ℝ) :
    0 ≤ d.activeWindowMass Y :=
  LambertDigits.Pisot.Transfer.active_window_mass_nonneg _ _ _

/-- Paper: par:orders, unbounded active scale.
-/
theorem activeScale_tendsto (d : MStarDataDiv a) :
    Tendsto d.activeScale atTop atTop :=
  activeMass_tendsto_atTop d.active_divergence

/-- Paper: par:orders, unbounded logarithmic scale.
-/
theorem activeNu_tendsto (d : MStarDataDiv a) :
    Tendsto d.activeNu atTop atTop :=
  LambertDigits.Pisot.Transfer.active_nu_tendsto d.activeIndicator_divergence

/-- Paper: par:orders, positive integer dilation cutoff.
-/
theorem activeDilation_pos (d : MStarDataDiv a) (Y : ℝ) :
    0 < d.activeDilation Y := LambertDigits.Pisot.Transfer.active_d_pos _ _

/-- Paper: par:orders, unbounded integer dilation cutoff.
-/
theorem activeDilation_tendsto (d : MStarDataDiv a) :
    Tendsto d.activeDilation atTop atTop :=
  LambertDigits.Pisot.Transfer.active_d_tendsto d.activeIndicator_divergence

/-- Paper: par:orders, unbounded actual sample size.
-/
theorem activeSampleSize_tendsto (d : MStarDataDiv a) :
    Tendsto d.activeSampleSize atTop atTop :=
  LambertDigits.Pisot.Transfer.active_n_tendsto d.activeIndicator_divergence

/-- Paper: par:orders, unbounded multiplicative word length.
-/
theorem activeWordLength_tendsto (d : MStarDataDiv a) :
    Tendsto d.activeWordLength atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      d.activeScale_tendsto)

/-- Paper: par:orders, the floor changes no leading scale.
-/
theorem activeWordLength_ratio_tendsto_one (d : MStarDataDiv a) :
    Tendsto (fun Y : ℝ =>
      (d.activeWordLength Y : ℝ) / d.activeScale Y ^ (2 : ℕ))
      atTop (𝓝 1) := by
  exact tendsto_nat_floor_div_atTop.comp
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      d.activeScale_tendsto)

/-- Paper: par:orders, upper scale bound from all primes.
-/
theorem eventually_activeScale_le_two_log_log (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop,
      d.activeScale Y ≤ 2 * Real.log (Real.log Y) := by
  simpa only [primeIndicatorMass_eq] using
    LambertDigits.Pisot.Transfer.eventually_active_mass_le_two_log_log (primeIndicator d.P₀)

/-- Paper: par:orders, dilation is at most the active scale.
-/
theorem eventually_activeDilation_le_scale (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop, (d.activeDilation Y : ℝ) ≤ d.activeScale Y := by
  simpa only [primeIndicatorMass_eq] using
    LambertDigits.Pisot.Transfer.eventually_active_d_le_mass d.activeIndicator_divergence

/-- Paper: par:orders, the actual window is ordered.
-/
theorem eventually_activeWindow_ordered (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop, d.activeWindowLower Y ≤ d.activeWindowUpper Y :=
  LambertDigits.Pisot.Transfer.eventually_active_window_ge_lower d.activeIndicator_divergence

/-- Paper: par:orders, the true window lies below Y.
-/
theorem eventually_activeWindowUpper_le_scale (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop, d.activeWindowUpper Y ≤ Y :=
  LambertDigits.Pisot.Transfer.eventually_active_window_upper_le_y d.activeIndicator_divergence

/-- Paper: par:orders, the lower prime boundary diverges.
-/
theorem activeWindowLower_tendsto (d : MStarDataDiv a) :
    Tendsto d.activeWindowLower atTop atTop :=
  LambertDigits.Pisot.Transfer.active_window_lower_tendsto d.activeIndicator_divergence

/-- Paper: par:orders, the upper prime boundary diverges.
-/
theorem activeWindowUpper_tendsto (d : MStarDataDiv a) :
    Tendsto d.activeWindowUpper atTop atTop :=
  LambertDigits.Pisot.Transfer.active_window_upper_tendsto d.activeIndicator_divergence

/-- Paper: par:orders, the true window carries half
    the active scale eventually, without a density hypothesis.
-/
theorem eventually_activeWindowMass_bounds (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop,
      d.activeScale Y / 2 ≤ d.activeWindowMass Y ∧
      d.activeWindowMass Y ≤ d.activeScale Y := by
  simpa only [activeScale, activeWindowMass, activeWindowLower,
    activeWindowUpper, primeIndicatorMass_eq] using
    LambertDigits.Pisot.Transfer.eventually_active_window_mass_half d.activeIndicator_divergence

/-- Paper: par:orders, the true active window loses
    at most 16 log(A) plus a constant.
-/
theorem activeWindowMass_error (d : MStarDataDiv a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      |d.activeWindowMass Y - d.activeScale Y| ≤
        16 * d.activeNu Y + C := by
  obtain ⟨C₀, hC₀, hLoss⟩ :=
    LambertDigits.Pisot.Transfer.exists_eventually_active_window_loss
      d.activeIndicator_divergence
  have hLoss' : ∀ᶠ Y : ℝ in atTop,
      d.activeScale Y - 2 - d.activeWindowMass Y ≤
        16 * d.activeNu Y + C₀ := by
    simpa only [activeScale, activeWindowMass, activeWindowLower,
      activeWindowUpper, activeNu, LambertDigits.Pisot.Transfer.activeNu,
      primeIndicatorMass_eq] using hLoss
  refine ⟨C₀ + 2, by linarith, ?_⟩
  filter_upwards [hLoss', d.eventually_activeWindowMass_bounds]
    with Y hLossY hBounds
  rw [abs_of_nonpos (sub_nonpos.mpr hBounds.2)]
  linarith

/-- Paper: par:orders, literal logarithmic error form.
-/
theorem activeWindowMass_error_log (d : MStarDataDiv a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      |d.activeWindowMass Y - d.activeScale Y| ≤
        16 * Real.log (d.activeScale Y) + C := by
  simpa only [activeNu_eq] using d.activeWindowMass_error

/-- Paper: par:orders, the normalized active mean
    converges to one for every divergent active set.
-/
theorem activeWindowMass_ratio_tendsto_one (d : MStarDataDiv a) :
    Tendsto (fun Y : ℝ => d.activeWindowMass Y / d.activeScale Y)
      atTop (𝓝 1) := by
  obtain ⟨C, _hC, hError⟩ := d.activeWindowMass_error
  have hLog : Tendsto (fun Y : ℝ => d.activeNu Y / d.activeScale Y)
      atTop (𝓝 0) := by
    simpa only [activeNu_eq, Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        d.activeScale_tendsto
  have hConst : Tendsto (fun Y : ℝ => C / d.activeScale Y)
      atTop (𝓝 0) := d.activeScale_tendsto.const_div_atTop C
  have hSum : Tendsto (fun Y : ℝ =>
      16 * (d.activeNu Y / d.activeScale Y) + C / d.activeScale Y)
      atTop (𝓝 0) := by
    simpa using (hLog.const_mul (16 : ℝ)).add hConst
  have hQuot : Tendsto (fun Y : ℝ =>
      (16 * d.activeNu Y + C) / d.activeScale Y)
      atTop (𝓝 0) :=
    hSum.congr (fun Y => by ring)
  have hLower : Tendsto (fun Y : ℝ =>
      1 - (16 * d.activeNu Y + C) / d.activeScale Y)
      atTop (𝓝 1) := by
    simpa only [sub_zero] using hQuot.const_sub (1 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hLower tendsto_const_nhds
  · filter_upwards [hError] with Y hErrorY
    have hA := d.activeScale_pos Y
    have hBound : d.activeScale Y - (16 * d.activeNu Y + C) ≤
        d.activeWindowMass Y := by
      have h := (abs_le.mp hErrorY).1
      linarith
    have h := div_le_div_of_nonneg_right hBound hA.le
    rw [sub_div, div_self hA.ne'] at h
    exact h
  · filter_upwards [d.eventually_activeWindowMass_bounds] with Y hBounds
    exact (div_le_one (d.activeScale_pos Y)).mpr hBounds.2

/-- Paper: par:orders, unbounded true Poisson mean.
-/
theorem activeWindowMass_tendsto (d : MStarDataDiv a) :
    Tendsto d.activeWindowMass atTop atTop := by
  have hHalf : Tendsto (fun Y : ℝ => d.activeScale Y / 2)
      atTop atTop :=
    d.activeScale_tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  apply tendsto_atTop_mono' atTop ?_ hHalf
  filter_upwards [d.eventually_activeWindowMass_bounds] with Y hBounds
  exact hBounds.1

/-- Paper: par:orders, exact real/integer sample-size identity.
-/
@[simp] theorem activeSampleSizeNat_cast (d : MStarDataDiv a) (Y : ℕ) :
    (d.activeSampleSizeNat Y : ℝ) = d.activeSampleSize (Y : ℝ) := by
  simp only [activeSampleSizeNat, Nat.cast_mul, activeSampleSize,
    LambertDigits.Pisot.Transfer.activeN, activeDilation]

/-- Paper: par:orders, integer samples tend to infinity.
-/
theorem activeSampleSizeNat_tendsto (d : MStarDataDiv a) :
    Tendsto d.activeSampleSizeNat atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  simpa only [activeSampleSizeNat_cast, Function.comp_def] using
    d.activeSampleSize_tendsto.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Paper: par:orders, error on every integer output scale.
-/
theorem activeWindowMass_error_nat (d : MStarDataDiv a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
      |d.activeWindowMass (Y : ℝ) - d.activeScale (Y : ℝ)| ≤
        16 * Real.log (d.activeScale (Y : ℝ)) + C := by
  obtain ⟨C, hC, hBound⟩ := d.activeWindowMass_error_log
  exact ⟨C, hC,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBound⟩

/-- Paper: par:orders, normalized mean at every integer scale.
-/
theorem activeWindowMass_ratio_nat_tendsto_one (d : MStarDataDiv a) :
    Tendsto (fun Y : ℕ =>
      d.activeWindowMass (Y : ℝ) / d.activeScale (Y : ℝ))
      atTop (𝓝 1) :=
  d.activeWindowMass_ratio_tendsto_one.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Paper: par:orders, exact integer-sample window.
-/
theorem mem_activeWindowPrimes_nat (d : MStarDataDiv a) (Y p : ℕ) :
    p ∈ d.activeWindowPrimes (Y : ℝ) ↔
      Nat.Prime p ∧ p ∈ d.P₀ ∧
      d.activeScale (Y : ℝ) ^ (12 : ℕ) < (p : ℝ) ∧
      (p : ℝ) ≤ (d.activeSampleSizeNat Y : ℝ) ^
        ((d.activeScale (Y : ℝ) ^ (4 : ℕ))⁻¹) := by
  rw [activeSampleSizeNat_cast]
  exact d.mem_activeWindowPrimes (Nat.cast_nonneg Y) p

end MStarDataDiv
end LambertDigits.Normality.Divergence
