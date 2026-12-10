import LambertDigits.Profiles.Adaptive.WindowMertens
import LambertDigits.Profiles.Adaptive.PrimeSubsetMoment

/-! # The omitted prime mass in the literal window -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:window (Lemma F.31(b)), the actual omitted small primes.
-/
def omittedPrimes (Y : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊Y ^ (1 / 3 : ℝ)⌋₊) \ primeWindow Y

/-- Paper: lem:window (Lemma F.31(b)), their actual reciprocal mass.
-/
def omittedPrimeMass (Y : ℝ) : ℝ :=
  ∑ p ∈ omittedPrimes Y, (p : ℝ)⁻¹

/-- Paper: lem:window (Lemma F.31(b)), exact subtraction of the window mass.
-/
theorem omittedPrimeMassEq {Y : ℝ}
    (hsub : primeWindow Y ⊆ Nat.primesLE ⌊Y ^ (1 / 3 : ℝ)⌋₊) :
    omittedPrimeMass Y = LambertDigits.Arithmetic.Model.primeReciprocal (Y ^ (1 / 3 : ℝ)) - mu Y := by
  simpa only [omittedPrimeMass, omittedPrimes, LambertDigits.Arithmetic.Model.primeReciprocal,
    PrimeGapNormality.Prime.mertensPrimeReciprocalSum, mu] using
    Finset.sum_sdiff_eq_sub (f := fun p : ℕ => (p : ℝ)⁻¹) hsub

/-- Paper: lem:window (Lemma F.31(b)), the uniform O(nu) omitted prime mass.
-/
theorem omittedPrimeMassBoundEventually :
    ∀ᶠ Y : ℝ in atTop, omittedPrimeMass Y ≤ 21 * nu Y := by
  obtain ⟨b, hb⟩ := LambertDigits.Arithmetic.Model.mertens_threshold
  obtain ⟨X₀, hX₀, hM⟩ := hb 1 (by norm_num)
  have hx : Tendsto (fun Y : ℝ => Y ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  filter_upwards [primeWindowBelowCubeRootEventually, muDeviationEventually,
    hx.eventually_ge_atTop X₀,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop (b + 1),
    eventually_ge_atTop (1 : ℝ)] with Y hsub hmu hx hnu hY
  have hx2 : 2 ≤ Y ^ (1 / 3 : ℝ) := hX₀.trans hx
  have hxy : Y ^ (1 / 3 : ℝ) ≤ Y :=
    Real.rpow_le_self_of_one_le hY (by norm_num)
  have hlog : log (log (Y ^ (1 / 3 : ℝ))) ≤ lambda Y :=
    log_le_log (log_pos (by linarith)) (log_le_log (by linarith) hxy)
  have hupper := (abs_le.mp (hM (Y ^ (1 / 3 : ℝ)) hx)).2
  rw [omittedPrimeMassEq hsub]
  linarith [hmu.2.1]

/-- Paper: lem:window (Lemma F.31(c)), the exact prime-subset moment specializes
to the omitted set without adding any independence hypothesis.
-/
theorem omittedPrimeExponentialMoment (Y : ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (3 / 2 : ℝ) ^
      restrictedPrimeCount (omittedPrimes Y : Set ℕ) n) ≤
      (N : ℝ) * exp (omittedPrimeMass Y / 2 + 9) := by
  have hmass : (∑ p ∈ N.primesLE,
      if p ∈ (omittedPrimes Y : Set ℕ) then 1 / (2 * (p : ℝ)) else 0) ≤
        omittedPrimeMass Y / 2 := by
    rw [← sum_filter]
    calc
      _ ≤ ∑ p ∈ omittedPrimes Y, 1 / (2 * (p : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg
          (by intro p hp; exact (mem_filter.mp hp).2)
          (by intro p _ _; positivity)
      _ = omittedPrimeMass Y / 2 := by
        simp only [omittedPrimeMass, div_eq_mul_inv, mul_inv_rev, sum_mul]
        ring
  apply (restrictedPrimeCountExponentialMoment (omittedPrimes Y : Set ℕ) N).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  apply exp_le_exp.mpr
  convert! add_le_add hmass (le_refl (9 : ℝ)) using 1
  congr 1
  apply sum_congr rfl
  intro p hp
  by_cases hm : p ∈ omittedPrimes Y <;> simp [hm]

end LambertDigits.Profiles.Adaptive.Window
#print axioms LambertDigits.Profiles.Adaptive.Window.omittedPrimeMassEq
#print axioms LambertDigits.Profiles.Adaptive.Window.omittedPrimeMassBoundEventually
#print axioms LambertDigits.Profiles.Adaptive.Window.omittedPrimeExponentialMoment
