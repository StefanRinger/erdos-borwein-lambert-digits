import LambertDigits.Pairs.FixedGap.CappedPeriod
import LambertDigits.Pairs.FixedGap.MeanEstimates

/-! # Prime-power moduli needed by the fixed mark truncation -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: eq:sg-mark-split (Equation C.16), every fixed prime
power eventually belongs to Q and to the genuine λ²⁵ progression range. -/
theorem fixedPrimePowerAdmissible (p r : ℕ) (hp : p.Prime) :
    ∀ᶠ u : ℝ in atTop, p ^ r ∣ modelPeriod u ∧
      ((p ^ r : ℕ) : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 := by
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  filter_upwards [lambdaTendstoAtTop.eventually_ge_atTop (p : ℝ),
    lambdaTendstoAtTop.eventually_ge_atTop 1,
    lambdaTendstoAtTop.eventually_ge_atTop ((p ^ r : ℕ) : ℝ),
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop
      ((r : ℝ) * Real.log (p : ℝ)),
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 0]
      with u hpLam hlam hpower hnu hnu0
  change (r : ℝ) * Real.log (p : ℝ) ≤ Real.log (LambertDigits.Correlation.Interface.lam u) at hnu
  change 0 ≤ Real.log (LambertDigits.Correlation.Interface.lam u) at hnu0
  have hpSmall : p ∈ smallPrimes u := by
    have hpow : LambertDigits.Correlation.Interface.lam u ≤ LambertDigits.Correlation.Interface.lam u ^ 12 := by
      simpa only [pow_one] using pow_le_pow_right₀ hlam (by decide : 1 ≤ 12)
    have hpP : p ≤ primeCutoff u := by
      exact_mod_cast hpLam.trans (hpow.trans (Nat.le_ceil _))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  have hr : r ≤ valuationCap u p := by
    have hrR : (r : ℝ) ≤ 30 * Real.log (LambertDigits.Correlation.Interface.lam u) / Real.log (p : ℝ) := by
      apply (le_div_iff₀ hlogp).mpr
      nlinarith
    exact_mod_cast hrR.trans (Nat.le_ceil _)
  refine ⟨(pow_dvd_pow p hr).trans (capPowerDvdModelPeriod hpSmall), ?_⟩
  exact hpower.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hlam (by decide : 1 ≤ 25))

/-- Paper: eq:sg-mark-split (Equation C.16), all powers at the
fixed small-prime cut are admissible on one common eventual interval. -/
theorem fixedPrimePowersAdmissible (y r : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ p ∈ (range (y+1)).filter Nat.Prime,
      p ^ r ∣ modelPeriod u ∧ ((p ^ r : ℕ) : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 := by
  apply (eventually_all_finset _).mpr
  intro p hp
  exact fixedPrimePowerAdmissible p r (mem_filter.mp hp).2

/-- Paper: eq:sg-mark-split (Equation C.16), every square up to
the growing cutoff P fits both Q and λ²⁵ simultaneously. -/
theorem smallPrimeSquaresAdmissible :
    ∀ᶠ u : ℝ in atTop, ∀ p ∈ smallPrimes u,
      p ^ 2 ∣ modelPeriod u ∧ ((p ^ 2 : ℕ) : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 := by
  filter_upwards [lambdaTendstoAtTop.eventually_ge_atTop 4,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1] with u hlam hnu
  change 1 ≤ Real.log (LambertDigits.Correlation.Interface.lam u) at hnu
  intro p hp
  have hprime := (mem_filter.mp hp).2
  have hpP : p ≤ primeCutoff u := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
  have hpR : (p : ℝ) ≤ (primeCutoff u : ℝ) := by exact_mod_cast hpP
  have hlam1 : 1 ≤ LambertDigits.Correlation.Interface.lam u := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
  have hlog : Real.log (p : ℝ) ≤ 13 * Real.log (LambertDigits.Correlation.Interface.lam u) :=
    (Real.log_le_log (by exact_mod_cast hprime.pos) hpR).trans
      (logLogPrimeCutoffBounds hlam1 hnu).2.2
  have hcap : 2 ≤ valuationCap u p := by
    have hreal : (2 : ℝ) ≤ 30 * Real.log (LambertDigits.Correlation.Interface.lam u) / Real.log (p : ℝ) := by
      apply (le_div_iff₀ hlogp).mpr
      linarith
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  refine ⟨(pow_dvd_pow p hcap).trans (capPowerDvdModelPeriod hp), ?_⟩
  have hpBound := hpR.trans (primeCutoffBounds hlam1).2
  rw [Nat.cast_pow]
  calc
    (p : ℝ) ^ 2 ≤ (2 * LambertDigits.Correlation.Interface.lam u ^ 12) ^ 2 := by gcongr
    _ = 4 * LambertDigits.Correlation.Interface.lam u ^ 24 := by ring
    _ ≤ LambertDigits.Correlation.Interface.lam u * LambertDigits.Correlation.Interface.lam u ^ 24 :=
      mul_le_mul_of_nonneg_right hlam (by positivity)
    _ = LambertDigits.Correlation.Interface.lam u ^ 25 := by ring

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.smallPrimeSquaresAdmissible
