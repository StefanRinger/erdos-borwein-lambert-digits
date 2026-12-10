import LambertDigits.Foundations.Analytic.RealZeroScales
import LambertDigits.Normality.Divergence.ZeroClass

/-! # The real small-prime modulus and finite sieve errors at active scales -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence

/-- Paper: app:zero-blocks (Appendix F.4), the exact prime-power modulus.
-/
def realZeroSupportModulus (P : Set ℕ) (N : ℝ) : ℕ :=
  LambertDigits.Resonance.ZeroBlocks.supportModulus (realZeroSmallCutoff P N)

/-- Paper: app:zero-blocks (Appendix F.4), logarithmic upper bound for
the actual modulus, retaining the active mass in the exponent.
-/
theorem realZeroModulusLogBound (P : Set ℕ) (N : ℝ) :
    Real.log (realZeroSupportModulus P N : ℝ) ≤
      3 * Real.exp (2 * Real.sqrt (activeMass P N)) := by
  have hw := realZeroSmallCutoffPositive P N
  have hbound := (LambertDigits.Resonance.ZeroBlocks.exponentialSqrtCutoff_bounds
    ((by norm_num : (1 : ℝ) ≤ 2).trans (activeMass_ge_two P (N : ℝ)))).2
  calc
    _ ≤ 3 * (realZeroSmallCutoff P N : ℝ)^2 := LambertDigits.Resonance.ZeroBlocks.log_supportModulus_le hw
    _ ≤ 3 * (Real.exp (Real.sqrt (activeMass P N)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbound 2)
        (by norm_num)
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

/-- Paper: app:zero-blocks (Appendix F.4), the actual small-prime
modulus is N raised to a quantity tending to zero.
-/
theorem realZeroModulusLogRatioTendsto (P : Set ℕ) :
    Tendsto (fun N : ℝ => Real.log (realZeroSupportModulus P N : ℝ) /
      Real.log (N : ℝ)) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) (1 / 2 : ℝ) (by norm_num)
  have hlim := (he.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).const_mul 3
  simp only [Function.comp_apply, mul_zero] at hlim
  have hupper : ∀ᶠ N : ℝ in atTop,
      activeMass P N ≤ 2 * Real.log (Real.log N) := by
    simpa only [primeIndicatorMass_eq] using
      (LambertDigits.Pisot.Transfer.eventually_active_mass_le_two_log_log (primeIndicator P))
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg hN)
  filter_upwards [hupper,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 64,
    eventually_ge_atTop (2 : ℝ)] with N hupperN hscale hN
  change (64:ℝ)≤Real.log (Real.log N) at hscale
  have hN1 : (1 : ℝ) < N := by linarith
  have hlog := Real.log_pos hN1
  have hA0 : 0 ≤ activeMass P N :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (activeMass_ge_two P (N : ℝ))
  have hsqrt := Real.sqrt_nonneg (activeMass P N)
  have hsq := Real.sq_sqrt hA0
  have hscaleProduct : 0 ≤ Real.log (Real.log N) *
      (Real.log (Real.log N) - 32) := mul_nonneg (by linarith) (by linarith)
  have hexp : 2 * Real.sqrt (activeMass P N) - Real.log (Real.log N) ≤
      -(1 / 2 : ℝ) * Real.log (Real.log N) := by nlinarith
  calc
    _ ≤ 3 * Real.exp (2 * Real.sqrt (activeMass P N)) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (realZeroModulusLogBound P N) hlog.le
    _ = 3 * Real.exp (2 * Real.sqrt (activeMass P N) -
        Real.log (Real.log N)) := by
      rw [Real.exp_sub]
      have hh : Real.exp (Real.log (Real.log N)) = Real.log (N : ℝ) :=
        Real.exp_log hlog
      rw [hh]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

/-- Paper: app:zero-blocks (Appendix F.4), every fixed positive
subpower of N eventually bounds the actual modulus.
-/
theorem realZeroModulusSubpower (P : Set ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, (realZeroSupportModulus P N : ℝ) ≤ (N : ℝ) ^ ε := by
  filter_upwards [(realZeroModulusLogRatioTendsto P).eventually
    (gt_mem_nhds hε), eventually_ge_atTop (2 : ℝ)] with N hsmall hN
  have hN1 : (1 : ℝ) < N := by linarith
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hQ : (0 : ℝ) < realZeroSupportModulus P N := by
    exact_mod_cast LambertDigits.Resonance.ZeroBlocks.supportModulus_pos (realZeroSmallCutoff P N)
  have hlog := (div_lt_iff₀ (Real.log_pos hN1)).mp hsmall
  calc
    _ = Real.exp (Real.log (realZeroSupportModulus P N : ℝ)) := (Real.exp_log hQ).symm
    _ ≤ Real.exp (ε * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hlog.le
    _ = _ := by rw [Real.rpow_def_of_pos hN0]; congr 1; ring

/-- Paper: app:zero-blocks (Appendix F.4), the true site count plus
one has a fixed linear bound in the actual active mass.
-/
theorem realZeroSiteCountSuccessorBound (P : Set ℕ) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (N : ℝ) :
    (realZeroSiteCount P B η N : ℝ) + 1 ≤
      (4 / (η * Real.log (B : ℝ)) + 1) * activeMass P N := by
  have hlog : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hA := activeMass_ge_two P (N : ℝ)
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ 4 * activeMass P N / (η * Real.log (B : ℝ)) by positivity)
  change (realZeroSiteCount P B η N : ℝ) <
    4 * activeMass P N / (η * Real.log (B : ℝ)) + 1 at hceil
  have heq : 4 * activeMass P N / (η * Real.log (B : ℝ)) =
    (4 / (η * Real.log (B : ℝ))) * activeMass P N := by ring
  rw [heq] at hceil
  nlinarith

/-- Paper: lem:zero:laws (Lemma F.23), any fixed number of tuple
tests is absorbed by the true lower prime cutoff.
-/
theorem realZeroSitePowerDivCutoffTendsto {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Tendsto (fun N : ℝ => ((realZeroSiteCount P B η N : ℝ) + 1)^m /
      (realZeroSmallCutoff P N : ℝ)) atTop (𝓝 0) := by
  let C := 4 / (η * Real.log (B : ℝ)) + 1
  have hlog : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlim := (realActivePowerDivZeroCutoffTendsto hdiv m).const_mul (C^m)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_ hlim
  exact Eventually.of_forall (fun N => by
    calc
      _ ≤ (C * activeMass P N)^m / (realZeroSmallCutoff P N : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (realZeroSiteCountSuccessorBound P hB hη N) m) (Nat.cast_nonneg _)
      _ = _ := by rw [mul_pow]; ring)

#print axioms realZeroModulusLogBound
#print axioms realZeroModulusLogRatioTendsto
#print axioms realZeroModulusSubpower
#print axioms realZeroSiteCountSuccessorBound
#print axioms realZeroSitePowerDivCutoffTendsto

end LambertDigits.Foundations.Analytic
