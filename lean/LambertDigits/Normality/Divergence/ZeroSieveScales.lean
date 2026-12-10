import LambertDigits.Normality.Divergence.ZeroScales
import LambertDigits.Normality.Divergence.ZeroClass

/-! # The real small-prime modulus and finite sieve errors at active scales -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: app:zero-blocks (Appendix F.4), the exact prime-power modulus.
-/
def zeroSupportModulus (P : Set ℕ) (N : ℕ) : ℕ :=
  LambertDigits.Resonance.ZeroBlocks.supportModulus (zeroSmallCutoff P N)

/-- Paper: app:zero-blocks (Appendix F.4), logarithmic upper bound for
the actual modulus, retaining the active mass in the exponent.
-/
theorem log_zeroSupportModulus_bound (P : Set ℕ) (N : ℕ) :
    Real.log (zeroSupportModulus P N : ℝ) ≤
      3 * Real.exp (2 * Real.sqrt (activeMass P (N : ℝ))) := by
  have hw := zeroSmallCutoff_pos P N
  have hbound := (LambertDigits.Resonance.ZeroBlocks.exponentialSqrtCutoff_bounds
    ((by norm_num : (1 : ℝ) ≤ 2).trans (activeMass_ge_two P (N : ℝ)))).2
  calc
    _ ≤ 3 * (zeroSmallCutoff P N : ℝ)^2 := LambertDigits.Resonance.ZeroBlocks.log_supportModulus_le hw
    _ ≤ 3 * (Real.exp (Real.sqrt (activeMass P (N : ℝ))))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbound 2)
        (by norm_num)
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

/-- Paper: app:zero-blocks (Appendix F.4), the actual small-prime
modulus is N raised to a quantity tending to zero.
-/
theorem log_zeroSupportModulus_div_log_tendsto_zero (P : Set ℕ) :
    Tendsto (fun N : ℕ => Real.log (zeroSupportModulus P N : ℝ) /
      Real.log (N : ℝ)) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) (1 / 2 : ℝ) (by norm_num)
  have hlim := (he.comp LambertDigits.Resonance.ZeroBlocks.paperLogScale_tendsto_atTop).const_mul 3
  simp only [Function.comp_apply, mul_zero] at hlim
  have hupper : ∀ᶠ N : ℕ in atTop,
      activeMass P (N : ℝ) ≤ 2 * LambertDigits.Resonance.ZeroBlocks.paperLogScale N := by
    simpa only [primeIndicatorMass_eq, LambertDigits.Resonance.ZeroBlocks.paperLogScale] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (LambertDigits.Pisot.Transfer.eventually_active_mass_le_two_log_log (primeIndicator P))
  apply squeeze_zero' (Eventually.of_forall (fun N =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))) ?_ hlim
  filter_upwards [hupper,
    LambertDigits.Resonance.ZeroBlocks.paperLogScale_tendsto_atTop.eventually_ge_atTop 64,
    eventually_ge_atTop (2 : ℕ)] with N hupperN hscale hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hN1
  have hA0 : 0 ≤ activeMass P (N : ℝ) :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (activeMass_ge_two P (N : ℝ))
  have hsqrt := Real.sqrt_nonneg (activeMass P (N : ℝ))
  have hsq := Real.sq_sqrt hA0
  have hscaleProduct : 0 ≤ LambertDigits.Resonance.ZeroBlocks.paperLogScale N *
      (LambertDigits.Resonance.ZeroBlocks.paperLogScale N - 32) := mul_nonneg (by linarith) (by linarith)
  have hexp : 2 * Real.sqrt (activeMass P (N : ℝ)) - LambertDigits.Resonance.ZeroBlocks.paperLogScale N ≤
      -(1 / 2 : ℝ) * LambertDigits.Resonance.ZeroBlocks.paperLogScale N := by nlinarith
  calc
    _ ≤ 3 * Real.exp (2 * Real.sqrt (activeMass P (N : ℝ))) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (log_zeroSupportModulus_bound P N) hlog.le
    _ = 3 * Real.exp (2 * Real.sqrt (activeMass P (N : ℝ)) -
        LambertDigits.Resonance.ZeroBlocks.paperLogScale N) := by
      rw [Real.exp_sub]
      have hh : Real.exp (LambertDigits.Resonance.ZeroBlocks.paperLogScale N) = Real.log (N : ℝ) :=
        Real.exp_log hlog
      rw [hh]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

/-- Paper: app:zero-blocks (Appendix F.4), every fixed positive
subpower of N eventually bounds the actual modulus.
-/
theorem eventually_zeroSupportModulus_le_rpow (P : Set ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (zeroSupportModulus P N : ℝ) ≤ (N : ℝ) ^ ε := by
  filter_upwards [(log_zeroSupportModulus_div_log_tendsto_zero P).eventually
    (gt_mem_nhds hε), eventually_ge_atTop (2 : ℕ)] with N hsmall hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hQ : (0 : ℝ) < zeroSupportModulus P N := by
    exact_mod_cast LambertDigits.Resonance.ZeroBlocks.supportModulus_pos (zeroSmallCutoff P N)
  have hlog := (div_lt_iff₀ (Real.log_pos hN1)).mp hsmall
  calc
    _ = Real.exp (Real.log (zeroSupportModulus P N : ℝ)) := (Real.exp_log hQ).symm
    _ ≤ Real.exp (ε * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hlog.le
    _ = _ := by rw [Real.rpow_def_of_pos hN0]; congr 1; ring

/-- Paper: app:zero-blocks (Appendix F.4), the true site count plus
one has a fixed linear bound in the actual active mass.
-/
theorem zeroSiteCount_succ_bound (P : Set ℕ) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (N : ℕ) :
    (zeroSiteCount P B η N : ℝ) + 1 ≤
      (4 / (η * Real.log (B : ℝ)) + 1) * activeMass P (N : ℝ) := by
  have hlog : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hA := activeMass_ge_two P (N : ℝ)
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ 4 * activeMass P (N : ℝ) / (η * Real.log (B : ℝ)) by positivity)
  change (zeroSiteCount P B η N : ℝ) <
    4 * activeMass P (N : ℝ) / (η * Real.log (B : ℝ)) + 1 at hceil
  have heq : 4 * activeMass P (N : ℝ) / (η * Real.log (B : ℝ)) =
    (4 / (η * Real.log (B : ℝ))) * activeMass P (N : ℝ) := by ring
  rw [heq] at hceil
  nlinarith

/-- Paper: lem:zero:laws (Lemma F.23), any fixed number of tuple
tests is absorbed by the true lower prime cutoff.
-/
theorem zeroSitePower_div_cutoff_tendsto_zero {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Tendsto (fun N : ℕ => ((zeroSiteCount P B η N : ℝ) + 1)^m /
      (zeroSmallCutoff P N : ℝ)) atTop (𝓝 0) := by
  let C := 4 / (η * Real.log (B : ℝ)) + 1
  have hlog : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlim := (activePower_div_zeroSmallCutoff_tendsto_zero hdiv m).const_mul (C^m)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_ hlim
  exact Eventually.of_forall (fun N => by
    calc
      _ ≤ (C * activeMass P (N : ℝ))^m / (zeroSmallCutoff P N : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (zeroSiteCount_succ_bound P hB hη N) m) (Nat.cast_nonneg _)
      _ = _ := by rw [mul_pow]; ring)

#check log_zeroSupportModulus_bound
#check log_zeroSupportModulus_div_log_tendsto_zero
#check eventually_zeroSupportModulus_le_rpow
#check zeroSiteCount_succ_bound
#check zeroSitePower_div_cutoff_tendsto_zero
#print axioms log_zeroSupportModulus_bound
#print axioms log_zeroSupportModulus_div_log_tendsto_zero
#print axioms eventually_zeroSupportModulus_le_rpow
#print axioms zeroSiteCount_succ_bound
#print axioms zeroSitePower_div_cutoff_tendsto_zero

end LambertDigits.Normality.Divergence
