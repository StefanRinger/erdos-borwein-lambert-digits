import LambertDigits.Foundations.Analytic.RealZeroLogLimits
import LambertDigits.Normality.Divergence.ZeroClass

/-! # The uniform additive sieve error on the actual active resonant scales -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence

/-- Paper: lem:zero:laws (Lemma F.23), the simplified printed error.
-/
def realZeroCoreRemainder (P : Set ℕ) (k : ℕ) (N : ℝ) : ℝ :=
  8 * (k : ℝ)^2 / (realZeroSmallCutoff P N : ℝ) + (N : ℝ)^(-1 / 5 : ℝ)

/-- Paper: lem:zero:laws (Lemma F.23), the actual common tuple error
before absorbing its arithmetic progression counting term.
-/
def realZeroTupleRemainder (P : Set ℕ) (k : ℕ) (N : ℝ) : ℝ :=
  8 * (k : ℝ)^2 / (realZeroSmallCutoff P N : ℝ) +
    3 * (realZeroSupportModulus P N : ℝ) * (N : ℝ)^(-1 / 4 : ℝ) *
      (2 * Real.log (N : ℝ))^(4 * k + 1)

/-- Paper: lem:zero:laws (Lemma F.23), exact nonnegative tuple error.
-/
theorem realZeroTupleRemainderNonnegative (P : Set ℕ) (k : ℕ) (N : ℝ) (hN:1≤N) :
    0 ≤ realZeroTupleRemainder P k N := by
  have hlog := Real.log_nonneg hN
  have hNp : 0≤N := zero_le_one.trans hN
  unfold realZeroTupleRemainder
  positivity

/-- Paper: lem:zero:laws (Lemma F.23), the actual counting remainder
is absorbed by the printed N^(-1/5), at every fixed degree.
-/
theorem realZeroCoreCountingErrorBound (P : Set ℕ) (d : ℕ) :
    ∀ᶠ N : ℝ in atTop,
      3 * (realZeroSupportModulus P N : ℝ) * (N : ℝ)^(-1 / 4 : ℝ) *
        (2 * Real.log (N : ℝ))^d ≤ (N : ℝ)^(-1 / 5 : ℝ) := by
  have hlim := (realLogPowerNegativeRpowTendsto d
    (show (0 : ℝ) < 1 / 25 by norm_num)).const_mul (3 * (2 : ℝ)^d)
  simp only [mul_zero] at hlim
  have hsmall := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall,
    realZeroModulusSubpower P (show (0 : ℝ) < 1 / 100 by norm_num),
    eventually_ge_atTop (2 : ℝ)] with N hsmallN hQ hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hpow : (N : ℝ)^(1 / 100 : ℝ) * (N : ℝ)^(-1 / 4 : ℝ) =
      (N : ℝ)^(-1 / 25 : ℝ) * (N : ℝ)^(-1 / 5 : ℝ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    norm_num
  calc
    _ ≤ 3 * (N : ℝ)^(1 / 100 : ℝ) * (N : ℝ)^(-1 / 4 : ℝ) *
        (2 * Real.log (N : ℝ))^d := by gcongr
    _ = (3 * (2 : ℝ)^d) * Real.log (N : ℝ)^d *
        ((N : ℝ)^(1 / 100 : ℝ) * (N : ℝ)^(-1 / 4 : ℝ)) := by rw [mul_pow]; ring
    _ = ((3 * (2 : ℝ)^d) *
        (Real.log (N : ℝ)^d * (N : ℝ)^(-1 / 25 : ℝ))) *
        (N : ℝ)^(-1 / 5 : ℝ) := by rw [hpow]; ring
    _ ≤ 1 * (N : ℝ)^(-1 / 5 : ℝ) := by
      simpa only [neg_div] using mul_le_mul_of_nonneg_right hsmallN.le
        (Real.rpow_nonneg hNpos.le (-1 / 5 : ℝ))
    _ = _ := one_mul _

/-- Paper: lem:zero:laws (Lemma F.23), the common arithmetic error
has the exact simplified majorant printed in the paper.
-/
theorem realZeroTupleRemainderLeCore (P : Set ℕ) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, realZeroTupleRemainder P k N ≤ realZeroCoreRemainder P k N := by
  filter_upwards [realZeroCoreCountingErrorBound P (4 * k + 1)] with N hN
  exact add_le_add (le_refl _) hN

/-- Paper: lem:zero:laws (Lemma F.23), the true site count is bounded
by a fixed multiple of log log N, although its lower growth may be arbitrarily slow.
-/
theorem realZeroSiteCountLogLogBound (P : Set ℕ)
    {B : ℕ} (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℝ in atTop, ((realZeroSiteCount P B η N + 1 : ℕ) : ℝ) ≤
      (2 * (4 / (η * Real.log (B : ℝ)) + 1)) * Real.log (Real.log N) := by
  have hlog : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hC : 0 ≤ 4 / (η * Real.log (B : ℝ)) + 1 := by positivity
  have hupper : ∀ᶠ N : ℝ in atTop,
      activeMass P N ≤ 2 * Real.log (Real.log N) := by
    simpa only [primeIndicatorMass_eq] using
      (LambertDigits.Pisot.Transfer.eventually_active_mass_le_two_log_log (primeIndicator P))
  filter_upwards [hupper] with N hN
  have h := (realZeroSiteCountSuccessorBound P hB hη N).trans
    (mul_le_mul_of_nonneg_left hN hC)
  simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, mul_comm, mul_left_comm] using h

/-- Paper: lem:zero:laws (Lemma F.23), the printed error survives
every fixed polynomial number of marked and unmarked tests.
-/
theorem realZeroCoreRemainderWeightedTendsto {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (k m : ℕ) :
    Tendsto (fun N : ℝ => ((realZeroSiteCount P B η N : ℝ) + 1)^m *
      realZeroCoreRemainder P k N) atTop (𝓝 0) := by
  have hlog : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hfirst := (realZeroSitePowerDivCutoffTendsto hdiv hB hη m).const_mul
    (8 * (k : ℝ)^2)
  have hsecond := realBoundedWindowPowerNegativeRpowTendsto
    (fun N => realZeroSiteCount P B η N + 1)
    (2 * (4 / (η * Real.log (B : ℝ)) + 1)) (by positivity) m
    (show (0 : ℝ) < 1 / 5 by norm_num)
    (realZeroSiteCountLogLogBound P hB hη)
  simp only [Nat.cast_add, Nat.cast_one] at hsecond
  have h := hfirst.add hsecond
  simp only [mul_zero, zero_add] at h
  convert h using 1
  funext N
  dsimp only [realZeroCoreRemainder]
  simp only [neg_div]
  ring

/-- Paper: lem:zero:laws (Lemma F.23), the actual common sieve error
vanishes after all fixed-degree tests, uniformly over residue classes.
-/
theorem realZeroTupleRemainderWeightedTendsto {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (k m : ℕ) :
    Tendsto (fun N : ℝ => ((realZeroSiteCount P B η N : ℝ) + 1)^m *
      realZeroTupleRemainder P k N) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (realZeroCoreRemainderWeightedTendsto hdiv hB hη k m)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
    exact mul_nonneg (by positivity) (realZeroTupleRemainderNonnegative P k N hN)
  filter_upwards [realZeroTupleRemainderLeCore P k] with N hN
  exact mul_le_mul_of_nonneg_left hN (by positivity)

/-- Paper: lem:zero:class (Lemma F.24), the finite error polynomial with a real indexing source.
-/
theorem realClassRemainderTendsto
    (J : ℝ → Finset ℕ) (R : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM : 0 < M)
    (hR : ∀ᶠ N in atTop, 0 ≤ R N)
    (hsmall : Tendsto (fun N => R N * (((J N).card : ℝ) + 1) ^ (2 * k + 1))
      atTop (𝓝 0)) :
    Tendsto (fun N => R N * zeroClassTestCount (J N) k M) atTop (𝓝 0) := by
  have hlim := hsmall.const_mul (2 * (k : ℝ) * (1 + 1 / M))
  simp only [mul_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hR] with N hRN
    exact mul_nonneg hRN (zeroClassTestCount_nonneg (J N) k hM.le)
  · filter_upwards [hR] with N hRN
    have h := mul_le_mul_of_nonneg_left
      (zeroClassTestCount_le_polynomial (J N) hk hM) hRN
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h

/-- Paper: lem:zero:class (Lemma F.24), the exact finite absolute
Bonferroni error tends to zero at the actual active resonant scales.
-/
theorem realZeroClassActualRemainderTendsto {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun N : ℝ => realZeroTupleRemainder P k N *
      zeroClassTestCount (Ioc 0 (realZeroSiteCount P B η N)) k M) atTop (𝓝 0) := by
  apply realClassRemainderTendsto _ _ hk hM
    (by filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
        exact realZeroTupleRemainderNonnegative P k N hN)
  simpa only [Nat.card_Ioc, Nat.sub_zero, mul_comm] using
    realZeroTupleRemainderWeightedTendsto hdiv hB hη k (2 * k + 1)

#print axioms realZeroTupleRemainderNonnegative
#print axioms realZeroCoreCountingErrorBound
#print axioms realZeroTupleRemainderLeCore
#print axioms realZeroSiteCountLogLogBound
#print axioms realZeroCoreRemainderWeightedTendsto
#print axioms realZeroTupleRemainderWeightedTendsto
#print axioms realZeroClassActualRemainderTendsto

#print axioms realClassRemainderTendsto
end LambertDigits.Foundations.Analytic
