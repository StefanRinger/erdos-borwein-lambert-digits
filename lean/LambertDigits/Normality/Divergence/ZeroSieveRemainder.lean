import LambertDigits.Normality.Divergence.ZeroSieveScales

/-! # The uniform additive sieve error on the actual active resonant scales -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:zero:laws (Lemma F.23), the simplified printed error.
-/
def zeroCoreRemainder (P : Set ℕ) (k N : ℕ) : ℝ :=
  8 * (k : ℝ)^2 / (zeroSmallCutoff P N : ℝ) + (N : ℝ)^(-1 / 5 : ℝ)

/-- Paper: lem:zero:laws (Lemma F.23), the actual common tuple error
before absorbing its arithmetic progression counting term.
-/
def zeroTupleRemainder (P : Set ℕ) (k N : ℕ) : ℝ :=
  8 * (k : ℝ)^2 / (zeroSmallCutoff P N : ℝ) +
    3 * (zeroSupportModulus P N : ℝ) * (N : ℝ)^(-1 / 4 : ℝ) *
      (2 * Real.log (N : ℝ))^(4 * k + 1)

/-- Paper: lem:zero:laws (Lemma F.23), exact nonnegative tuple error.
-/
theorem zeroTupleRemainder_nonneg (P : Set ℕ) (k N : ℕ) :
    0 ≤ zeroTupleRemainder P k N := by
  have hlog := Real.log_natCast_nonneg N
  unfold zeroTupleRemainder
  positivity

/-- Paper: lem:zero:laws (Lemma F.23), the actual counting remainder
is absorbed by the printed N^(-1/5), at every fixed degree.
-/
theorem eventually_zeroCoreCountingError_le (P : Set ℕ) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      3 * (zeroSupportModulus P N : ℝ) * (N : ℝ)^(-1 / 4 : ℝ) *
        (2 * Real.log (N : ℝ))^d ≤ (N : ℝ)^(-1 / 5 : ℝ) := by
  have hlim := (LambertDigits.Resonance.ZeroBlocks.log_power_mul_negative_rpow_tendsto_zero d
    (show (0 : ℝ) < 1 / 25 by norm_num)).const_mul (3 * (2 : ℝ)^d)
  simp only [mul_zero] at hlim
  have hsmall := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall,
    eventually_zeroSupportModulus_le_rpow P (show (0 : ℝ) < 1 / 100 by norm_num),
    eventually_ge_atTop (2 : ℕ)] with N hsmallN hQ hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg _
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
theorem eventually_zeroTupleRemainder_le_core (P : Set ℕ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, zeroTupleRemainder P k N ≤ zeroCoreRemainder P k N := by
  filter_upwards [eventually_zeroCoreCountingError_le P (4 * k + 1)] with N hN
  exact add_le_add (le_refl _) hN

/-- Paper: lem:zero:laws (Lemma F.23), the true site count is bounded
by a fixed multiple of log log N, although its lower growth may be arbitrarily slow.
-/
theorem eventually_zeroSiteCount_succ_loglog_bound (P : Set ℕ)
    {B : ℕ} (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ((zeroSiteCount P B η N + 1 : ℕ) : ℝ) ≤
      (2 * (4 / (η * Real.log (B : ℝ)) + 1)) * LambertDigits.Resonance.ZeroBlocks.paperLogScale N := by
  have hlog : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hC : 0 ≤ 4 / (η * Real.log (B : ℝ)) + 1 := by positivity
  have hupper : ∀ᶠ N : ℕ in atTop,
      activeMass P (N : ℝ) ≤ 2 * LambertDigits.Resonance.ZeroBlocks.paperLogScale N := by
    simpa only [primeIndicatorMass_eq, LambertDigits.Resonance.ZeroBlocks.paperLogScale] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (LambertDigits.Pisot.Transfer.eventually_active_mass_le_two_log_log (primeIndicator P))
  filter_upwards [hupper] with N hN
  have h := (zeroSiteCount_succ_bound P hB hη N).trans
    (mul_le_mul_of_nonneg_left hN hC)
  simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, mul_comm, mul_left_comm] using h

/-- Paper: lem:zero:laws (Lemma F.23), the printed error survives
every fixed polynomial number of marked and unmarked tests.
-/
theorem zeroCoreRemainder_weighted_tendsto_zero {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (k m : ℕ) :
    Tendsto (fun N : ℕ => ((zeroSiteCount P B η N : ℝ) + 1)^m *
      zeroCoreRemainder P k N) atTop (𝓝 0) := by
  have hlog : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hfirst := (zeroSitePower_div_cutoff_tendsto_zero hdiv hB hη m).const_mul
    (8 * (k : ℝ)^2)
  have hsecond := LambertDigits.Resonance.ZeroBlocks.bounded_window_power_mul_negative_rpow_tendsto_zero
    (fun N => zeroSiteCount P B η N + 1)
    (2 * (4 / (η * Real.log (B : ℝ)) + 1)) (by positivity) m
    (show (0 : ℝ) < 1 / 5 by norm_num)
    (eventually_zeroSiteCount_succ_loglog_bound P hB hη)
  simp only [Nat.cast_add, Nat.cast_one] at hsecond
  have h := hfirst.add hsecond
  simp only [mul_zero, zero_add] at h
  convert h using 1
  funext N
  dsimp only [zeroCoreRemainder]
  simp only [neg_div]
  ring

/-- Paper: lem:zero:laws (Lemma F.23), the actual common sieve error
vanishes after all fixed-degree tests, uniformly over residue classes.
-/
theorem zeroTupleRemainder_weighted_tendsto_zero {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (k m : ℕ) :
    Tendsto (fun N : ℕ => ((zeroSiteCount P B η N : ℝ) + 1)^m *
      zeroTupleRemainder P k N) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun N =>
    mul_nonneg (by positivity) (zeroTupleRemainder_nonneg P k N))) ?_
      (zeroCoreRemainder_weighted_tendsto_zero hdiv hB hη k m)
  filter_upwards [eventually_zeroTupleRemainder_le_core P k] with N hN
  exact mul_le_mul_of_nonneg_left hN (by positivity)

/-- Paper: lem:zero:class (Lemma F.24), the exact finite absolute
Bonferroni error tends to zero at the actual active resonant scales.
-/
theorem zeroClassActualRemainder_tendsto_zero {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun N : ℕ => zeroTupleRemainder P k N *
      zeroClassTestCount (Ioc 0 (zeroSiteCount P B η N)) k M) atTop (𝓝 0) := by
  apply zeroClassRemainder_tendsto_zero _ _ hk hM
    (Eventually.of_forall (zeroTupleRemainder_nonneg P k))
  simpa only [Nat.card_Ioc, Nat.sub_zero, mul_comm] using
    zeroTupleRemainder_weighted_tendsto_zero hdiv hB hη k (2 * k + 1)

#check zeroTupleRemainder_nonneg
#check eventually_zeroCoreCountingError_le
#check eventually_zeroTupleRemainder_le_core
#check eventually_zeroSiteCount_succ_loglog_bound
#check zeroCoreRemainder_weighted_tendsto_zero
#check zeroTupleRemainder_weighted_tendsto_zero
#check zeroClassActualRemainder_tendsto_zero
#print axioms zeroTupleRemainder_nonneg
#print axioms eventually_zeroCoreCountingError_le
#print axioms eventually_zeroTupleRemainder_le_core
#print axioms eventually_zeroSiteCount_succ_loglog_bound
#print axioms zeroCoreRemainder_weighted_tendsto_zero
#print axioms zeroTupleRemainder_weighted_tendsto_zero
#print axioms zeroClassActualRemainder_tendsto_zero

end LambertDigits.Normality.Divergence
