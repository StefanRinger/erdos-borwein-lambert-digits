import LambertDigits.Rates.ArithmeticScales
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ModelComparison

/-!
# Full arithmetic count law at the optimized cutoff

This is the actual complete count vector and actual residue sample for
condition Q1, with the optimized dilation. The existing
uniform sieve theorem is instantiated without a density hypothesis.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Topology Classical

namespace LambertDigits.Rates.Arithmetic

variable {a : ℕ}

def countDimension (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y : ℕ) : ℕ :=
  D d Y * (J d B Y + 1) + 1

def fullCountVector (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y n : ℕ) :
    Fin (countDimension d B Y) → ℕ :=
  LambertDigits.Resonance.Geometry.Converse.ModelComparison.fullCounts (countDimension d B Y) (primes d Y) n

def referenceCountLaw (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y : ℕ) :
    (Fin (countDimension d B Y) → ℕ) → ℝ :=
  poissonProductWeight (fun _ => mu d Y)

def countModelTV (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y s : ℕ) : ℝ :=
  countableTV (apLaw (fullCountVector d B Y) (N d Y) (Q d Y) s)
    (referenceCountLaw d B Y)

def meanCountModelTV (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y : ℕ) : ℝ :=
  (∑ s ∈ range (Q d Y), countModelTV d B Y s) / (Q d Y : ℝ)

theorem mu_nonneg (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : 0 ≤ mu d Y :=
  sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

theorem referenceCountLaw_nonneg (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y : ℕ)
    (x : Fin (countDimension d B Y) → ℕ) : 0 ≤ referenceCountLaw d B Y x :=
  poissonProductWeight_nonneg (fun _ => mu_nonneg d Y) x

theorem referenceCountLaw_hasSum (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y : ℕ) :
    HasSum (referenceCountLaw d B Y) 1 :=
  hasSum_poissonProductWeight (fun _ => mu_nonneg d Y)

theorem countDimension_le_cube_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, (countDimension d B Y : ℝ) ≤ lambda d Y ^ (3 : ℕ) := by
  filter_upwards [D_le_quarter_lambda_eventually d,
    d.eventually_truncationLengthNat_sq_bound hB] with Y hD hJ
  have hmass := d.activeScale_ge_two (Y : ℝ)
  have hm := mul_le_mul hD hJ
    (by positivity : 0 ≤ (J d B Y : ℝ) + 1)
    (by positivity : 0 ≤ lambda d Y / 4)
  have hp : (2 : ℝ) ≤ lambda d Y ^ (3 : ℕ) := by
    nlinarith [sq_nonneg (lambda d Y - 2)]
  unfold countDimension
  push_cast
  nlinarith

theorem lambda_le_loglog_N_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, lambda d Y ≤ 2 * Real.log (Real.log (N d Y : ℝ)) := by
  filter_upwards [d.eventually_activeScale_nat_le_loglog,
    eventually_gt_atTop (1 : ℕ)] with Y hmass hY
  have hy : (1 : ℝ) < Y := by exact_mod_cast hY
  have hyn : (Y : ℝ) ≤ N d Y := by exact_mod_cast Y_le_N d Y
  have hl := Real.log_le_log (by linarith : (0 : ℝ) < Y) hyn
  have hll := Real.log_le_log (Real.log_pos hy) hl
  change lambda d Y ≤ 2 * Real.log (Real.log (Y : ℝ)) at hmass
  linarith

theorem mem_primes (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y p : ℕ) :
    p ∈ primes d Y ↔ p.Prime ∧ p ∈ d.P₀ ∧
      lambda d Y ^ (12 : ℕ) < (p : ℝ) ∧
        (p : ℝ) ≤ (N d Y : ℝ) ^ ((lambda d Y ^ (4 : ℕ))⁻¹) := by
  rw [primes, mem_activePrimeWindow]
  have hz : 0 ≤ z d Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Nat.le_floor_iff hz]
  unfold w
  rw [Nat.floor_lt (pow_nonneg (d.activeScale_pos (Y : ℝ)).le _)]
  rfl

theorem primes_model_conditions_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, ∀ p ∈ primes d Y,
      p.Prime ∧ lambda d Y ^ (12 : ℕ) < (p : ℝ) ∧
        (p : ℝ) ≤ (N d Y : ℝ) ^ ((lambda d Y ^ (4 : ℕ))⁻¹) ∧
          p.Coprime (Q d Y) := by
  filter_upwards [D_le_w_eventually d] with Y hD
  intro p hp
  obtain ⟨hpp, hpactive, hlo, hhi⟩ := (mem_primes d Y p).mp hp
  have hnat : w d Y < p :=
    ((mem_activePrimeWindow d.P₀ (w d Y) p (z d Y)).mp hp).2.2.1
  exact ⟨hpp, hlo, hhi,
    (dilationCRTModulus_coprime_large_prime hpp (hD.trans_lt hnat)).symm⟩

/-- (Q1), with the optimized cutoff and every actual coordinate. -/
theorem countModelTV_bound_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ s : Fin (Q d Y),
      countModelTV d B Y s.val ≤ 4 / lambda d Y ^ (4 : ℕ) := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hmodel⟩ :=
    LambertDigits.Resonance.Geometry.Converse.ModelComparison.fullCounts_model_uniform
  filter_upwards [(N_tendsto d).eventually_ge_atTop N₀,
    (lambda_tendsto d).eventually_ge_atTop xi₀,
    lambda_le_loglog_N_eventually d,
    Q_le_N_rpow_eventually d (by norm_num : (0 : ℝ) < 1 / 8),
    countDimension_le_cube_eventually d hB, primes_model_conditions_eventually d]
    with Y hN hmass hlog hQ hR hP
  intro s
  exact hmodel (N d Y) (lambda d Y) hN hmass hlog
    (Q d Y) (Q_pos d Y) hQ (countDimension d B Y) (primes d Y) hR hP s

/-- The residue average introduces no additional modulus factor. -/
theorem meanCountModelTV_bound_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, meanCountModelTV d B Y ≤ 4 / lambda d Y ^ (4 : ℕ) := by
  filter_upwards [countModelTV_bound_eventually d hB] with Y hY
  have hs : (∑ s ∈ range (Q d Y), countModelTV d B Y s) ≤
      ∑ _s ∈ range (Q d Y), 4 / lambda d Y ^ (4 : ℕ) := by
    exact sum_le_sum (fun s hs => hY ⟨s, mem_range.mp hs⟩)
  have hq : (Q d Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos d Y).ne'
  have hd := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (Q d Y) : (0 : ℝ) ≤ Q d Y)
  simpa only [meanCountModelTV, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hq] using hd

#print axioms countModelTV_bound_eventually
#print axioms meanCountModelTV_bound_eventually

end LambertDigits.Rates.Arithmetic
