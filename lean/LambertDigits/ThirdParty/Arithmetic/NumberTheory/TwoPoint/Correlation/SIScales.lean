/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIDistance
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTScale

/-! # The free correlation scale below every fixed power of log X -/

namespace LambertDigits.Correlation.Construction

open Filter Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped BigOperators Topology

noncomputable section

def siScale (b X : ℝ) : ℝ := Real.exp (b * Real.sqrt (LambertDigits.Correlation.Interface.lam X))

lemma tendsto_lam : Tendsto LambertDigits.Correlation.Interface.lam atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma tendsto_sqrt_lam :
    Tendsto (fun X : ℝ => Real.sqrt (LambertDigits.Correlation.Interface.lam X)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_lam

lemma tendsto_siScale {b : ℝ} (hb : 0 < b) :
    Tendsto (siScale b) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_sqrt_lam.const_mul_atTop hb)

/-- Every fixed power of the auxiliary scale is eventually smaller than
every fixed positive power of log X. Constants and exponents are fixed
before X. -/
theorem siScale_power_le_log_power (b k c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ X : ℝ in atTop,
      c * (siScale b X) ^ k ≤ (Real.log X) ^ r := by
  have hlarge := tendsto_sqrt_lam.eventually
    (eventually_ge_atTop ((|b * k| + |Real.log c| + 1) / r))
  filter_upwards [hlarge, tendsto_sqrt_lam.eventually (eventually_ge_atTop 1),
    tendsto_lam.eventually (eventually_ge_atTop 0),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
      with X hlarge ht hlam hlog
  have ht0 : 0 ≤ Real.sqrt (LambertDigits.Correlation.Interface.lam X) := Real.sqrt_nonneg _
  have hcoeff : |b * k| + |Real.log c| + 1 ≤
      r * Real.sqrt (LambertDigits.Correlation.Interface.lam X) := by
    have hh := (div_le_iff₀ hr).mp hlarge
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff ht0
  have hlogc : Real.log c ≤
      |Real.log c| * Real.sqrt (LambertDigits.Correlation.Interface.lam X) := by
    exact (le_abs_self _).trans
      (le_mul_of_one_le_right (abs_nonneg _) ht)
  have hbterm : b * k * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
      |b * k| * Real.sqrt (LambertDigits.Correlation.Interface.lam X) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) ht0
  have hsquare := Real.sq_sqrt hlam
  rw [mul_assoc, ← pow_two, hsquare] at hmul
  have hexponent : Real.log c + b * Real.sqrt (LambertDigits.Correlation.Interface.lam X) * k ≤
      LambertDigits.Correlation.Interface.lam X * r := by
    nlinarith
  calc
    c * (siScale b X) ^ k =
        Real.exp (Real.log c + b * Real.sqrt (LambertDigits.Correlation.Interface.lam X) * k) := by
      rw [siScale, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        Real.exp_add, Real.exp_log hc]
    _ ≤ Real.exp (LambertDigits.Correlation.Interface.lam X * r) := Real.exp_le_exp.mpr hexponent
    _ = (Real.log X) ^ r := by
      rw [Real.rpow_def_of_pos hlog]
      rfl

theorem lam_power_lt_siScale {b A : ℝ} (hb : 0 < b) (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, (LambertDigits.Correlation.Interface.lam X) ^ A < siScale b X := by
  have hA0 : 0 < A := by linarith
  have hsmall := (isLittleO_log_rpow_atTop
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show 0 < b / (2 * A) by positivity)
  filter_upwards [tendsto_lam.eventually hsmall,
    tendsto_lam.eventually (eventually_ge_atTop 1)] with X hsmall hlam
  have hlam0 : 0 < LambertDigits.Correlation.Interface.lam X := by linarith
  have hsqrt0 : 0 < Real.sqrt (LambertDigits.Correlation.Interface.lam X) := Real.sqrt_pos.2 hlam0
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hlam),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlam0 _),
    ← Real.sqrt_eq_rpow] at hsmall
  have hmul := mul_le_mul_of_nonneg_left hsmall hA0.le
  have hfactor : A * (b / (2 * A) * Real.sqrt (LambertDigits.Correlation.Interface.lam X)) =
      (b / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) := by
    field_simp [hA0.ne'] <;> ring
  rw [hfactor] at hmul
  rw [Real.rpow_def_of_pos hlam0, siScale]
  apply Real.exp_lt_exp.mpr
  have hpos := mul_pos hb hsqrt0
  nlinarith

/-- The size condition in PropP eventually holds; its threshold
may depend on the absolute parameter A₀. -/
theorem siScale_power_le_third_log (b A₀ : ℝ) :
    ∀ᶠ X : ℝ in atTop, (siScale b X) ^ A₀ ≤ Real.log X / 3 := by
  filter_upwards [siScale_power_le_log_power b A₀ 3 1 (by norm_num) (by norm_num)]
    with X hX
  rw [Real.rpow_one] at hX
  linarith

/-- For all D≤exp(2L), the full modulus range of the short-interval theorem
lies below the modulus cutoff of the correlation interface. -/
theorem siScale_modulus_upper (b : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      (2 * siScale b X) ^ (5 : ℕ) ≤ (Real.log X) ^ (1 / 125 : ℝ) := by
  filter_upwards [siScale_power_le_log_power b 5 32 (1 / 125)
    (by norm_num) (by norm_num)] with X hX
  simpa only [Real.rpow_ofNat, mul_pow, show (2 : ℝ) ^ 5 = 32 by norm_num] using hX

/-- The prime mass of all possibly modified places has coefficient one
in front of log L, with an absolute remainder constant. -/
theorem si_prime_change_mass : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ primesUpTo ⌊Real.exp L⌋₊, (1 : ℝ) / p) ≤ Real.log L + C := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨C, hC0, ?_⟩
  intro L hL
  have he : (2 : ℝ) ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L]
  have hset : sievePrimesUpTo (Real.exp L) = primesUpTo ⌊Real.exp L⌋₊ := by
    ext p
    simp only [sievePrimesUpTo, primesUpTo, mem_filter, mem_Iic, mem_range,
      Nat.lt_succ_iff]
  have hh := (abs_le.mp (hC (Real.exp L) he)).2
  rw [hset, Real.log_exp] at hh
  linarith

/-- Range restriction for the short-interval theorem: after restricting
the set, q is treated with the same pointwise lower bound. -/
lemma mrtModulusCutoff_le_twice_scale {L : ℝ} {Z D : ℕ}
    (hL : 0 ≤ L) (hD : 1 ≤ D) (hDupper : (D : ℝ) ≤ Real.exp (2 * L)) :
    mrtModulusCutoff Z D ≤ (2 * L) ^ (5 : ℕ) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hlog : Real.log (D : ℝ) ≤ 2 * L := by
    simpa only [Real.log_exp] using Real.log_le_log hD0 hDupper
  have hlog0 : 0 ≤ Real.log (D : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hD)
  exact (min_le_right _ _).trans (pow_le_pow_left₀ hlog0 hlog 5)

/-- After a loss K, the exponential distance term retains a full L^(-1)
saving whenever the displayed linear logarithmic bound holds. -/
lemma si_distance_exponential {L M : ℝ} (hL : 1 ≤ L)
    (hM : 20 * Real.log L ≤ M) :
    Real.exp (-M / 20) ≤ L ^ (-4 / 5 : ℝ) := by
  have hL0 : 0 < L := by linarith
  calc
    Real.exp (-M / 20) ≤ Real.exp (-Real.log L) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = L ^ (-1 : ℝ) := by
      rw [Real.rpow_def_of_pos hL0]
      congr 1
      ring
    _ ≤ L ^ (-4 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

end
end LambertDigits.Correlation.Construction
