/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.TruncatedOscillation

namespace LambertDigits.Correlation.Construction

open Filter
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:anticoncentration (Lemma E.7), elementary power separation. -/
theorem nonnegativeSumRpowBound (x y r : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) :
    (x + y) ^ r ≤ (2 : ℝ) ^ r * (x ^ r + y ^ r) := by
  rcases le_total x y with hxy | hyx
  · calc
      _ ≤ (2 * y) ^ r := Real.rpow_le_rpow (add_nonneg hx hy) (by linarith) hr
      _ = (2 : ℝ) ^ r * y ^ r := Real.mul_rpow (by norm_num) hy
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [Real.rpow_nonneg hx r]) (Real.rpow_nonneg (by norm_num) r)
  · calc
      _ ≤ (2 * x) ^ r := Real.rpow_le_rpow (add_nonneg hx hy) (by linarith) hr
      _ = (2 : ℝ) ^ r * x ^ r := Real.mul_rpow (by norm_num) hx
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [Real.rpow_nonneg hy r]) (Real.rpow_nonneg (by norm_num) r)

/-- Paper: as:anticoncentration (Lemma E.7), exact moving-band Fourier bound. -/
theorem paddingCharacteristicRatioBound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (L a C t : ℝ) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hprime : (3 / 4 : ℝ) * Real.log ((1 + L * |t|) / (1 + a * |t|)) - C ≤
      paddingOscillation Q t) :
    paddingCharacteristic Q t ≤ Real.exp ((8 / 5 : ℝ) * C + 64 / 5) *
      ((1 + a * |t|) / (1 + L * |t|)) ^ (6 / 5 : ℝ) := by
  have hnum : 0 < 1 + a * |t| := by positivity
  have hden : 0 < 1 + L * |t| := by positivity
  apply (paddingCharacteristic_exp_bound Q hQ t).trans
  rw [Real.rpow_def_of_pos (div_pos hnum hden), ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div hden.ne' hnum.ne'] at hprime
  rw [Real.log_div hnum.ne' hden.ne']
  linarith

/-- Paper: as:anticoncentration (Lemma E.7), the lower endpoint stays inside the frequency estimate. -/
theorem truncatedPaddingCharacteristicDecay :
    ∃ C : ℝ, 0 < C ∧ ∀ (L t : ℝ), Real.exp 1 ≤ L → |t| ≤ 2 →
      paddingCharacteristic (truncatedPaddingSupply L) t ≤
        C * ((1 + L * |t|) ^ (-6 / 5 : ℝ) + (Real.log L / L) ^ (6 / 5 : ℝ)) := by
  obtain ⟨C₀, _, hprime⟩ := truncatedPaddingOscillation
  refine ⟨Real.exp ((8 / 5 : ℝ) * C₀ + 64 / 5) * (2 : ℝ) ^ (6 / 5 : ℝ),
    by positivity, fun L t hL ht => ?_⟩
  have hLp : 0 < L := (Real.exp_pos 1).trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by
    have hh := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
    exact hh.trans hL)
  have hden : 0 < 1 + L * |t| := by positivity
  have hinv : 0 ≤ (1 + L * |t|)⁻¹ := (inv_pos.mpr hden).le
  have hcut : 0 ≤ Real.log L / L := div_nonneg hlog hLp.le
  have hratio : (1 + Real.log L * |t|) / (1 + L * |t|) ≤
      (1 + L * |t|)⁻¹ + Real.log L / L := by
    apply (div_le_iff₀ hden).mpr
    have hh : Real.log L * |t| ≤ (Real.log L / L) * (1 + L * |t|) := by
      calc
        _ = (Real.log L / L) * (L * |t|) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hcut
    rw [add_mul, inv_mul_cancel₀ hden.ne']
    linarith
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤
    (1 + Real.log L * |t|) / (1 + L * |t|)) hratio (by norm_num : (0 : ℝ) ≤ 6 / 5)
  have hsplit := nonnegativeSumRpowBound (1 + L * |t|)⁻¹ (Real.log L / L)
    (6 / 5) hinv hcut (by norm_num)
  have he : ((1 + L * |t|)⁻¹) ^ (6 / 5 : ℝ) =
      (1 + L * |t|) ^ (-6 / 5 : ℝ) := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1 <;> norm_num
  rw [he] at hsplit
  calc
    _ ≤ Real.exp ((8 / 5 : ℝ) * C₀ + 64 / 5) *
        ((1 + Real.log L * |t|) / (1 + L * |t|)) ^ (6 / 5 : ℝ) :=
      paddingCharacteristicRatioBound _
        (fun _ hp => (truncatedPaddingSupply_prime hp).two_le) L (Real.log L) C₀ t
        hLp.le hlog (hprime L t hL ht)
    _ ≤ Real.exp ((8 / 5 : ℝ) * C₀ + 64 / 5) *
        ((2 : ℝ) ^ (6 / 5 : ℝ) * ((1 + L * |t|) ^ (-6 / 5 : ℝ) +
          (Real.log L / L) ^ (6 / 5 : ℝ))) :=
      mul_le_mul_of_nonneg_left (hp.trans hsplit) (Real.exp_pos _).le
    _ = _ := by ring

/-- Paper: as:anticoncentration (Lemma E.7), the residual Fourier floor is integrable at scale `1/L`. -/
theorem eventually_truncatedFourierFloor :
    ∀ᶠ L : ℝ in atTop, (Real.log L / L) ^ (6 / 5 : ℝ) ≤ 1 / L := by
  have hs := (isLittleO_log_rpow_rpow_atTop (6 / 5 : ℝ)
    (show (0 : ℝ) < 1 / 5 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with L hs hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _), one_mul] at hs
  calc
    _ = (Real.log L) ^ (6 / 5 : ℝ) / L ^ (6 / 5 : ℝ) := Real.div_rpow hlog hLp.le _
    _ ≤ L ^ (1 / 5 : ℝ) / L ^ (6 / 5 : ℝ) :=
      div_le_div_of_nonneg_right hs (Real.rpow_nonneg hLp.le _)
    _ = L ^ (-1 : ℝ) := by rw [← Real.rpow_sub hLp]; congr 1 <;> norm_num
    _ = _ := by rw [Real.rpow_neg hLp.le, Real.rpow_one, one_div]

#print axioms nonnegativeSumRpowBound
#print axioms paddingCharacteristicRatioBound
#print axioms truncatedPaddingCharacteristicDecay
#print axioms eventually_truncatedFourierFloor

end LambertDigits.Correlation.Construction
