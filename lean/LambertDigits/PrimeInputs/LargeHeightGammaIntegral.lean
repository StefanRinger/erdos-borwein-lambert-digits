import LambertDigits.PrimeInputs.LargeHeightGamma
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FunProp

/-!
# Vertical integrability of Gamma

The uniform exponential bound from the Gamma component is combined
with Mathlib's established integrability of real Gamma integrands.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace LambertDigits.PrimeInputs

set_option maxHeartbeats 500000

/-- A fixed quadratic polynomial times exponential decay is integrable
on ℝ. The proof uses only positive real Gamma integrals. -/
theorem integrable_poly_exp_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (2 : ℕ) * Real.exp (-c * |t|)) := by
  have hp (n : ℕ) : IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-c * t))
      (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1)
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (-1 : ℝ) < (n : ℝ)) zero_lt_one hc
    simpa only [Real.rpow_natCast, Real.rpow_one] using h
  have hpos : IntegrableOn (fun t : ℝ => (1 + t) ^ (2 : ℕ) * Real.exp (-c * t))
      (Ioi 0) := by
    apply ((hp 2).add (((hp 1).const_mul 2).add (hp 0))).congr_fun
    · intro t _ht
      simp only [Pi.add_apply, pow_zero, pow_one]
      ring
    · exact measurableSet_Ioi
  have habs : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (2 : ℕ) * Real.exp (-c * |t|))
      (Ioi 0) := by
    apply hpos.congr_fun
    · intro t ht
      simp only [abs_of_pos (mem_Ioi.mp ht)]
    · exact measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, habs⟩
  have hn : IntegrableOn (fun t : ℝ => (1 + |-t|) ^ (2 : ℕ) * Real.exp (-c * |-t|)) (Iio 0) :=
    (show IntegrableOn (fun t : ℝ => (1 + |t|) ^ (2 : ℕ) * Real.exp (-c * |t|)) (Ioi (-(0 : ℝ))) from by simpa only [neg_zero] using habs).comp_neg_Iio
  simpa only [abs_neg] using hn

/-- Gamma is absolutely integrable on every line 0<σ≤1 needed
for Mellin inversion. -/
theorem Gamma_verticalIntegrable_of_pos_le_one {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    Complex.VerticalIntegrable Complex.Gamma σ := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_strip_product_bound
  have hcont : Continuous (fun t : ℝ => Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Complex.continuousAt_Gamma _ ?_).comp
    · fun_prop
    · intro n hn
      have hh := congrArg Complex.re hn
      have hnat : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
        sub_zero, add_zero, Complex.neg_re, Complex.natCast_re] at hh
      linarith
  have hdom := (integrable_poly_exp_abs (show 0 < Real.pi / 2 by positivity)).const_mul (C / σ)
  apply hdom.mono' hcont.aestronglyMeasurable
  filter_upwards with t
  have hnorm : σ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    have h := Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, abs_of_pos hσ] using h
  have hb := hbound σ t (by linarith) hσ1
  have hm := mul_le_mul_of_nonneg_right hnorm
    (norm_nonneg (Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)))
  have hresult : ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (C * (1 + |t|) ^ (2 : ℕ) * Real.exp (-Real.pi * |t| / 2)) / σ := by
    apply (le_div_iff₀ hσ).mpr
    simpa only [mul_comm] using hm.trans hb
  convert hresult using 1 <;> ring

#print axioms integrable_poly_exp_abs
#print axioms Gamma_verticalIntegrable_of_pos_le_one

end LambertDigits.PrimeInputs
