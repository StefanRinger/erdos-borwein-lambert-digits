import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential Gamma decay on the required vertical strip

The reflection formula and beta integral replace a separate Stirling
import. Every analytic input comes from Mathlib, with no additional assumption.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace LambertDigits.PrimeInputs

/-- Reflection on Re(s)=1/2 in a form useful for norm bounds. -/
theorem norm_Gamma_half_sq (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) := by
  have hc : 1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      conj ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    simp only [map_add, map_div₀, map_one, map_ofNat, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have hs : Complex.sin ((Real.pi : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      (Real.cosh (Real.pi * t) : ℂ) := by
    have he : (Real.pi : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        (Real.pi : ℂ) / 2 + ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [he, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      one_mul, zero_mul, add_zero, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hh := congrArg norm
    (Complex.Gamma_mul_Gamma_one_sub ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
  rw [hc, Complex.Gamma_conj, norm_mul, Complex.norm_conj, hs, norm_div,
    Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos (Real.cosh_pos _)] at hh
  simpa only [pow_two] using hh

/-- The explicit exponential bound on the reflection line. -/
theorem norm_Gamma_half_le (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2) := by
  have hcosh : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    have he : Real.cosh (Real.pi * |t|) = Real.cosh (Real.pi * t) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, mul_neg, Real.cosh_neg]
    rw [← he, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |t|))]
  have hsq : ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2)) ^ 2 := by
    rw [norm_Gamma_half_sq]
    calc
      _ ≤ Real.pi / (Real.exp (Real.pi * |t|) / 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        norm_num only [Nat.cast_ofNat]
        rw [show (2 : ℝ) * (-Real.pi * |t| / 2) = -(Real.pi * |t|) by ring,
          Real.exp_neg]
        ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp hsq

/-- The beta integral with positive real parameters as a real integral. -/
theorem betaIntegral_ofReal (a b : ℝ) :
    Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ x : ℝ in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
  rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

/-- The triangle inequality for the complex beta integral. -/
theorem norm_betaIntegral_le_real {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    ‖Complex.betaIntegral s t‖ ≤
      Real.Gamma s.re * Real.Gamma t.re / Real.Gamma (s.re + t.re) := by
  have hreal : (∫ x : ℝ in (0 : ℝ)..1,
      x ^ (s.re - 1) * (1 - x) ^ (t.re - 1)) =
        Real.Gamma s.re * Real.Gamma t.re / Real.Gamma (s.re + t.re) := by
    have h := Complex.betaIntegral_eq_Gamma_mul_div (s.re : ℂ) (t.re : ℂ) hs ht
    rw [betaIntegral_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_div] at h
    exact Complex.ofReal_injective h
  rw [← hreal, Complex.betaIntegral]
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  have hsub : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  rw [hsub, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
  simp only [Complex.sub_re, Complex.one_re]

/-- Shifting a vertical Gamma line to the right using beta.
The real quotient is independent of the imaginary component. -/
theorem norm_Gamma_le_shift {s : ℂ} (hs : 0 < s.re) {b : ℝ} (hb : 0 < b) :
    ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + (b : ℂ))‖ *
      (Real.Gamma s.re / Real.Gamma (s.re + b)) := by
  have hrel := congrArg norm (Complex.Gamma_mul_Gamma_eq_betaIntegral (t := (b : ℂ)) hs hb)
  rw [norm_mul, norm_mul, Complex.Gamma_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hb)] at hrel
  have hbeta := norm_betaIntegral_le_real hs (show 0 < (b : ℂ).re from hb)
  have hbGamma := Real.Gamma_pos_of_pos hb
  apply (mul_le_mul_iff_left₀ hbGamma).mp
  calc
    ‖Complex.Gamma s‖ * Real.Gamma b =
        ‖Complex.Gamma (s + (b : ℂ))‖ * ‖Complex.betaIntegral s (b : ℂ)‖ := by
      exact hrel
    _ ≤ ‖Complex.Gamma (s + (b : ℂ))‖ *
        (Real.Gamma s.re * Real.Gamma b / Real.Gamma (s.re + b)) :=
      mul_le_mul_of_nonneg_left hbeta (norm_nonneg _)
    _ = _ := by ring

/-- On Re(s)=5/2, two recurrence steps from Re(s)=1/2 suffice. -/
theorem norm_Gamma_five_halves_le (t : ℝ) :
    ‖Complex.Gamma ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * (1 + |t|) ^ (2 : ℕ) *
        (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2)) := by
  have hn1 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num at h'
  have hn3 : (3 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num at h'
  have he3 : (3 / 2 : ℂ) + (t : ℂ) * Complex.I =
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + 1 := by ring
  have he5 : (5 / 2 : ℂ) + (t : ℂ) * Complex.I =
      ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) + 1 := by ring
  have h1 : ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 + |t| := by
    calc
      _ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by norm_num [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h3 : ‖(3 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 2 * (1 + |t|) := by
    calc
      _ ≤ ‖(3 / 2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by norm_num [norm_mul, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg t]
  rw [he5, Complex.Gamma_add_one _ hn3, he3, Complex.Gamma_add_one _ hn1,
    norm_mul, norm_mul]
  rw [he3] at h3
  calc
    _ ≤ (2 * (1 + |t|)) * ((1 + |t|) *
        (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2))) := by
      apply mul_le_mul h3
      · exact mul_le_mul h1 (norm_Gamma_half_le t) (norm_nonneg _) (by positivity)
      · positivity
      · positivity
    _ = _ := by ring

/-- Above |Im(s)|=1, the recurrence causes no enlargement. -/
theorem norm_Gamma_le_add_one {s : ℂ} (hs : 1 ≤ |s.im|) :
    ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + 1)‖ := by
  have hnorm : 1 ≤ ‖s‖ := hs.trans (Complex.abs_im_le_norm s)
  have hs0 : s ≠ 0 := by intro h; subst s; norm_num at hnorm
  rw [Complex.Gamma_add_one s hs0, norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg (Complex.Gamma s))

/-- The positive real Gamma quotient stays bounded on the required
compact interval; its constant depends on no analytic parameters. -/
theorem exists_Gamma_ratio_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, (7 / 8 : ℝ) ≤ a → a ≤ 2 →
      Real.Gamma a / Real.Gamma (5 / 2) ≤ C := by
  have hcont : ContinuousOn (fun a : ℝ => Real.Gamma a / Real.Gamma (5 / 2))
      (Icc (7 / 8 : ℝ) 2) := by
    apply ContinuousOn.div_const
    apply Real.differentiableOn_Gamma_Ioi.continuousOn.mono
    intro a ha
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 8) ha.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha hb
  exact (le_abs_self _).trans ((hC a ⟨ha, hb⟩).trans (le_max_left _ _))

/-- Beta, reflection and recurrence give the uniform exponential decay
needed for contour shifting. The harmless quadratic factor replaces
the more precise power in Stirling. -/
theorem exists_Gamma_shifted_strip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ,
      -(1 / 8 : ℝ) ≤ σ → σ ≤ 1 →
      ‖Complex.Gamma (((σ : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤
        C * (1 + |t|) ^ (2 : ℕ) * Real.exp (-Real.pi * |t| / 2) := by
  obtain ⟨C, hC, hratio⟩ := exists_Gamma_ratio_bound
  refine ⟨2 * C * Real.sqrt (2 * Real.pi), by positivity, ?_⟩
  intro σ t hσlo hσhi
  have hre : 0 < (((σ : ℂ) + (t : ℂ) * Complex.I) + 1).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.one_re]
    linarith
  have hb : 0 < (3 / 2 : ℝ) - σ := by linarith
  have hshift := norm_Gamma_le_shift hre hb
  have he : (((σ : ℂ) + (t : ℂ) * Complex.I) + 1) +
      (((3 / 2 : ℝ) - σ : ℝ) : ℂ) = (5 / 2 : ℂ) + (t : ℂ) * Complex.I := by
    push_cast
    ring
  have hre_eq : (((σ : ℂ) + (t : ℂ) * Complex.I) + 1).re = σ + 1 := by simp
  rw [he, hre_eq, show σ + 1 + (3 / 2 - σ) = (5 / 2 : ℝ) by ring] at hshift
  have hratio' := hratio (σ + 1) (by linarith) (by linarith)
  calc
    _ ≤ ‖Complex.Gamma ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
        (Real.Gamma (σ + 1) / Real.Gamma (5 / 2)) := hshift
    _ ≤ ‖Complex.Gamma ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ * C :=
      mul_le_mul_of_nonneg_left hratio' (norm_nonneg _)
    _ ≤ (2 * (1 + |t|) ^ (2 : ℕ) *
        (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2))) * C :=
      mul_le_mul_of_nonneg_right (norm_Gamma_five_halves_le t) hC.le
    _ = _ := by ring

/-- Exponential Gamma decay on the closed strip away from its only pole,
with a constant independent of σ and t. -/
theorem exists_Gamma_strip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ,
      -(1 / 8 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ |t| →
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ (2 : ℕ) * Real.exp (-Real.pi * |t| / 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_shifted_strip_bound
  refine ⟨C, hC, ?_⟩
  intro σ t hσlo hσhi ht
  exact (norm_Gamma_le_add_one (by simpa using ht)).trans (hbound σ t hσlo hσhi)

/-- One uniform estimate also covers the neighborhood of the pole.
At z=0 the left side is zero; elsewhere it follows from recurrence. -/
theorem exists_Gamma_strip_product_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ,
      -(1 / 8 : ℝ) ≤ σ → σ ≤ 1 →
      ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ *
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (1 + |t|) ^ (2 : ℕ) * Real.exp (-Real.pi * |t| / 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_shifted_strip_bound
  refine ⟨C, hC, ?_⟩
  intro σ t hσlo hσhi
  by_cases hs : (σ : ℂ) + (t : ℂ) * Complex.I = 0
  · rw [hs, norm_zero, zero_mul]
    positivity
  · rw [← norm_mul, ← Complex.Gamma_add_one _ hs]
    exact hbound σ t hσlo hσhi

/-- The elementary δ⁻¹ bound on the part of the left contour side with |t|≤1.
No unproved Stirling statement near zero is used. -/
theorem exists_Gamma_strip_near_zero_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ,
      -(1 / 8 : ℝ) ≤ σ → σ ≤ 1 → σ ≠ 0 → |t| ≤ 1 →
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / |σ| := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_strip_product_bound
  refine ⟨4 * C, by positivity, ?_⟩
  intro σ t hσlo hσhi hσ ht
  apply (le_div_iff₀ (abs_pos.mpr hσ)).mpr
  have hnorm : |σ| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hsmall : Real.exp (-Real.pi * |t| / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg Real.pi_pos.le (abs_nonneg t)
    linarith
  calc
    _ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ *
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      calc
        _ = |σ| * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ C * (1 + |t|) ^ (2 : ℕ) * Real.exp (-Real.pi * |t| / 2) :=
      hbound σ t hσlo hσhi
    _ ≤ C * (1 + |t|) ^ (2 : ℕ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ C * (1 + |t|) ^ (2 : ℕ))
    _ ≤ _ := by
      have hsq : (1 + |t|) ^ (2 : ℕ) ≤ 4 := by nlinarith [abs_nonneg t]
      nlinarith [mul_le_mul_of_nonneg_left hsq hC.le]

#print axioms exists_Gamma_strip_bound
#print axioms exists_Gamma_strip_product_bound
#print axioms exists_Gamma_strip_near_zero_bound

end LambertDigits.PrimeInputs
