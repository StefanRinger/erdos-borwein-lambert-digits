import LambertDigits.Divisors.PolynomialDisplacement
import LambertDigits.Applications.Classical.Approximation
import LambertDigits.Applications.Classical.BaseAdicConsequences

/-! # The exact base-adic bound from small integer displacements

This algebraic adapter reuses the established interval and scale argument.
The following moment-average module will discharge its smallness input.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical LambertDigits.Averages
open scoped Classical BigOperators Topology
namespace LambertDigits.Divisors

/-- Subtracting the same integer displacement exposes a positive
distance from every B-adic approximation of shorter denominator. -/
theorem badic_scaled_error_lower {B h N : ℕ} (hB : 2 ≤ B) (hhN : h ≤ N)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) (p : ℤ)
    (hsmall : thinMajorant B c N <
      LambertDigits.Averages.circDist (lambertSeries B c) 0 / 2) :
    LambertDigits.Averages.circDist (lambertSeries B c) 0 / 2 <
      (B : ℝ) ^ N * |lambertSeries B c - (p : ℝ) / (B : ℝ) ^ h| := by
  let x := lambertSeries B c
  obtain ⟨z, hz⟩ := thin_displacement_integer hB hc N
  let k : ℤ := (B : ℤ) ^ (N - h) * p
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hscale : (B : ℝ) ^ N * ((p : ℝ) / (B : ℝ) ^ h) = (k : ℝ) := by
    have hN : N = (N - h) + h := (Nat.sub_add_cancel hhN).symm
    rw [hN, pow_add]
    dsimp [k]
    push_cast
    field_simp
  have hid : x - ((k - z : ℤ) : ℝ) =
      (B : ℝ) ^ N * (x - (p : ℝ) / (B : ℝ) ^ h) - thinDisplacement B c N := by
    dsimp [x] at *
    push_cast
    nlinarith [hscale]
  have hdist : LambertDigits.Averages.circDist x 0 ≤
      (B : ℝ) ^ N * |x - (p : ℝ) / (B : ℝ) ^ h| + |thinDisplacement B c N| := by
    calc
      _ ≤ |x - ((k - z : ℤ) : ℝ)| := by
        simpa only [sub_zero] using LambertDigits.Averages.circDist_le_abs_sub_int x 0 (k - z)
      _ = |(B : ℝ) ^ N * (x - (p : ℝ) / (B : ℝ) ^ h) - thinDisplacement B c N| := by rw [hid]
      _ ≤ |(B : ℝ) ^ N * (x - (p : ℝ) / (B : ℝ) ^ h)| + |thinDisplacement B c N| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_of_pos (pow_pos hB0 N)]
  have hD := abs_thinDisplacement_le hB hc N
  dsimp [x] at hdist
  linarith

/-- The strict estimate at every sufficiently large position follows from
small actual displacements in each fixed multiplicative interval. -/
theorem badic_bound_of_small_displacements {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ)
    (hc : CoefficientPolynomialBound c)
    (hsmall : ∀ C : ℝ, 0 < C → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ h : ℕ in atTop, ∃ N : ℕ, h ≤ N ∧
        (N : ℝ) ≤ (1+δ)*(h : ℝ) ∧ thinMajorant B c N < C)
    (hx : ∀ z : ℤ, lambertSeries B c ≠ (z : ℝ)) :
    BadicApproximationBound B (lambertSeries B c) := by
  intro η hη
  let d := LambertDigits.Averages.circDist (lambertSeries B c) 0
  have hd : 0 < d := by
    dsimp [d, LambertDigits.Averages.circDist]
    simp only [sub_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr (hx (round (lambertSeries B c))))
  have hgood := hsmall (d/2) (by positivity) (η/2) (by positivity)
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := zero_lt_one.trans hBr
  have harg : Tendsto (fun h : ℕ => -(η / 2) * (h : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by linarith : -(η / 2) < 0)).mpr
      tendsto_natCast_atTop_atTop
  have hdecay := (tendsto_rpow_atBot_of_base_gt_one (B : ℝ) hBr).comp harg
  have hdecaySmall : ∀ᶠ h : ℕ in atTop,
      (B : ℝ) ^ (-(η / 2) * (h : ℝ)) < d / 2 :=
    hdecay.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < d / 2))
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.mp (hgood.and hdecaySmall)
  refine ⟨max h₀ 1, le_max_right _ _, ?_⟩
  intro h hh p
  obtain ⟨⟨N, hhN, hNupper, hNsmall⟩, hdec⟩ := hh₀ h ((le_max_left _ _).trans hh)
  have hlower := badic_scaled_error_lower hB hhN hc p hNsmall
  have hpN : (B : ℝ) ^ N ≤ (B : ℝ) ^ ((1 + η / 2) * (h : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hBr.le hNupper
  have hproduct : (B : ℝ) ^ (-(1 + η) * (h : ℝ)) * (B : ℝ) ^ N < d / 2 := by
    calc
      _ ≤ (B : ℝ) ^ (-(1 + η) * (h : ℝ)) *
          (B : ℝ) ^ ((1 + η / 2) * (h : ℝ)) :=
        mul_le_mul_of_nonneg_left hpN (Real.rpow_nonneg hB0.le _)
      _ = (B : ℝ) ^ (-(η / 2) * (h : ℝ)) := by
        rw [← Real.rpow_add hB0]
        congr 1
        ring
      _ < _ := hdec
  apply (mul_lt_mul_iff_right₀ (pow_pos hB0 N)).mp
  simpa only [mul_comm] using hproduct.trans hlower

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.badic_scaled_error_lower
#print axioms LambertDigits.Divisors.badic_bound_of_small_displacements
