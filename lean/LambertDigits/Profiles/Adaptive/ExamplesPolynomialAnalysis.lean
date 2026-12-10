import LambertDigits.Profiles.Adaptive.ExamplesPowerAnalysis
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic

/-! # Nonconstant polynomials: analytic example data

The polynomial estimates are adapted from the smooth-profile analysis
to the square-root window.
-/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: cor:sqrt (Corollary 8.3(a)). The existing leading-term equivalence
gives two fixed explicit bounds. Positive constant polynomials are also allowed. -/
theorem polynomialLeadingTermBounds (Q : Polynomial ℝ)
    (hlc : 0 < Q.leadingCoeff) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧
      Q.leadingCoeff / 2 * x ^ Q.natDegree ≤ Q.eval x ∧
      Q.eval x ≤ 2 * Q.leadingCoeff * x ^ Q.natDegree := by
  have hsmall := Q.isEquivalent_atTop_lead.isLittleO.def
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlead : 0 ≤ Q.leadingCoeff * x ^ Q.natDegree :=
    mul_nonneg hlc.le (pow_nonneg (le_trans zero_le_one hx1) _)
  have herr : |Q.eval x - Q.leadingCoeff * x ^ Q.natDegree| ≤
      (1 / 2 : ℝ) * (Q.leadingCoeff * x ^ Q.natDegree) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hlead] using hx
  obtain ⟨hlo, hup⟩ := abs_le.mp herr
  refine ⟨hx1, ?_, ?_⟩ <;> nlinarith

/-- Paper: cor:sqrt (Corollary 8.3(a)). Nonconstant polynomials with positive
leading coefficient satisfy exactly the paper's smoothness hypothesis,
for a natural-number threshold and a fixed factor G. -/
theorem polynomialSmooth (P : Polynomial ℝ)
    (hdeg : 0 < P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ N : ℕ, ∃ G : ℝ, SmoothProfile (fun x => P.eval x) N 1 G := by
  have hderlc : 0 < P.derivative.leadingCoeff := by
    rw [Polynomial.leadingCoeff_derivative]
    exact mul_pos hlc (by exact_mod_cast hdeg)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (polynomialLeadingTermBounds P.derivative hderlc)
  let N : ℕ := ⌈max a 1⌉₊
  let G : ℝ := 4 * (2 : ℝ) ^ P.derivative.natDegree
  have haN : a ≤ (N : ℝ) := (le_max_left a 1).trans (Nat.le_ceil (max a 1))
  have hG : 1 ≤ G := by
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ P.derivative.natDegree :=
      one_le_pow₀ (by norm_num)
    dsimp only [G]
    nlinarith
  have hbounds (x : ℝ) (hx : (N : ℝ) ≤ x) := ha x (haN.trans hx)
  refine ⟨N, G, by norm_num, hG, ?_, ?_, ?_⟩
  · intro x _hx
    exact P.differentiableAt
  · intro x hx
    have hb := hbounds x hx
    have hp : 0 < P.derivative.leadingCoeff / 2 * x ^ P.derivative.natDegree :=
      mul_pos (div_pos hderlc (by norm_num))
        (pow_pos (lt_of_lt_of_le zero_lt_one hb.1) _)
    simpa only [Polynomial.deriv] using hp.trans_le hb.2.1
  · intro x x' hx hx' hwindow
    simp only [one_mul] at hwindow
    have hb := hbounds x hx
    have hb' := hbounds x' hx'
    have hxpow : sqrt x ≤ x := (Real.sqrt_le_iff).mpr
      ⟨le_trans zero_le_one hb.1, by nlinarith [hb.1]⟩
    have hx'x : x' ≤ 2 * x := by
      have hleft := (abs_le.mp hwindow).1
      linarith
    have hpow : x' ^ P.derivative.natDegree ≤ (2 * x) ^ P.derivative.natDegree :=
      pow_le_pow_left₀ (le_trans zero_le_one hb'.1) hx'x _
    simp only [Polynomial.deriv]
    calc
      P.derivative.eval x' ≤ 2 * P.derivative.leadingCoeff * x' ^ P.derivative.natDegree :=
        hb'.2.2
      _ ≤ 2 * P.derivative.leadingCoeff * (2 * x) ^ P.derivative.natDegree :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = G * (P.derivative.leadingCoeff / 2 * x ^ P.derivative.natDegree) := by
        rw [mul_pow]
        dsimp only [G]
        ring
      _ ≤ G * P.derivative.eval x :=
        mul_le_mul_of_nonneg_left hb.2.1 (le_trans zero_le_one hG)

/-- Paper: cor:sqrt (Corollary 8.3(a)). The fixed positive lower bound
for P' already suffices together with sqrt(x) tending to infinity.
In particular, the linear case is included. -/
theorem polynomialDerivativeSpread (P : Polynomial ℝ)
    (hdeg : 0 < P.natDegree) (hlc : 0 < P.leadingCoeff) :
    Tendsto (fun x : ℝ => deriv (fun y => P.eval y) x * sqrt x) atTop atTop := by
  have hderlc : 0 < P.derivative.leadingCoeff := by
    rw [Polynomial.leadingCoeff_derivative]
    exact mul_pos hlc (by exact_mod_cast hdeg)
  have hroot : Tendsto (fun x : ℝ => (P.derivative.leadingCoeff / 2) * sqrt x)
      atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop (div_pos hderlc (by norm_num))
  apply tendsto_atTop_mono' atTop _ hroot
  filter_upwards [polynomialLeadingTermBounds P.derivative hderlc] with x hx
  have hp : (1 : ℝ) ≤ x ^ P.derivative.natDegree := one_le_pow₀ hx.1
  have hconstant : P.derivative.leadingCoeff / 2 ≤ P.derivative.eval x := by
    have hc : 0 ≤ P.derivative.leadingCoeff / (2 : ℝ) :=
      div_nonneg hderlc.le (by norm_num)
    have hprod := mul_le_mul_of_nonneg_left hp hc
    simpa only [mul_one] using hprod.trans hx.2.1
  simpa only [Polynomial.deriv] using
    mul_le_mul_of_nonneg_right hconstant (Real.sqrt_nonneg x)

end LambertDigits.Profiles.Adaptive
