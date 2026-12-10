import LambertDigits.Profiles.Adaptive.Smooth
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Real-power examples of the root-window profile criterion

The calculus estimates use the width-one square-root window
and do not assume a normality conclusion.
-/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: cor:sqrt (Corollary 8.3), elementary geometry for the example windows. -/
theorem rootWindowHalfScale :
    ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x →
      0 < x ∧ sqrt x ≤ x / 2 := by
  refine ⟨4, ?_⟩
  intro x hx
  have hx4 : (4 : ℝ) ≤ x := by exact_mod_cast hx
  refine ⟨by linarith, ?_⟩
  apply (sqrt_le_iff).mpr
  constructor
  · linarith
  · nlinarith

/-- Paper: cor:sqrt (Corollary 8.3). Comparison of real powers on a fixed
multiplicative scale, including negative exponents. -/
theorem realPowerHalfDoubleComparison {x y a : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hlo : x / 2 ≤ y) (hhi : y ≤ 2 * x) :
    y ^ a ≤ (2 : ℝ) ^ |a| * x ^ a := by
  by_cases ha : 0 ≤ a
  · calc
      y ^ a ≤ (2 * x) ^ a := Real.rpow_le_rpow hy.le hhi ha
      _ = (2 : ℝ) ^ |a| * x ^ a := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le, abs_of_nonneg ha]
  · have ha' : a < 0 := lt_of_not_ge ha
    calc
      y ^ a ≤ (x / 2) ^ a :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlo ha'.le
      _ = (2 : ℝ) ^ |a| * x ^ a := by
        rw [Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_neg ha', Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        ring

/-- Paper: cor:sqrt (Corollary 8.3), analytic example adapter. -/
theorem powerProfileHasDerivAt (C c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => C * y ^ c) (C * c * x ^ (c - 1)) x := by
  simpa only [mul_assoc] using
    (Real.hasDerivAt_rpow_const (p := c) (Or.inl hx.ne')).const_mul C

/-- Paper: cor:sqrt (Corollary 8.3), analytic example adapter. -/
theorem powerProfileDeriv (C c : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ => C * y ^ c) x = C * c * x ^ (c - 1) :=
  (powerProfileHasDerivAt C c hx).deriv

/-- Paper: cor:sqrt (Corollary 8.3). Every positive power satisfies the actual
directed smoothness hypothesis of the paper. One possible constant is 2^|c−1|. -/
theorem powerProfileSmooth {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ N : ℕ, SmoothProfile (fun x : ℝ => C * x ^ c) N 1
      ((2 : ℝ) ^ |c - 1|) := by
  obtain ⟨N, hN⟩ := rootWindowHalfScale
  refine ⟨N, ?_⟩
  refine ⟨by norm_num, Real.one_le_rpow (by norm_num) (abs_nonneg _), ?_, ?_, ?_⟩
  · intro x hx
    exact (powerProfileHasDerivAt C c (hN x hx).1).differentiableAt
  · intro x hx
    rw [powerProfileDeriv C c (hN x hx).1]
    exact mul_pos (mul_pos hC hc) (Real.rpow_pos_of_pos (hN x hx).1 _)
  · intro x x' hx hx' hdist
    simp only [one_mul] at hdist
    have hlow : x / 2 ≤ x' := by
      have := (abs_le.mp (hdist.trans (hN x hx).2)).2
      linarith
    have hhigh : x' ≤ 2 * x := by
      have := (abs_le.mp (hdist.trans (hN x hx).2)).1
      linarith [(hN x hx).1]
    have hpower := realPowerHalfDoubleComparison
      (a := c - 1) (hN x hx).1 (hN x' hx').1 hlow hhigh
    rw [powerProfileDeriv C c (hN x hx).1,
      powerProfileDeriv C c (hN x' hx').1]
    nlinarith [mul_le_mul_of_nonneg_left hpower (mul_pos hC hc).le]

/-- Paper: cor:sqrt (Corollary 8.3). The central spread of a power has exactly exponent c−1/2. -/
theorem powerSpreadEq (C c : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ => C * y ^ c) x * Real.sqrt x =
      C * c * x ^ (c - 1 / 2) := by
  rw [powerProfileDeriv C c hx, Real.sqrt_eq_rpow]
  calc
    C * c * x ^ (c - 1) * x ^ (1 / 2 : ℝ) =
        C * c * (x ^ (c - 1) * x ^ (1 / 2 : ℝ)) := by ring
    _ = C * c * x ^ ((c - 1) + 1 / 2) := by rw [← Real.rpow_add hx]
    _ = C * c * x ^ (c - 1 / 2) := by congr 2 <;> ring

/-- Paper: cor:sqrt (Corollary 8.3). For positive exponents, the spread diverges
exactly above the square-root threshold; the boundary case c=1/2 is covered. -/
theorem powerSpreadIff {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    Tendsto (fun x : ℝ => deriv (fun y : ℝ => C * y ^ c) x * Real.sqrt x)
      atTop atTop ↔ 1 / 2 < c := by
  have heq : (fun x : ℝ => deriv (fun y : ℝ => C * y ^ c) x * Real.sqrt x)
      =ᶠ[atTop] (fun x : ℝ => C * c * x ^ (c - 1 / 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact powerSpreadEq C c hx
  constructor
  · intro hlim
    by_contra hnot
    have hexp : c - 1 / 2 ≤ 0 := by linarith [le_of_not_gt hnot]
    have hlim' := hlim.congr' heq
    obtain ⟨x, hx, hlarge⟩ :=
      ((eventually_ge_atTop (1 : ℝ)).and
        (hlim'.eventually_gt_atTop (C * c))).exists
    have hpower : x ^ (c - 1 / 2) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_le_rpow_of_exponent_le hx hexp)
    nlinarith [mul_le_mul_of_nonneg_left hpower (mul_pos hC hc).le]
  · intro hlarge
    have hlim : Tendsto (fun x : ℝ => C * c * x ^ (c - 1 / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < c - 1 / 2)).const_mul_atTop
        (mul_pos hC hc)
    exact hlim.congr' heq.symm

/-- Paper: cor:sqrt (Corollary 8.3). For c≤0, no invalid positive-derivative
hypothesis is assumed: the integer-valued profile itself is eventually constant. -/
theorem powerProfileEventuallyConstant {C c : ℝ} (hC : 0 < C) (hc : c ≤ 0)
    {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x : ℝ => C * x ^ c) ψ) :
    ∃ z : ℤ, ∀ᶠ k : ℕ in atTop, ψ k = z := by
  change ∀ᶠ k : ℕ in atTop, ψ k = ⌊C * (k : ℝ) ^ c⌋ at hψ
  by_cases hc0 : c = 0
  · subst c
    refine ⟨⌊C⌋, ?_⟩
    filter_upwards [hψ] with k hk
    simpa only [Real.rpow_zero, mul_one] using hk
  · have hcneg : c < 0 := by exact lt_of_le_of_ne hc hc0
    have hp : Tendsto (fun x : ℝ => x ^ c) atTop (𝓝 0) := by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hcneg)
    have hlim : Tendsto (fun k : ℕ => C * (k : ℝ) ^ c) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (hp.comp tendsto_natCast_atTop_atTop).const_mul C
    refine ⟨0, ?_⟩
    filter_upwards [hψ, hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with k hk hsmall
    rw [hk]
    exact Int.floor_eq_zero_iff.mpr
      ⟨mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg k) c), hsmall⟩

end LambertDigits.Profiles.Adaptive
