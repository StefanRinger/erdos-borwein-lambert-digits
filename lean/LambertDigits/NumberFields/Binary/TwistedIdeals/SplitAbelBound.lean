import LambertDigits.NumberFields.Binary.TwistedIdeals.UniformSeries
import LambertDigits.NumberFields.Binary.TwistedIdeals.UniformEulerError
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The uniform one-sided logarithmic bound for actual split-prime Abel sums -/
noncomputable section
open LambertDigits.Applications.Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

theorem loglog_three_mul_nonneg {q : ℕ} (hq : 0 < q) :
    0 ≤ Real.log (Real.log (3 * (q : ℝ))) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h3 : (1 : ℝ) ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hlog : Real.log 3 ≤ Real.log (3 * (q : ℝ)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  exact Real.log_nonneg (h3.trans hlog)

/-- Qualitative bound: a fixed constant for all actual
noncontained quadratic characters, all moduli, and every `1<s≤2`.
-/
theorem twistedSplitPrime_abel_upper_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ hq : NeZero q,
      ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic → χ ≠ 1 →
      (¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] K)) →
      ∀ s : ℝ, 1 < s → s ≤ 2 →
      (∑' p : Nat.Primes, twistedSplitPrimeTerm K χ s p) ≤
        C * (1 + Real.log (Real.log (3 * (q : ℝ)))) := by
  obtain ⟨B, hB, hseries⟩ := twistedRealSeries_uniform_bound K
  obtain ⟨E, hE, hEuler⟩ := twistedRealSeries_log_split_error_uniform K
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  refine ⟨(Real.log B + E + 1) / Module.finrank ℚ K, by positivity, ?_⟩
  intro q hq χ hχ hnon hnot s hs hs2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hcompare : 1 + Real.log (q : ℝ) ≤ Real.log (3 * (q : ℝ)) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hlog : Real.log (twistedRealSeries K χ s) ≤
      Real.log B + Real.log (Real.log (3 * (q : ℝ))) := by
    calc
      _ ≤ Real.log (B * (1 + Real.log (q : ℝ))) :=
        Real.log_le_log (twistedRealSeries_pos K χ hχ hs) (hseries q hq χ hχ hnon hnot s hs hs2)
      _ = Real.log B + Real.log (1 + Real.log (q : ℝ)) :=
        Real.log_mul (by positivity) (by positivity)
      _ ≤ _ := add_le_add le_rfl (Real.log_le_log (by positivity) hcompare)
  have he := (abs_le.mp (hEuler q χ hχ s hs)).1
  have ht := loglog_three_mul_nonneg (NeZero.pos q)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  nlinarith [mul_nonneg (add_nonneg hlogB hE) ht]

end LambertDigits.NumberFields.Binary.TwistedIdeals
