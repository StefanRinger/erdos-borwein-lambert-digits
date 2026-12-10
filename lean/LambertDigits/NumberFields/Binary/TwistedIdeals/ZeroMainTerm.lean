import LambertDigits.NumberFields.Binary.TwistedIdeals.SplitComparison
import LambertDigits.NumberFields.Binary.TwistedIdeals.PrefixMean
import LambertDigits.NumberFields.Binary.TwistedIdeals.LinearMainTerm

/-! # Exact vanishing of the periodic norm mean by qualitative splitting -/
noncomputable section
open LambertDigits.Applications.Classical Finset Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
include hχ

theorem twistedCoefficient_prefix (N : ℕ) :
    (∑ n ∈ Icc 1 N, twistedCoefficient K χ n) =
      (twistedIdealPrefix K q (realCharacter χ) N : ℂ) := by
  simp only [twistedIdealPrefix, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [twistedCoefficient, Complex.ofReal_mul, Complex.ofReal_natCast,
    realCharacter_cast χ hχ]

theorem twistedIdealMainCoefficient_eq_zero (hnon : χ ≠ 1)
    (hnot : ¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] K)) :
    twistedIdealMainCoefficient K q (realCharacter χ) = 0 := by
  have hmean := (twistedIdealPrefix_div_tendsto K q (NeZero.pos q) (realCharacter χ)
    (realCharacter_abs_le_one χ hχ)).ofReal
  have hmean' : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, twistedCoefficient K χ k) / n)
      atTop (𝓝 (twistedIdealMainCoefficient K q (realCharacter χ) : ℂ)) := by
    simpa only [twistedCoefficient_prefix K χ hχ, Complex.ofReal_div, Complex.ofReal_natCast] using hmean
  obtain ⟨C, hC⟩ := twistedRealSeries_log_bounded_of_no_quadratic_embedding K χ hχ hnon hnot
  have hz := linearMainTerm_eq_zero_of_log_bounded (twistedCoefficient K χ)
    (twistedIdealMainCoefficient K q (realCharacter χ) : ℂ) hmean'
    (fun s hs => twistedCoefficient_LSeriesSummable K χ hχ hs) C (by
      filter_upwards [hC, self_mem_nhdsWithin] with s hcs hs
      rw [← twistedRealSeries_eq_LSeries K χ hχ s, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (twistedRealSeries_pos K χ hχ hs)]
      exact hcs)
  exact_mod_cast hz

omit hχ in
/-- Qualitative bound: the actual uniform twisted ideal
bound, with no character-norm-surjectivity, reciprocity, or density assumption.
-/
theorem twistedIdealPrefix_uniform_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ hq : NeZero q,
      ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic → χ ≠ 1 →
      (¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] K)) →
      ∀ N : ℕ, 0 < N →
      |twistedIdealPrefix K q (realCharacter χ) N| ≤
        C * ((q : ℝ) ^ Module.finrank ℚ K + q * (N : ℝ) ^ idealBoundaryExponent K) := by
  obtain ⟨C, hC, h⟩ := twistedIdealPrefix_with_main_term K
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ hnon hnot N hN
  have hh := h q (NeZero.pos q) (realCharacter χ) (realCharacter_abs_le_one χ hχ) N hN
  simpa only [twistedIdealMainCoefficient_eq_zero K χ hχ hnon hnot, zero_mul, sub_zero] using hh

end LambertDigits.NumberFields.Binary.TwistedIdeals
