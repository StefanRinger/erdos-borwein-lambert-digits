import LambertDigits.Primes.ShortSums.GrowthBlocks

/-! # A uniform weighted block bound from the actual short-sum contract -/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- The absolute constant is chosen before all height, weight, and interval parameters. -/
theorem weighted_blocks (hS : logarithmicSums) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ u σ t : ℝ, 0 < u → u ≤ 1 → (1 / 2 : ℝ) ≤ σ → σ ≤ 2 → 3 ≤ |t| →
        ∀ N R : ℕ, 2 ≤ N → N ≤ R → R ≤ 2 * N → R ≤ Nat.ceil (|t| ^ (2 : ℕ)) →
          ‖∑ n ∈ Ioc N R, powerTerm u σ t n‖ ≤
            C * Real.exp (B * (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t|) := by
  obtain ⟨c, C, hc, hC, hsum⟩ := hS
  refine ⟨C + 100, 1 + 1 / c, by linarith, by positivity, ?_⟩
  intro u σ t hu hu₁ hσ _hσhi ht N R hN hNR hR hRceil
  have hσ0 : 0 ≤ σ := by linarith
  by_cases hNt : (N : ℝ) ≤ |t|
  · have hpartial : ∀ r ∈ Icc N R, ‖∑ n ∈ Ioc N r, logPhase u t n‖ ≤
        C * (N : ℝ) * Real.exp
          (-c * (Real.log (N : ℝ)) ^ (3 : ℕ) / (Real.log |t|) ^ (2 : ℕ)) := by
      intro r hr
      obtain ⟨hrlo, hrhi⟩ := Finset.mem_Icc.mp hr
      exact hsum N r hN hrlo (hrhi.trans hR) u t hu hu₁ hNt
    apply (norm_sum_power_term_vinogradov hN hNR hu hσ0 ht hc hC hpartial).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith
  · have hN3 : 3 ≤ N := by
      have hh : (3 : ℝ) ≤ N := by linarith
      exact_mod_cast hh
    have hb := norm_sum_power_term_large_indices hN3 hNR hR hu hu₁ hσ ht
      (le_of_lt (lt_of_not_ge hNt)) hRceil
    have hlog : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
    have he : 1 ≤ Real.exp ((1 + 1 / c) * (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t|) := by
      apply Real.one_le_exp_iff.mpr
      positivity
    calc
      _ ≤ 100 := hb
      _ ≤ 100 * Real.exp ((1 + 1 / c) * (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t|) := by
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

#print axioms weighted_blocks

end LambertDigits.Primes.ShortSums
