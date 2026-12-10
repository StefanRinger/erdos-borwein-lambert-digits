import LambertDigits.Primes.ShortSums.UniformBlocks
import LambertDigits.Primes.ShortSums.GrowthDyadic
import LambertDigits.Primes.ShortSums.HurwitzTruncation
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # From the short-sum contract to uniform weak Hurwitz growth

Continuation and the remainder 6 are supplied by the already established
truncation theorem. Only the actual Vinogradov sum contract remains.
-/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Complete dyadic assembly on both sides of the line of real part one. -/
theorem hurwitz_growth (hS : logarithmicSums) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ u σ t : ℝ, 0 < u → u ≤ 1 → (1 / 2 : ℝ) ≤ σ → σ ≤ 2 → 3 ≤ |t| →
        ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) (⟨σ, t⟩ : ℂ) -
          (u : ℂ) ^ (-(⟨σ, t⟩ : ℂ))‖ ≤
            C * Real.exp (B * (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t|) *
              (1 + Real.log |t|) := by
  obtain ⟨C, B, hC, hB, hblock⟩ := weighted_blocks hS
  refine ⟨8 + 5 * C, B, by linarith, hB, ?_⟩
  intro u σ t hu hu₁ hσ hσhi ht
  let E : ℝ := Real.exp (B * (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t|)
  let M : ℕ := Nat.ceil (|t| ^ (2 : ℕ))
  let K : ℕ := Nat.ceil (4 * Real.log |t|)
  have ht0 : 0 < |t| := by linarith
  have hσ0 : 0 ≤ σ := by linarith
  have hlog : 1 ≤ Real.log |t| := by
    apply (Real.le_log_iff_exp_le ht0).mpr
    exact Real.exp_one_lt_three.le.trans ht
  have hE : 1 ≤ E := by
    apply Real.one_le_exp_iff.mpr
    positivity
  have hE0 : 0 ≤ E := by linarith
  have hA : 0 ≤ C * E := mul_nonneg hC.le hE0
  have hfirst : ∀ n : ℕ, 1 ≤ n → n ≤ 2 → n ≤ M → ‖powerTerm u σ t n‖ ≤ 1 :=
    fun n hn _ _ => norm_power_term_le_one hu hσ0 hn
  have hblocks : ∀ N R : ℕ, 2 ≤ N → N ≤ R → R ≤ 2 * N → R ≤ M →
      ‖∑ n ∈ Ioc N R, powerTerm u σ t n‖ ≤ C * E :=
    hblock u σ t hu hu₁ hσ hσhi ht
  have hdy := norm_sum_Ioc_dyadic (powerTerm u σ t) hA hfirst hblocks K M le_rfl
    (ceil_sq_le_dyadic ht)
  have hI : Icc 1 M = Ioc 0 M := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  have hdy' : ‖∑ n ∈ Icc 1 M, powerTerm u σ t n‖ ≤
      2 + 5 * Real.log |t| * (C * E) := by
    rw [hI]
    exact hdy.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (dyadic_stages_le hlog) hA))
  have hH := hurwitz_truncation u σ t hu hu₁ hσ hσhi ht
  change ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) (⟨σ, t⟩ : ℂ) -
    (u : ℂ) ^ (-(⟨σ, t⟩ : ℂ)) - ∑ n ∈ Icc 1 M, powerTerm u σ t n‖ ≤ 6 at hH
  calc
    _ = ‖(HurwitzZeta.hurwitzZeta (u : UnitAddCircle) (⟨σ, t⟩ : ℂ) -
          (u : ℂ) ^ (-(⟨σ, t⟩ : ℂ)) - ∑ n ∈ Icc 1 M, powerTerm u σ t n) +
            ∑ n ∈ Icc 1 M, powerTerm u σ t n‖ := by congr 1; ring
    _ ≤ ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) (⟨σ, t⟩ : ℂ) -
          (u : ℂ) ^ (-(⟨σ, t⟩ : ℂ)) - ∑ n ∈ Icc 1 M, powerTerm u σ t n‖ +
            ‖∑ n ∈ Icc 1 M, powerTerm u σ t n‖ := norm_add_le _ _
    _ ≤ 6 + (2 + 5 * Real.log |t| * (C * E)) := add_le_add hH hdy'
    _ = 8 + 5 * Real.log |t| * C * E := by ring
    _ ≤ 8 * E + 5 * Real.log |t| * C * E := by linarith
    _ = E * (8 + 5 * C * Real.log |t|) := by ring
    _ ≤ E * ((8 + 5 * C) * (1 + Real.log |t|)) := by
      apply mul_le_mul_of_nonneg_left _ hE0
      nlinarith
    _ = _ := by dsimp [E]; ring

#print axioms hurwitz_growth

end LambertDigits.Primes.ShortSums
