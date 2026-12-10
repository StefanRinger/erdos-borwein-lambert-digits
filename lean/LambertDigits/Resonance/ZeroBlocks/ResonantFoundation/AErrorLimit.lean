import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AErrorBudget
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Separating the fixed and vanishing errors in A

The collision input below is the literal product `J² ∑ p⁻²`.  The pattern
remainder is the literal count majorant `(J floor(cut))^s rem`.  Neither is
a factorial moment or an event probability.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def aResidualError (k q : ℕ) (C threshold ξ atom : ℝ) (pat : ℕ → ℝ) : ℝ :=
  (∑ s ∈ range (2 * k),
    ((if 2 ≤ s then ξ * C ^ (s - 2) / ((s - 2).factorial : ℝ) else 0) +
      pat s + (s : ℝ) ^ 2 * atom * C ^ (s - 1) / (s.factorial : ℝ))) +
    pat q / threshold ^ q

noncomputable def aFixedError (k q : ℕ) (ε C Csm threshold : ℝ) : ℝ :=
  2 * (Real.exp 1 * C / (2 * k : ℝ)) ^ (2 * k) + ε * Real.exp C +
    (1 + ε) * ((Csm + q) / threshold) ^ q

theorem aFiniteError_le_fixed_add_residual (P : Finset ℕ) (J c t L₀ k q : ℕ)
    (cut ε rem atom C Csm : ℝ) (hε : 0 ≤ ε) (hC : 0 ≤ C) :
    aFiniteError P J c t L₀ k q cut ε rem atom C Csm ≤
      aFixedError k q ε C Csm ((c : ℝ) ^ (t * L₀) / 4) +
      aResidualError k q C ((c : ℝ) ^ (t * L₀) / 4)
        ((J : ℝ) ^ 2 * (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2)) atom
        (fun s => ((J : ℝ) * ⌊cut⌋₊) ^ s * rem) := by
  have hexp := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hC (2 * k)) hε
  have hsum : (∑ s ∈ range (2 * k), ε * C ^ s / (s.factorial : ℝ)) ≤ ε * Real.exp C := by
    simpa only [mul_sum, mul_div_assoc] using hexp
  unfold aFiniteError aMomentError aFixedError aResidualError
  simp only [div_pow]
  simp only [sum_add_distrib, add_div, mul_div_assoc] at hsum ⊢
  linarith

theorem aResidualError_tendsto_zero (k q : ℕ) (C threshold : ℝ)
    (ξ atom : ℕ → ℝ) (pat : ℕ → ℕ → ℝ)
    (hξ : Tendsto ξ atTop (𝓝 0)) (hatom : Tendsto atom atTop (𝓝 0))
    (hpat : ∀ s ≤ max (2 * k) q, Tendsto (fun n => pat n s) atTop (𝓝 0)) :
    Tendsto (fun n => aResidualError k q C threshold (ξ n) (atom n) (pat n)) atTop (𝓝 0) := by
  have hterm (s : ℕ) (hs : s ∈ range (2 * k)) :
      Tendsto (fun n =>
        (if 2 ≤ s then ξ n * C ^ (s - 2) / ((s - 2).factorial : ℝ) else 0) +
          pat n s + (s : ℝ) ^ 2 * atom n * C ^ (s - 1) / (s.factorial : ℝ)) atTop (𝓝 0) := by
    have hcollision : Tendsto (fun n =>
        if 2 ≤ s then ξ n * C ^ (s - 2) / ((s - 2).factorial : ℝ) else 0) atTop (𝓝 0) := by
      by_cases h : 2 ≤ s
      · simp only [if_pos h]
        simpa using (hξ.mul_const (C ^ (s - 2))).div_const ((s - 2).factorial : ℝ)
      · simpa only [if_neg h] using (tendsto_const_nhds (x := (0 : ℝ)))
    have hlocal := (((hatom.const_mul ((s : ℝ) ^ 2)).mul_const
      (C ^ (s - 1))).div_const (s.factorial : ℝ))
    simpa using (hcollision.add (hpat s
      ((Nat.le_of_lt (mem_range.mp hs)).trans (le_max_left _ _)))).add hlocal
  have hsum := tendsto_finsetSum (range (2 * k)) hterm
  have hlast := (hpat q (le_max_right _ _)).div_const (threshold ^ q)
  simpa only [aResidualError, sum_const_zero, zero_div, add_zero] using hsum.add hlast

end LambertDigits.Digits.Foundation.Resonant
