import LambertDigits.Primes.Shifted.ReciprocalCounting
import LambertDigits.Primes.Shifted.WeightedCover

/-! # Weighted reciprocal tails of logarithmically sparse sets -/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: a logarithmic counting bound gives a power-decaying
weighted reciprocal tail, uniformly for every finite upper cutoff.
-/
theorem weighted_reciprocal_tail_of_log_counting {S : Set ℕ} (hS : HasLogCountingBound S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 3 ≤ Y →
      (∑ a ∈ (Ioc Y X).filter (fun a => a ∈ S),
        (1 : ℝ) / a * (Real.log (a : ℝ)) ^ (-δ)) ≤
      C * (Real.log (Y : ℝ)) ^ (-δ) := by
  obtain ⟨C, hC, hcount⟩ := hS
  have hr : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨4 * C / (1 - (2 : ℝ) ^ (-δ)), div_pos (by positivity) (by linarith), ?_⟩
  intro X Y hY
  let E : ℕ → Finset ℕ := fun i =>
    (Ioc (logShell Y i) (logShell Y (i + 1))).filter (fun a => a ∈ S)
  let f : ℕ → ℝ := fun a => (1 : ℝ) / a * (Real.log (a : ℝ)) ^ (-δ)
  have hf (a : ℕ) : 0 ≤ f a := by
    dsimp [f]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
  have hc : ∀ a ∈ (Ioc Y X).filter (fun a => a ∈ S), ∃ i, a ∈ E i := by
    intro a ha
    obtain ⟨haI, haS⟩ := mem_filter.mp ha
    obtain ⟨i, hi0, hi1⟩ := exists_logShell_index (by omega : 2 ≤ Y) (mem_Ioc.mp haI).1
    exact ⟨i, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi0, hi1⟩, haS⟩⟩
  have hb (i : ℕ) : (∑ a ∈ E i, f a) ≤
      (4 * C) * (Real.log (logShell Y i : ℝ)) ^ (-δ) := by
    have hQ : 3 ≤ logShell Y i := hY.trans (logShell_ge (by omega) i)
    have hlQ : 0 < Real.log (logShell Y i : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < logShell Y i by omega))
    have hmass := reciprocal_mass_squaring_shell S hC hcount hQ
    have hE : E i = (Ioc (logShell Y i) (logShell Y i ^ 2)).filter (fun a => a ∈ S) := by
      simp only [E, logShell_succ]
    have hterm (a : ℕ) (ha : a ∈ E i) :
        f a ≤ (1 : ℝ) / a * (Real.log (logShell Y i : ℝ)) ^ (-δ) := by
      obtain ⟨haI, haS⟩ := mem_filter.mp ha
      have hqa : logShell Y i < a := (mem_Ioc.mp haI).1
      have hl : Real.log (logShell Y i : ℝ) ≤ Real.log (a : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < logShell Y i by omega)) (by exact_mod_cast hqa.le)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hlQ hl (by linarith)) (by positivity)
    have hh := sum_le_sum hterm
    rw [← sum_mul, hE] at hh
    simpa only [hE] using hh.trans
      (mul_le_mul_of_nonneg_right hmass (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))
  exact sum_le_log_shell_cover _ E f hf hc (by omega : 2 ≤ Y) hδ (by positivity) hb

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.weighted_reciprocal_tail_of_log_counting
