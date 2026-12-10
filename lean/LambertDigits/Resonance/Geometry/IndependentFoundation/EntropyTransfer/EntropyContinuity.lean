import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyAlphabet
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fixed-alphabet continuity and the uniform-law entropy criterion

The alphabet in every continuity assertion below is fixed. In particular,
no modulus from this file may be used with a length-dependent alphabet.
The long-word argument later first passes to fixed short words.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

theorem continuous_finiteEntropy {α : Type*} [Fintype α] :
    Continuous (finiteEntropy : (α → ℝ) → ℝ) := by
  unfold finiteEntropy
  fun_prop

/-- The modulus depends on the fixed alphabet and the requested tolerance. -/
theorem exists_delta_finiteEntropy {α : Type*} [Fintype α] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p q : α → ℝ, (∀ a, p a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a, q a ∈ Set.Icc (0 : ℝ) 1) → (∀ a, |p a - q a| ≤ δ) →
        |finiteEntropy p - finiteEntropy q| ≤ ε := by
  let η := ε / ((Fintype.card α : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hu : UniformContinuousOn negMulLog (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_negMulLog.continuousOn
  obtain ⟨δ, hδ, hδimp⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  refine ⟨δ / 2, by positivity, ?_⟩
  intro p q hp hq hclose
  have hcoord (a : α) : |negMulLog (p a) - negMulLog (q a)| ≤ η := by
    have hdist : dist (p a) (q a) < δ := by rw [Real.dist_eq]; linarith [hclose a]
    exact (hδimp (p a) (hp a) (q a) (hq a) hdist).le
  calc |finiteEntropy p - finiteEntropy q|
      = |∑ a, (negMulLog (p a) - negMulLog (q a))| := by
        rw [finiteEntropy, finiteEntropy, sum_sub_distrib]
    _ ≤ ∑ a, |negMulLog (p a) - negMulLog (q a)| := abs_sum_le_sum_abs _ _
    _ ≤ (Fintype.card α : ℝ) * η := by
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        sum_le_sum (fun a (_ : a ∈ (univ : Finset α)) => hcoord a)
    _ ≤ ε := by
      dsimp [η]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith

theorem finiteEntropy_uniform {α : Type*} [Fintype α] [Nonempty α] :
    finiteEntropy (fun _ : α => 1 / (Fintype.card α : ℝ)) = log (Fintype.card α) := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hzero : finiteKL (fun _ : α => 1 / (Fintype.card α : ℝ))
      (fun _ => 1 / (Fintype.card α : ℝ)) = 0 := by
    simp only [finiteKL, div_self (one_div_ne_zero hc), log_one, mul_zero, sum_const_zero]
  have h := finiteKL_uniform_eq_entropy_gap
    (fun _ : α => 1 / (Fintype.card α : ℝ)) sum_uniform
  rw [hzero] at h
  linarith

/-- Normalization is only needed eventually, allowing empty empirical samples at zero. -/
theorem law_tendsto_uniform_of_entropy {ν α : Type*} [Fintype α]
    [Nonempty α] {l : Filter ν} (p : ν → α → ℝ)
    (hp : ∀ n a, 0 ≤ p n a) (hsum : ∀ᶠ n in l, ∑ a, p n a = 1)
    (hH : Tendsto (fun n => finiteEntropy (p n)) l (𝓝 (log (Fintype.card α))))
    (a : α) :
    Tendsto (fun n => p n a) l (𝓝 (1 / (Fintype.card α : ℝ))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hbelow : log (Fintype.card α) - ε ^ 2 / 4 < log (Fintype.card α) := by
    nlinarith [sq_pos_of_pos hε]
  filter_upwards [hH.eventually (lt_mem_nhds hbelow), hsum] with n hn hn1
  have hpin := finiteL1_uniform_sq_le_entropy_gap (p n) (hp n) hn1
  have hcoord := abs_sub_le_finiteL1 (p n) (fun _ => 1 / (Fintype.card α : ℝ)) a
  have hl0 := finiteL1_nonneg (p n) (fun _ => 1 / (Fintype.card α : ℝ))
  rw [Real.dist_eq]
  nlinarith [abs_nonneg (p n a - 1 / (Fintype.card α : ℝ))]

namespace Sample

theorem exists_delta_H_of_law_close {ι κ α : Type*} [Fintype α] [DecidableEq α]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : Sample ι) (Q : Sample κ) (X : ι → α) (Y : κ → α),
      (∀ a, |S.law X a - Q.law Y a| ≤ δ) → |S.H X - Q.H Y| ≤ ε := by
  obtain ⟨δ, hδ, hcont⟩ := exists_delta_finiteEntropy (α := α) hε
  refine ⟨δ, hδ, ?_⟩
  intro S Q X Y hclose
  rw [S.H_eq_finiteEntropy X, Q.H_eq_finiteEntropy Y]
  exact hcont _ _ (fun a => ⟨S.law_nonneg X a, S.law_le_one X a⟩)
    (fun a => ⟨Q.law_nonneg Y a, Q.law_le_one Y a⟩) hclose

end Sample

end
end LambertDigits.Digits.Foundation.EntropyTransfer
