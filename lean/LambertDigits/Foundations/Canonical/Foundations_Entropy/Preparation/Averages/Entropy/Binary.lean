import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Binary entropy: Jensen, monotonicity, smallness near zero

`Real.binEntropy p = -p log p - (1-p) log (1-p)` (nats).  Used to turn the coordinatewise
Fano bounds into a bound by the average mismatch rate.
-/

open Finset Real

namespace LambertDigits.Averages

/-- Concavity of the binary entropy: `∑_j h(p_j) ≤ R · h(mean p)`.
-/
theorem sum_binEntropy_le {R : ℕ} (hR : 0 < R) (p : Fin R → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, binEntropy (p j) ≤ R * binEntropy ((∑ j, p j) / R) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hw : ∑ _j : Fin R, (1 : ℝ) / R = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hJ := (strictConcave_binEntropy.concaveOn).le_map_sum (t := univ)
    (w := fun _ : Fin R => (1 : ℝ) / R) (p := p) (fun _ _ => by positivity) hw
    (fun j _ => hp j)
  simp only [smul_eq_mul] at hJ
  rw [← mul_sum, ← mul_sum] at hJ
  have hmean : (1 / (R : ℝ)) * ∑ j, p j = (∑ j, p j) / R := by ring
  rw [hmean] at hJ
  calc ∑ j, binEntropy (p j) = R * (1 / R * ∑ j, binEntropy (p j)) := by
        field_simp
    _ ≤ R * binEntropy ((∑ j, p j) / R) := mul_le_mul_of_nonneg_left hJ hR'.le

/-- `binEntropy` is monotone on `[0, 1/2]`.
-/
theorem binEntropy_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    binEntropy a ≤ binEntropy b := by
  have h2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  refine binEntropy_strictMonoOn.monotoneOn ⟨ha, ?_⟩ ⟨ha.trans hab, ?_⟩ hab
  · rw [h2]
    linarith
  · rw [h2]
    exact hb

/-- For every `c` and `ε > 0` there is `τ ∈ (0, 1/2]` with `h(τ) + τ c ≤ ε`.
-/
theorem exists_small_binEntropy (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ binEntropy τ + τ * c ≤ ε := by
  have hcont : Continuous fun t : ℝ => binEntropy t + t * c := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont 0 ε hε
  refine ⟨min (δ / 2) (1 / 2), by positivity, min_le_right _ _, ?_⟩
  have hd : dist (min (δ / 2) (1 / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hb := hball _ hd
  simp only [binEntropy_zero, zero_mul, add_zero, Real.dist_eq, sub_zero] at hb
  exact (le_abs_self _).trans hb.le

end LambertDigits.Averages
