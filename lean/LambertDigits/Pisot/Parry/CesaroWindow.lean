import LambertDigits.Pisot.Parry.RadixTorus

/-! # An elementary Cesaro passage from finite-shift approximations

The approximating test sequence may depend on the requested error. Its mean
need only approach a small constant, rather than already approach zero.
The two finite endpoint contributions are supplied by the existing lemma.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace LambertDigits.Pisot.Parry

theorem norm_cesaro_sub_le_of_pointwise (a b : ℕ → ℂ) (ε : ℝ)
    (hab : ∀ n, ‖a n - b n‖ ≤ ε) {N : ℕ} (hN : 0 < N) :
    ‖(∑ n ∈ range N, a n) / (N : ℂ) -
      (∑ n ∈ range N, b n) / (N : ℂ)‖ ≤ ε := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (∑ n ∈ range N, ‖a n - b n‖) / (N : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hNR.le
    _ ≤ (∑ _n ∈ range N, ε) / (N : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun n _ => hab n) hNR.le
    _ = ε := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_div_cancel_left₀ ε hNR.ne'

/-- Small limiting test means and uniform approximation after a fixed shift
    force the original ordinary Cesaro means to tend to zero. -/
theorem tendsto_cesaro_zero_of_shifted_tests (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (htests : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∃ b : ℕ → ℂ, ∃ z : ℂ,
      ‖z‖ < ε ∧
      Tendsto (fun N : ℕ => (∑ n ∈ range N, b n) / (N : ℂ)) atTop (𝓝 z) ∧
      ∀ n, ‖a (n + k) - b n‖ ≤ ε) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / (N : ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, b, z, hz, hb, hab⟩ := htests (ε / 4) (by positivity)
  have hshift := LambertDigits.Averages.tendsto_cesaro_shift_sub_zero a ha k
  have hs := Metric.tendsto_nhds.mp hshift (ε / 4) (by positivity)
  have hbt := Metric.tendsto_nhds.mp hb (ε / 4) (by positivity)
  filter_upwards [hs, hbt, eventually_ge_atTop (1 : ℕ)] with N hsN hbN hN
  let A : ℂ := (∑ n ∈ range N, a n) / (N : ℂ)
  let S : ℂ := (∑ n ∈ range N, a (n + k)) / (N : ℂ)
  let B : ℂ := (∑ n ∈ range N, b n) / (N : ℂ)
  have hAS : dist A S < ε / 4 := by
    rw [dist_comm]
    simpa only [A, S, dist_eq_norm, sub_zero, ← sub_div] using hsN
  have hSB : dist S B ≤ ε / 4 := by
    simpa only [S, B, dist_eq_norm] using
      norm_cesaro_sub_le_of_pointwise (fun n => a (n + k)) b
        (ε / 4) hab (N := N) (by omega)
  have hBz : dist B z < ε / 4 := hbN
  have hz0 : dist z 0 < ε / 4 := by simpa only [dist_zero_right] using hz
  change dist A 0 < ε
  linarith [dist_triangle A S (0 : ℂ), dist_triangle S B (0 : ℂ),
    dist_triangle B z (0 : ℂ)]

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.norm_cesaro_sub_le_of_pointwise
#print axioms LambertDigits.Pisot.Parry.tendsto_cesaro_zero_of_shifted_tests
