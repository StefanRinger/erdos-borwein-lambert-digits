import LambertDigits.Divisors.ProgressionPeriodic
import Mathlib.Topology.MetricSpace.Cauchy

/-! # Closing uniformly approximated progression means -/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Divisors

/-- Uniformly accurate convergent truncations force the original means
to converge; their limit retains the same uniform truncation error. -/
theorem tendsto_of_uniform_approximations
    (F : ℕ → ℝ) (approx : ℕ → ℕ → ℝ) (μ ε : ℕ → ℝ) (k : ℕ)
    (hε : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ H, k ≤ H → Tendsto (approx H) atTop (𝓝 (μ H)))
    (herror : ∀ H, k ≤ H → ∀ N, |F N - approx H N| ≤ ε H) :
    ∃ L : ℝ, Tendsto F atTop (𝓝 L) ∧
      (∀ H, k ≤ H → |L - μ H| ≤ ε H) ∧
      (∀ B : ℝ, (∀ H, k ≤ H → μ H ≤ B) → L ≤ B) := by
  have hCauchy : CauchySeq F := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    obtain ⟨H, hεH, hH⟩ :=
      ((hε.eventually_lt_const (by linarith : (0 : ℝ) < δ / 4)).and
        (eventually_ge_atTop k)).exists
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (happrox H hH)
      (δ / 4) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm' := hN m hm
    have hn' := hN n hn
    rw [Real.dist_eq] at hm' hn' ⊢
    have hFm := herror H hH m
    have hFn := herror H hH n
    have h1 := abs_sub_le (F m) (approx H m) (μ H)
    have h2 := abs_sub_le (F n) (approx H n) (μ H)
    have h3 := abs_sub_le (F m) (μ H) (F n)
    rw [abs_sub_comm (μ H) (F n)] at h3
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hlimit (H : ℕ) (hH : k ≤ H) : |L - μ H| ≤ ε H :=
    le_of_tendsto (hL.sub (happrox H hH)).abs
      (Eventually.of_forall (herror H hH))
  refine ⟨L, hL, hlimit, ?_⟩
  intro B hB
  have hBlim : Tendsto (fun H => B + ε H) atTop (𝓝 B) := by
    simpa only [add_zero] using hε.const_add B
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hBlim
  filter_upwards [eventually_ge_atTop k] with H hH
  have h1 := (abs_le.mp (hlimit H hH)).2
  have h2 := hB H hH
  linarith

/-- The convenient bounded-mean form used when removing the divisor cutoff. -/
theorem tendsto_le_of_uniform_approximations
    (F : ℕ → ℝ) (approx : ℕ → ℕ → ℝ) (μ ε : ℕ → ℝ) (k : ℕ)
    (hε : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ H, k ≤ H → Tendsto (approx H) atTop (𝓝 (μ H)))
    (herror : ∀ H, k ≤ H → ∀ N, |F N - approx H N| ≤ ε H)
    (B : ℝ) (hB : ∀ H, k ≤ H → μ H ≤ B) :
    ∃ L : ℝ, Tendsto F atTop (𝓝 L) ∧ L ≤ B ∧
      ∀ H, k ≤ H → |L - μ H| ≤ ε H := by
  obtain ⟨L, hL, herr, hupper⟩ :=
    tendsto_of_uniform_approximations F approx μ ε k hε happrox herror
  exact ⟨L, hL, hupper B hB, herr⟩

#print axioms tendsto_of_uniform_approximations
#print axioms tendsto_le_of_uniform_approximations
end LambertDigits.Divisors
