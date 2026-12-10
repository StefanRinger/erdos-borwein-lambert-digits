import LambertDigits.Binary.FourierTruncation

/-!
# Passing from finite cutoff laws to the full Fourier limit

A deterministic two-parameter limit lemma. The cutoff error is uniform in
the outer scale, apart from one common vanishing remainder.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Binary

/-- Uniform approximation with a vanishing scale remainder is enough for
interchanging the two limits; no uniform convergence of the finite laws is assumed. -/
theorem tendsto_of_cutoff_approximation {ι : Type*} {L : Filter ι}
    (f : ι → ℂ) (fcut : ℕ → ι → ℂ) (zcut : ℕ → ℂ) (z : ℂ)
    (error : ℕ → ℝ) (rest : ι → ℝ)
    (hcut : ∀ n, Tendsto (fcut n) L (𝓝 (zcut n)))
    (hz : Tendsto zcut atTop (𝓝 z))
    (herr : Tendsto error atTop (𝓝 0))
    (hrest : Tendsto rest L (𝓝 0))
    (happrox : ∀ n, ∀ᶠ x in L, ‖f x - fcut n x‖ ≤ error n + rest x) :
    Tendsto f L (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hn1 := (Metric.tendsto_nhds.mp hz) (ε / 4) (by positivity)
  have hn2 := herr.eventually_lt_const (by positivity : (0 : ℝ) < ε / 4)
  obtain ⟨n, hzn, hen⟩ := (hn1.and hn2).exists
  have hfc := (Metric.tendsto_nhds.mp (hcut n)) (ε / 4) (by positivity)
  have hre := hrest.eventually_lt_const (by positivity : (0 : ℝ) < ε / 4)
  filter_upwards [hfc, hre, happrox n] with x hx hr ha
  rw [dist_eq_norm] at hx hzn ⊢
  have htri := norm_add_le (f x - fcut n x) (fcut n x - zcut n)
  have htri' := norm_add_le (f x - zcut n) (zcut n - z)
  have hsum : f x - fcut n x + (fcut n x - zcut n) = f x - zcut n := by ring
  have hsum' : f x - zcut n + (zcut n - z) = f x - z := by ring
  rw [hsum] at htri
  rw [hsum'] at htri'
  linarith

#print axioms tendsto_of_cutoff_approximation

end LambertDigits.Binary
