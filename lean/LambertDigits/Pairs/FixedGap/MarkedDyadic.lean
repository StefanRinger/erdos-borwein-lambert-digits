import LambertDigits.Pairs.FixedGap.MarkedScales
import LambertDigits.Pairs.FixedGap.DyadicPhase
import LambertDigits.Pairs.FixedGap.CentralNormalization

/-! # The complete marked local law at every real scale -/

noncomputable section
open Filter Finset
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), remove the fixed
common mark cuts only after the scale limit; the exact count divided by
p₀ and the actual phase mass then differ by o(1). -/
theorem markedRelativeDifferenceTendsto (hProgressions : UniformProgressionLaw)
    (hMismatch : RelativeMarkMismatch) {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (hb : 1 ≤ b) (m : ℤ)
    (S : Set (ℤ × ℤ)) :
    Tendsto (fun u : ℝ => dyadicEventMass (exactEvent d b m S) u/centralMass u -
      dyadicEventMass (phaseEvent d b m S) u) atTop (𝓝 0) := by
  obtain ⟨C, _hC, hbound⟩ := markedRelativeComparison hProgressions hMismatch d b hb m
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcut : Tendsto (fun y : ℕ => 8*markCutoffError y (2*y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using markCutoffDiagonalTendsto.const_mul 8
  have hSlarge : ∀ᶠ y : ℕ in atTop, ∀ p ∈ d.S₀, p ≤ y := by
    apply eventually_atTop.mpr
    refine ⟨d.S₀.sup id, ?_⟩
    intro y hy p hp
    exact (Finset.le_sup (f := id) hp).trans hy
  have hcuts : ∀ᶠ y : ℕ in atTop,
      (∀ p ∈ d.S₀, p ≤ y) ∧ 1 ≤ 2*y ∧ 8*markCutoffError y (2*y) < ε/4 := by
    filter_upwards [hSlarge, eventually_ge_atTop (1 : ℕ),
      hcut.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/4))] with y hS hy herr
    exact ⟨hS, by omega, herr⟩
  obtain ⟨y, hS, hk, hcut⟩ := hcuts.exists
  filter_upwards [hbound S y (2*y) hS hk (ε/8) (by positivity),
    (markedScaleErrorTendsto C).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/4))]
      with u hu hscale
  simp only [Real.dist_eq, sub_zero]
  linarith

/-- Paper: cor:single-gap (Corollary 4.7), the exact marked dyadic
count divided by the genuine central mass tends to the literal phase density. -/
theorem markedRelativeLimit (hProgressions : UniformProgressionLaw)
    (hMismatch : RelativeMarkMismatch) {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (hb : 1 ≤ b) (m : ℤ)
    (S : Set (ℤ × ℤ)) {κ : ℝ} (hκ : HasPhaseDensity d b m S κ) :
    Tendsto (fun u : ℝ => dyadicEventMass (exactEvent d b m S) u/centralMass u)
      atTop (𝓝 κ) := by
  have hh := (markedRelativeDifferenceTendsto hProgressions hMismatch d b hb m S).add
    (dyadicPhaseDensity d b m S hκ)
  simpa only [zero_add, sub_add_cancel] using hh

/-- Paper: cor:single-gap (Corollary 4.7), the complete literal
marked law on (u,2u] with the stated 2√(π log log u) normalization,
through all real scales. Both analytical inputs have separate AS proofs. -/
theorem markedDyadicAssembly : MarkedDyadicAssembly := by
  intro hProgressions hMismatch c t d b hb m S
  obtain ⟨κ, hκ⟩ := phaseDensityExists d b m S
  refine ⟨κ, hκ, ?_⟩
  have hh := centralMassNormalization.mul
    (markedRelativeLimit hProgressions hMismatch d b hb m S hκ)
  simp only [one_mul] at hh
  apply hh.congr
  intro u
  have hp := (centralMassPositive u).ne'
  unfold normalizedDyadicCount dyadicEventMass
  field_simp
  <;> ring

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.markedRelativeDifferenceTendsto
#print axioms LambertDigits.Pairs.FixedGap.markedDyadicAssembly
