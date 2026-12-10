import LambertDigits.Applications.Classical.ThinShift
import LambertDigits.Applications.Classical.ScaleDistance

/-! # The full abstract contradiction argument of Corollary

A scale measure law and a strictly positive mixing limit exclude rationality
after every thin Lambert perturbation. The only arithmetic estimate is the
already proved bound in terms of period and remainder mass. The two inputs
are then proved for the existing binary random models or instantiated from
Theorem, respectively.
-/

noncomputable section
open Filter MeasureTheory Finset
open scoped Topology

namespace LambertDigits.Applications.Classical

/-- Under the assumed rationality, every suitable shift integral is small. -/
theorem realShiftIntegral_le_tail_of_rational
    {α : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {𝒴 : Set ℝ} [NeBot (atTop ⊓ 𝓟 𝒴)]
    (hscale : Tendsto (LambertDigits.Digits.Laws.scaleCircleEmpirical 2 α)
      (atTop ⊓ 𝓟 𝒴) (𝓝 (LambertDigits.Digits.Laws.finiteCirclePush μ)))
    {c : ℕ → ℤ} (hc : IsThin c)
    (hrat : ∃ r : ℚ, α + lambertSeries 2 c = (r : ℝ))
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ q : ℕ, 0 < q ∧ ∀ s : ℕ, q ∣ s →
      realShiftIntegral μ s ≤ 16 * thinTailMass c H := by
  obtain ⟨q, hq, m₀, hbound⟩ := rational_add_lambert_dyadic_bound hc hrat hH
  refine ⟨q, hq, ?_⟩
  intro s hs
  have hzero : Tendsto (fun Y : ℝ => 4 * (s : ℝ) / Y) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.const_mul (4 * (s : ℝ)))
  have hupper : Tendsto (fun Y : ℝ => (16 + 4 * (s : ℝ) / Y) * thinTailMass c H)
      (atTop ⊓ 𝓟 𝒴) (𝓝 (16 * thinTailMass c H)) := by
    have h := ((tendsto_const_nhds (x := (16 : ℝ))).add hzero).mul_const (thinTailMass c H)
    simp only [add_zero] at h
    exact h.mono_left inf_le_left
  apply le_of_tendsto_of_tendsto (scaleShiftMean_tendsto hscale s) hupper
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono
      (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop),
    (eventually_ge_atTop (m₀ : ℝ)).filter_mono
      (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)] with Y hY hm₀
  exact hbound s hs Y hY hm₀

/-- A positive multiple tends to infinity through the natural indices. -/
theorem tendsto_positive_multiples {q : ℕ} (hq : 0 < q) :
    Tendsto (fun j : ℕ => q * j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop N] with j hj
  have hq1 : 1 ≤ q := hq
  nlinarith

/-- The actual contradiction argument, with no additional arithmetic assumption. -/
theorem irrational_add_thin_of_scale_mixing
    {α : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {𝒴 : Set ℝ} [NeBot (atTop ⊓ 𝓟 𝒴)]
    (hscale : Tendsto (LambertDigits.Digits.Laws.scaleCircleEmpirical 2 α)
      (atTop ⊓ 𝓟 𝒴) (𝓝 (LambertDigits.Digits.Laws.finiteCirclePush μ)))
    (hmix : ∃ κ : ℝ, 0 < κ ∧ Tendsto (realShiftIntegral μ) atTop (𝓝 κ))
    (c : ℕ → ℤ) (hc : IsThin c) : Irrational (α + lambertSeries 2 c) := by
  rintro ⟨r, hr⟩
  obtain ⟨κ, hκ, hmix⟩ := hmix
  have hrat : ∃ r : ℚ, α + lambertSeries 2 c = (r : ℝ) := ⟨r, hr.symm⟩
  have hcutoff (H : ℕ) (hH : 2 ≤ H) : κ ≤ 16 * thinTailMass c H := by
    obtain ⟨q, hq, hbound⟩ :=
      realShiftIntegral_le_tail_of_rational hscale hc hrat hH
    have hlim := hmix.comp (tendsto_positive_multiples hq)
    apply le_of_tendsto hlim
    exact Eventually.of_forall (fun j => hbound (q * j) (dvd_mul_right q j))
  have hthin : Tendsto (fun H : ℕ => 16 * thinTailMass c H) atTop (𝓝 0) := by
    simpa only [mul_zero] using (thinTailMass_tendsto hc).const_mul 16
  have hκ0 : κ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hthin
    (eventually_atTop.mpr ⟨2, hcutoff⟩)
  exact (not_le_of_gt hκ) hκ0

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.realShiftIntegral_le_tail_of_rational
#print axioms LambertDigits.Applications.Classical.irrational_add_thin_of_scale_mixing
