import LambertDigits.Applications.Extensions.ThinSeries
import LambertDigits.Applications.Extensions.ExtremeDigitBlocks

/-! The exact extreme-block consequences for the original thin series. -/
noncomputable section
open Filter Asymptotics
open scoped BigOperators Topology Classical
namespace LambertDigits.Applications.Extensions
open LambertDigits.Applications.Classical

/-- Paper: prop:badic (paragraph after Proposition), uniformly
over every actual block of zeros or B-1 digits of the absolute value,
with the paper's one-based starting position.
-/
theorem thinSeriesExtremeBlockLength {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ)
    (hc : IsThin c) (hx : ∀ z : ℤ, lambertSeries B c ≠ (z : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ h : ℕ, H ≤ h → ∀ L : ℕ,
      ExtremeDigitBlock B |lambertSeries B c| h L → (L : ℝ) < ε * (h : ℝ) :=
  extremeDigitBlockLengthOfBound hB
    (badicApproximationBoundAbs (thinSeriesApproximation hB c hc hx)) ε hε

/-- Paper: prop:badic (paragraph after Proposition), the literal
little-o conclusion for any chosen lengths of actual extreme blocks.
-/
theorem thinSeriesExtremeBlocksLittleO {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ)
    (hc : IsThin c) (hx : ∀ z : ℤ, lambertSeries B c ≠ (z : ℝ))
    (L : ℕ → ℕ)
    (hblocks : ∀ᶠ h : ℕ in atTop,
      ExtremeDigitBlock B |lambertSeries B c| h (L h)) :
    (fun h : ℕ => (L h : ℝ)) =o[atTop] (fun h : ℕ => (h : ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨H, hH, hlarge⟩ := thinSeriesExtremeBlockLength hB c hc hx ε hε
  filter_upwards [eventually_ge_atTop H, hblocks] with h hh hblock
  have hb := (hlarge h hh (L h) hblock).le
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (L h) : (0 : ℝ) ≤ (L h : ℝ)),
    abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ))] using hb

/-- Paper: prop:badic (paragraph after Proposition), the same
literal block lengths divided by their actual starting positions tend to zero.
-/
theorem thinSeriesExtremeBlocksRatio {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ)
    (hc : IsThin c) (hx : ∀ z : ℤ, lambertSeries B c ≠ (z : ℝ))
    (L : ℕ → ℕ)
    (hblocks : ∀ᶠ h : ℕ in atTop,
      ExtremeDigitBlock B |lambertSeries B c| h (L h)) :
    Tendsto (fun h : ℕ => (L h : ℝ) / (h : ℝ)) atTop (𝓝 0) :=
  (thinSeriesExtremeBlocksLittleO hB c hc hx L hblocks).tendsto_div_nhds_zero

end LambertDigits.Applications.Extensions
