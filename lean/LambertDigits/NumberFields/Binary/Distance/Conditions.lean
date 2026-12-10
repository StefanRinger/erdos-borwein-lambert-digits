import LambertDigits.NumberFields.Binary.Distance.WindowEstimates
import LambertDigits.NumberFields.Binary.GroupResonance

/-! # Closed finite-group inputs for the analytic distance argument

the two finite-polynomial bounds below are proved
for cases I--III from the genuine group distribution. They are numerical
interfaces used by the subsequent prime-window montage.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Distance

/-- The two explicit finite-polynomial inequalities required off a
specified resonance lattice. -/
structure PhaseBounds {m : ℕ} (d : ExponentPrimeData m) (k : ℕ) where
  normConstant : ℝ
  lossConstant : ℝ
  norm_pos : 0 < normConstant
  loss_pos : 0 < lossConstant
  norm_lower : ∀ δ θ : ℝ, 0 ≤ δ → δ ≤ 1 →
    LambertDigits.Collision.distanceOfIntegers δ ((k : ℝ) * θ) →
      normConstant * δ ≤ ‖d.phasePolynomial θ‖
  loss_lower : ∀ δ θ : ℝ, 0 ≤ δ →
    LambertDigits.Collision.distanceOfIntegers δ ((k : ℝ) * θ) →
      lossConstant * δ ^ 2 ≤ d.phaseLoss θ

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable [Nonempty X] [MulAction.IsPretransitive G X]
variable (g : LambertDigits.NumberFields.Binary.BinaryActionData G X)
variable (d : ExponentPrimeData g.m)

/-- Cases I and III: no zero on the circle, and the exact gcd lattice. -/
theorem phaseBounds_unbalanced (hd : d.density = g.exponentDistribution) (hX : 2 ≤ Fintype.card X) (hparity : g.parityMean ≠ 0) :
    Nonempty (PhaseBounds d g.gcd) := by
  obtain ⟨cP, hcP, hP⟩ := g.phasePolynomial_uniform_lower hX hparity
  obtain ⟨cF, hcF, hF⟩ := g.phaseLoss_quadratic
  refine ⟨⟨cP, cF, hcP, hcF, ?_, ?_⟩⟩
  · intro δ θ _ hδ hgap
    have hm := mul_le_mul_of_nonneg_left hδ hcP.le
    have hp := hP θ
    have he : d.phasePolynomial θ = g.phasePolynomial θ := by
      simp only [ExponentPrimeData.phasePolynomial, BinaryActionData.phasePolynomial, hd]
    rw [he]
    linarith
  · intro δ θ hδ hgap
    have he : d.phaseLoss θ = g.phaseLoss θ := by
      simp only [ExponentPrimeData.phaseLoss, BinaryActionData.phaseLoss, hd]
    rw [he]
    exact hF δ θ hδ hgap

/-- The half-integer exclusion implies half its radius from the integers. -/
theorem integer_gap_of_double_gap {δ θ : ℝ}
    (hgap : LambertDigits.Collision.distanceOfIntegers δ (2 * θ)) :
    LambertDigits.Collision.distanceOfIntegers (δ / 2) θ := by
  intro k
  have h := hgap (2 * k)
  have he : 2 * θ - ((2 * k : ℤ) : ℝ) = 2 * (θ - (k : ℝ)) := by push_cast; ring
  rw [he, abs_mul] at h
  norm_num at h
  linarith

/-- For gcd one, the sine bound gives all twists outside the two half arcs. -/
theorem phaseBounds_half (hd : d.density = g.exponentDistribution) (hX : 2 ≤ Fintype.card X) (hgcd : g.gcd = 1) :
    Nonempty (PhaseBounds d 2) := by
  obtain ⟨cF, hcF, hF⟩ := g.phaseLoss_quadratic
  refine ⟨⟨g.exponentDistribution 0, cF / 4, g.zero_mass_pos hX, by positivity, ?_, ?_⟩⟩
  · intro δ θ hδ _ hgap
    have he : d.phasePolynomial θ = g.phasePolynomial θ := by
      simp only [ExponentPrimeData.phasePolynomial, BinaryActionData.phasePolynomial, hd]
    rw [he]
    exact g.phasePolynomial_half_gap_lower hX hδ hgap
  · intro δ θ hδ hgap
    have hgap' := integer_gap_of_double_gap hgap
    have hf := hF (δ / 2) θ (by positivity) (by simpa only [hgcd, Nat.cast_one, one_mul] using hgap')
    have he : d.phaseLoss θ = g.phaseLoss θ := by
      simp only [ExponentPrimeData.phaseLoss, BinaryActionData.phaseLoss, hd]
    rw [he]
    nlinarith

/-- Case II has precisely the half-integer resonance lattice. -/
theorem phaseBounds_caseII (hd : d.density = g.exponentDistribution) (hX : 2 ≤ Fintype.card X) (hcase : g.CaseII) :
    Nonempty (PhaseBounds d 2) :=
  phaseBounds_half g d hd hX (g.caseII_gcd_one hcase)

end LambertDigits.NumberFields.Binary.Distance
