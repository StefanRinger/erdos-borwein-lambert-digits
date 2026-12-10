import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceCollisionMeans
import LambertDigits.NumberFields.Binary.Law.ResonanceCumulativeCount
import LambertDigits.NumberFields.Galois.ResonanceGeometricGlobalization

/-! # Complete collision lower bounds of Theorem
-/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Filter Finset
open scoped Topology
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem cumulativePairs_lower (r R γ : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (d.collisionConstant r R γ - ε) * X ≤ (d.cumulativePairs r R γ X : ℝ) := by
  let Γ := d.collisionConstant r R γ
  by_cases hΓε : Γ ≤ ε
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hΓε) hX).trans (Nat.cast_nonneg _)
  have hΓ : 0 < Γ := lt_trans hε (lt_of_not_ge hΓε)
  let η := min (1 / 8 : ℝ) (ε / (8 * (Γ + 1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hηb : 8 * η * (Γ + 1) ≤ ε := by
    have hh := (le_div_iff₀ (show (0 : ℝ) < 8 * (Γ + 1) by positivity)).mp
      (min_le_right (1 / 8 : ℝ) (ε / (8 * (Γ + 1))))
    change η * (8 * (Γ + 1)) ≤ ε at hh
    nlinarith
  have hden : 0 < 1 - η := by linarith
  let α := 2 / (1 - η)
  have hα : 1 < α := by
    dsimp only [α]
    apply (lt_div_iff₀ hden).mpr
    linarith
  let b := (Γ - ε / 4) / (α - 1)
  have hb : Γ - ε / 2 ≤ b := by
    have he : b = (Γ - ε / 4) * (1 - η) / (1 + η) := by
      have hαeq : α - 1 = (1 + η) / (1 - η) := by
        dsimp only [α]
        field_simp [hden.ne']
        <;> ring
      dsimp only [b]
      rw [hαeq, div_div_eq_mul_div]
    rw [he]
    apply (le_div_iff₀ (show 0 < 1 + η by linarith)).mpr
    nlinarith [mul_nonneg hε.le hη.le]
  have hmean := d.collisionMean_lower r R γ hr η hη (by linarith) (ε / 4) (by positivity)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hmean
  let A : ℝ → ℝ := fun X => d.cumulativePairs r R γ X
  have hstep : ∀ Y : ℝ, max 1 Y₀ ≤ Y → b * (α - 1) * Y ≤ A (α * Y) - A Y := by
    intro Y hY
    have hYpos : 0 < Y := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      ((le_max_left _ _).trans hY)
    have hlow := hY₀ Y ((le_max_right _ _).trans hY)
    have hupper := d.collisionMean_le_prefix_difference r R γ η Y hη (by linarith) hYpos
    have hh := (le_div_iff₀ hYpos).mp (hlow.trans hupper)
    have he : α * Y = 2 * Y / (1 - η) := by dsimp only [α]; ring
    have hbmul : b * (α - 1) = Γ - ε / 4 := div_mul_cancel₀ _ (by linarith : α - 1 ≠ 0)
    rw [hbmul, he]
    exact hh
  have hglobal := global_lower_of_geometric_increment A b α (max 1 Y₀) hα
    (le_max_left _ _) (fun X => Nat.cast_nonneg _) hstep (ε / 2) (by positivity)
  filter_upwards [hglobal, eventually_ge_atTop (0 : ℝ)] with X hglobal hX
  calc
    (Γ - ε) * X ≤ (b - ε / 2) * X := mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ A X := hglobal

/-- All three clauses of Prop. 3.17(i), for every positive active density.
No correlation import enters this theorem. -/
theorem collision_lower_bounds (r : ℕ) (hr : 0 < r) : d.collisionLowerBounds r := by
  intro R γ _ _ _
  refine ⟨?_, ?_, cumulativePairs_lower d r R γ hr⟩
  · intro ε hε
    exact collisionMean_lower d r R γ hr (1 / 2) (by norm_num) le_rfl ε hε
  · intro η hη hη4 ε hε
    exact collisionMean_lower d r R γ hr η hη (by linarith) ε hε

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
