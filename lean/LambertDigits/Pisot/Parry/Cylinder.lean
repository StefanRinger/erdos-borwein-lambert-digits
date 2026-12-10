import LambertDigits.Pisot.Parry.Digits

/-!
# Null boundaries and images of the unchanged greedy cylinders

These consequences of the exact interval shape provide the boundary
control needed for weak limit measures. Absolute continuity is with
respect to ordinary Lebesgue measure, without any Pisot or torus hypothesis.
-/

noncomputable section

open MeasureTheory

namespace LambertDigits.Pisot.Parry

open LambertDigits.Pisot.Geometry

theorem frontier_greedyCylinder_subset {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) :
    frontier (greedyCylinder β r w) ⊆
      {greedyCylinderLeft β r w, greedyCylinderRight β r w} := by
  rw [greedyCylinder_eq_Ico hβ]
  by_cases h : greedyCylinderLeft β r w < greedyCylinderRight β r w
  · rw [frontier_Ico h]
  · rw [Set.Ico_eq_empty_of_le (le_of_not_gt h), frontier_empty]
    exact Set.empty_subset _

theorem volume_frontier_greedyCylinder_eq_zero {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) :
    volume (frontier (greedyCylinder β r w)) = 0 := by
  apply measure_mono_null (frontier_greedyCylinder_subset hβ r w)
  exact ((Set.finite_singleton (greedyCylinderRight β r w)).insert
    (greedyCylinderLeft β r w)).measure_zero volume

/-- Every actual cylinder is a continuity set for every measure
absolutely continuous with respect to Lebesgue measure. -/
theorem measure_frontier_greedyCylinder_eq_zero {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) (μ : Measure ℝ) (hμ : μ ≪ volume) :
    μ (frontier (greedyCylinder β r w)) = 0 :=
  hμ (volume_frontier_greedyCylinder_eq_zero hβ r w)

/-- The cylinder image under the actual iterate is the interval from
zero to the scaled cylinder length. Empty cylinders are included
through an empty interval on the right-hand side. -/
theorem betaMap_iterate_image_greedyCylinder {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) :
    (betaMap β)^[r] '' greedyCylinder β r w = Set.Ico (0 : ℝ)
      (β ^ r * (greedyCylinderRight β r w - greedyCylinderLeft β r w)) := by
  have heq : (betaMap β)^[r] '' greedyCylinder β r w =
      (fun x : ℝ => β ^ r * x + -(β ^ r * greedyCylinderLeft β r w)) ''
        greedyCylinder β r w := by
    apply Set.image_congr
    intro x hx
    rw [betaMap_iterate_eq_on_greedyCylinder hβ r w hx]
    ring
  rw [heq, greedyCylinder_eq_Ico hβ, Set.image_affine_Ico (pow_pos hβ r)]
  congr 1 <;> ring

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.measure_frontier_greedyCylinder_eq_zero
#print axioms LambertDigits.Pisot.Parry.betaMap_iterate_image_greedyCylinder
