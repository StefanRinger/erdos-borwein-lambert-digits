import LambertDigits.Poisson.Hits.MarksTargets
import LambertDigits.Poisson.Hits.MarksArithmetic
import LambertDigits.Poisson.Hits.MomentsMarks
import LambertDigits.Arithmetic.Model.CollisionTransfer

/-! # The actual path law of the marked array -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits.TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem list_masked_remainder (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y)) (n z : ℕ) :
    list Y η R hR gut s i (z + remainderPath Y η gut s n i) =
      list Y η R hR gut s i (z + remainderCount Y n i.val) := by
  by_cases hi : read Y η gut s i.val
  · simp only [remainderPath, if_pos hi]
  · rw [unread_list Y η R hR gut s i hi,
      unread_list Y η R hR gut s i hi]

def modelListsPath (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (nz : ℕ × (Offset Y → ℕ)) (i : Fin (k Y)) : Finset (Fin (J Y η * G R)) :=
  list Y η R hR gut s i
    (poissonPathEquiv Y nz.2 i + remainderPath Y η gut s nz.1 i)

/-- The exact projection of the original joint model coupling. -/
theorem kernel_field_p_image (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (s : Fin (Q Y)) (x : Fin (k Y) → Finset (Fin (J Y η * G R))) :
    (kernelField Y η R hR gut K).P s x =
      ((K s).law.image (modelListsPath Y η R hR gut s)).mass x := by
  change ((((K s).law.image (fun nz =>
    (poissonPathEquiv Y nz.2, remainderPath Y η gut s nz.1))).image
      (fun zw i => zw.1 i + zw.2 i)).image
        (fun y i => list Y η R hR gut s i (y i))).mass x = _
  rw [DiscreteDistribution.image_composition_mass,
    DiscreteDistribution.image_composition_mass]
  rfl

/-- Every finite test function is evaluated against the actual joint
raw law. Independence of raw values is not asserted. -/
theorem kernel_field_expectation_eq (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (s : Fin (Q Y)) (f : (Fin (k Y) → Finset (Fin (J Y η * G R))) → ℝ) :
    (kernelField Y η R hR gut K).expectation s f =
      (K s).law.mean (fun nz => f (modelListsPath Y η R hR gut s nz)) := by
  unfold LambertDigits.Arithmetic.Model.ReadField.expectation
  simp_rw [kernel_field_p_image]
  exact DiscreteDistribution.mean_image_fintype _ _ _

/-- The factorial pair count is preserved exactly by the projection. -/
theorem kernel_field_ptwo_eq (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (kernelField Y η R hR gut K).Ptwo =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => pairStatistic (modelListsPath Y η R hR gut s nz)) := by
  rw [LambertDigits.Arithmetic.Model.ReadField.ptwo_eq_weighted]
  apply sum_congr rfl
  intro s _
  change initialWeight Y s *
    (kernelField Y η R hR gut K).expectation s pairStatistic = _
  rw [kernel_field_expectation_eq]

/-- The actual weighted first moment is the sum of the weights of
source incidences that actually land. -/
theorem kernel_field_flambda_eq (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (π : LambertDigits.Digits.Laws.MarkDensity) :
    (arithToKernel (kernelField Y η R hR gut K)).Flambda (fun _ => target π R) =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => ∑ i, ∑ a ∈ modelListsPath Y η R hR gut s nz i, target π R a) := by
  rw [flambda_eq_incidence_mean]
  apply sum_congr rfl
  intro s _
  change initialWeight Y s *
    (kernelField Y η R hR gut K).expectation s _ = _
  rw [kernel_field_expectation_eq]

#print axioms kernel_field_ptwo_eq
#print axioms kernel_field_flambda_eq

end LambertDigits.Poisson.Hits.TauArray
