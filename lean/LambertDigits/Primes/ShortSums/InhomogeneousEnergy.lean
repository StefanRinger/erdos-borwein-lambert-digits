import LambertDigits.Primes.ShortSums.FiniteEnergy

/-! A purely finite inhomogeneous energy comparison, without an integral assumption. -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Primes.ShortSums

/-- Cross energy of two maps on finite domains. -/
def crossEnergy {A B C : Type*} (f : A → C) (g : B → C)
    (S : Finset A) (T : Finset B) : ℕ := by
  classical
  exact ((S ×ˢ T).filter fun xy => f xy.1 = g xy.2).card

theorem cross_energy_eq_sum {A B C : Type*} (f : A → C) (g : B → C)
    (S : Finset A) (T : Finset B) (U : Finset C)
    (hU : ∀ x ∈ S, f x ∈ U) :
    crossEnergy f g S T = ∑ c ∈ U,
      (S.filter fun x => f x = c).card * (T.filter fun y => g y = c).card := by
  classical
  let E := (S ×ˢ T).filter fun xy => f xy.1 = g xy.2
  have hmap : (E : Set (A × B)).MapsTo (fun xy => f xy.1) U := by
    intro xy hxy
    exact hU xy.1 (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
  change E.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro c _
  have heq : (E.filter fun xy => f xy.1 = c) =
      (S.filter fun x => f x = c) ×ˢ (T.filter fun y => g y = c) := by
    ext xy
    simp only [E, Finset.mem_filter, Finset.mem_product]
    aesop
  rw [heq, Finset.card_product]

/-- Cauchy-Schwarz for arbitrary finite cross energies. -/
theorem cross_energy_sq_le {A B C : Type*} (f : A → C) (g : B → C)
    (S : Finset A) (T : Finset B) :
    crossEnergy f g S T ^ 2 ≤ fiberEnergy f S * fiberEnergy g T := by
  classical
  let U := S.image f ∪ T.image g
  have hf (x : A) (hx : x ∈ S) : f x ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem f hx)
  have hg (y : B) (hy : y ∈ T) : g y ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem g hy)
  rw [cross_energy_eq_sum f g S T U hf,
    fiber_energy_eq_sum f S U hf, fiber_energy_eq_sum g T U hg]
  exact Finset.sum_mul_sq_le_sq_mul_sq U
    (fun c => (S.filter fun x => f x = c).card)
    (fun c => (T.filter fun y => g y = c).card)

/-- A fixed additive translation does not change homogeneous energy. -/
theorem fiber_energy_add_const {A B : Type*} [AddCancelMonoid B]
    (f : A → B) (S : Finset A) (h : B) :
    fiberEnergy (fun x => f x + h) S = fiberEnergy f S := by
  classical
  simp only [fiberEnergy, add_left_inj]

/-- Every inhomogeneous fiber count is bounded by the homogeneous energy. -/
theorem inhomogeneous_energy_le {A B : Type*} [AddCommGroup B]
    (f : A → B) (S : Finset A) (h : B) :
    ((S ×ˢ S).filter fun xy => f xy.1 - f xy.2 = h).card ≤ fiberEnergy f S := by
  classical
  have hsq := cross_energy_sq_le f (fun y => f y + h) S S
  rw [fiber_energy_add_const] at hsq
  have heq : ((S ×ˢ S).filter fun xy => f xy.1 - f xy.2 = h).card =
      crossEnergy f (fun y => f y + h) S S := by
    simp only [crossEnergy, sub_eq_iff_eq_add, add_comm h]
  rw [heq]
  nlinarith

#print axioms cross_energy_sq_le
#print axioms inhomogeneous_energy_le
end LambertDigits.Primes.ShortSums
