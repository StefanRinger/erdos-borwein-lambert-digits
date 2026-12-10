import LambertDigits.Arithmetic.Model.PoissonTail
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Uniform fiber lifting of a count vector coupling

A coupling of count
vectors is lifted to the actual source by uniform choice within the
finite counting fiber. The joint pushforward law remains exactly the
same; in particular, the total discrepancy probability does not
increase. This is an arithmetic model adapter, not a core contract.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

namespace DiscreteDistribution

/-- Equality of real probability masses determines the entire law. -/
theorem ext_mass {A : Type} {p q : DiscreteDistribution A}
    (h : ∀ a, p.mass a = q.mass a) : p = q := by
  cases p with
  | mk pm pn ps =>
    cases q with
    | mk qm qn qs =>
      have hm : pm = qm := funext h
      cases hm
      rfl

end DiscreteDistribution

/-- The finite number of original sources with a given count value. -/
def fiberCount {A : Type} (S : Finset ℕ) (f : ℕ → A) (a : A) : ℕ :=
  (S.filter fun n => f n = a).card

theorem fiber_count_pos {A : Type} {S : Finset ℕ} {f : ℕ → A} {n : ℕ}
    (hn : n ∈ S) : 0 < fiberCount S f (f n) := by
  exact card_pos.mpr ⟨n, mem_filter.mpr ⟨hn, rfl⟩⟩

/-- The uniform distribution on a finite nonempty source set. -/
theorem uniform_finset_mass_has_sum (S : Finset ℕ) (hS : S.Nonempty) :
    HasSum (fun n : ℕ => if n ∈ S then (1 : ℝ) / S.card else 0) 1 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hS).ne'
  have hh : HasSum (fun n : ℕ => if n ∈ S then (1 : ℝ) / S.card else 0)
      (∑ n ∈ S, if n ∈ S then (1 : ℝ) / S.card else 0) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => if_neg hn)
  simpa [hc] using hh

/-- The explicit mass formula: the counting fiber is spread uniformly. -/
def fiberLiftMass {A : Type} (S : Finset ℕ) (f : ℕ → A)
    (C : DiscreteDistribution (A × A)) (nz : ℕ × A) : ℝ :=
  if nz.1 ∈ S then C.mass (f nz.1, nz.2) / fiberCount S f (f nz.1) else 0

theorem fiber_lift_mass_nonneg {A : Type} (S : Finset ℕ) (f : ℕ → A)
    (C : DiscreteDistribution (A × A)) (nz : ℕ × A) :
    0 ≤ fiberLiftMass S f C nz := by
  unfold fiberLiftMass
  split_ifs
  · exact div_nonneg (C.nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem fiber_lift_mass_right_summable {A : Type} (S : Finset ℕ) (f : ℕ → A)
    (C : DiscreteDistribution (A × A)) (n : ℕ) :
    Summable (fun z : A => fiberLiftMass S f C (n, z)) := by
  by_cases hn : n ∈ S
  · simpa only [fiberLiftMass, if_pos hn] using
      (C.sum.summable.prod_factor (f n)).div_const (fiberCount S f (f n) : ℝ)
  · simp only [fiberLiftMass, if_neg hn]
    exact summable_zero

/-- The first count marginal gives exactly the uniform source marginal. -/
theorem fiber_lift_mass_first_marginal_distribution {A : Type}
    (S : Finset ℕ) (f : ℕ → A) (C : DiscreteDistribution (A × A))
    (hC : ∀ a : A, (∑' z : A, C.mass (a, z)) = (fiberCount S f a : ℝ) / S.card)
    (n : ℕ) :
    (∑' z : A, fiberLiftMass S f C (n, z)) =
      if n ∈ S then (1 : ℝ) / S.card else 0 := by
  by_cases hn : n ∈ S
  · simp only [fiberLiftMass, if_pos hn, tsum_div_const, hC]
    have hc : (fiberCount S f (f n) : ℝ) ≠ 0 := by
      exact_mod_cast (fiber_count_pos hn).ne'
    field_simp
  · simp only [fiberLiftMass, if_neg hn, tsum_zero]

theorem fiber_lift_mass_has_sum {A : Type}
    (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → A) (C : DiscreteDistribution (A × A))
    (hC : ∀ a : A, (∑' z : A, C.mass (a, z)) = (fiberCount S f a : ℝ) / S.card) :
    HasSum (fiberLiftMass S f C) 1 := by
  have hu := uniform_finset_mass_has_sum S hS
  have hs : Summable (fiberLiftMass S f C) := by
    apply (summable_prod_of_nonneg (fiber_lift_mass_nonneg S f C)).mpr
    refine ⟨fiber_lift_mass_right_summable S f C, ?_⟩
    simpa only [fiber_lift_mass_first_marginal_distribution S f C hC] using hu.summable
  have ht : (∑' nz : ℕ × A, fiberLiftMass S f C nz) = 1 := by
    rw [hs.tsum_prod]
    simp_rw [fiber_lift_mass_first_marginal_distribution S f C hC]
    exact hu.tsum_eq
  simpa only [ht] using hs.hasSum

/-- The lifted law on the source and second count vector. -/
def uniformFiberLaw {A : Type}
    (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → A) (C : DiscreteDistribution (A × A))
    (hC : ∀ a : A, (∑' z : A, C.mass (a, z)) = (fiberCount S f a : ℝ) / S.card) :
    DiscreteDistribution (ℕ × A) where
  mass := fiberLiftMass S f C
  nonneg := fiber_lift_mass_nonneg S f C
  sum := fiber_lift_mass_has_sum S hS f C hC

theorem uniform_fiber_law_first_marginal_distribution {A : Type}
    (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → A) (C : DiscreteDistribution (A × A))
    (hC : ∀ a : A, (∑' z : A, C.mass (a, z)) = (fiberCount S f a : ℝ) / S.card)
    (n : ℕ) :
    (∑' z : A, (uniformFiberLaw S hS f C hC).mass (n, z)) =
      if n ∈ S then (1 : ℝ) / S.card else 0 :=
  fiber_lift_mass_first_marginal_distribution S f C hC n

/-- The given coupling has no mass outside the finite count image. -/
theorem count_mass_zero_at_empty_fiber {A : Type}
    (S : Finset ℕ) (f : ℕ → A) (C : DiscreteDistribution (A × A))
    (hC : ∀ a : A, (∑' z : A, C.mass (a, z)) = (fiberCount S f a : ℝ) / S.card)
    (a z : A) (ha : fiberCount S f a = 0) : C.mass (a, z) = 0 := by
  have hle := (C.sum.summable.prod_factor a).le_tsum z
    (fun z' _ => C.nonneg (a, z'))
  rw [hC a, ha, Nat.cast_zero, zero_div] at hle
  exact le_antisymm hle (C.nonneg (a, z))

/-- The joint pushforward under `(f,id)` is exactly the original count coupling. -/
theorem uniform_fiber_law_image_mass {A : Type}
    (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → A) (C : DiscreteDistribution (A × A))
    (hC : ∀ a : A, (∑' z : A, C.mass (a, z)) = (fiberCount S f a : ℝ) / S.card)
    (a z : A) :
    ((uniformFiberLaw S hS f C hC).image (fun nz => (f nz.1, nz.2))).mass (a, z) =
      C.mass (a, z) := by
  let L := uniformFiberLaw S hS f C hC
  change (L.image (fun nz => (f nz.1, nz.2))).mass (a, z) = _
  rw [DiscreteDistribution.image_mass,
    (DiscreteDistribution.fiber_summable L (fun nz => (f nz.1, nz.2)) (a, z)).tsum_prod]
  calc
    _ = ∑' n : ℕ, if f n = a then L.mass (n, z) else 0 := by
      apply tsum_congr
      intro n
      by_cases hf : f n = a <;> simp [hf]
    _ = ∑' n : ℕ, if n ∈ S.filter (fun n => f n = a)
        then C.mass (a, z) / (fiberCount S f a : ℝ) else 0 := by
      apply tsum_congr
      intro n
      by_cases hn : n ∈ S <;> by_cases hf : f n = a <;>
        simp [L, uniformFiberLaw, fiberLiftMass, hn, hf]
    _ = (fiberCount S f a : ℝ) *
        (C.mass (a, z) / (fiberCount S f a : ℝ)) := by
      rw [tsum_eq_sum (s := S.filter (fun n => f n = a)) (fun n hn => if_neg hn)]
      calc
        _ = ∑ _n ∈ S.filter (fun n => f n = a),
            C.mass (a, z) / (fiberCount S f a : ℝ) := by
          apply sum_congr rfl
          intro n hn
          exact if_pos hn
        _ = _ := by simp only [sum_const, nsmul_eq_mul, fiberCount]
    _ = C.mass (a, z) := by
      by_cases ha : fiberCount S f a = 0
      · rw [count_mass_zero_at_empty_fiber S f C hC a z ha]
        simp
      · have har : (fiberCount S f a : ℝ) ≠ 0 := by exact_mod_cast ha
        field_simp

theorem uniform_fiber_law_image_equal {A : Type}
    (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → A) (C : DiscreteDistribution (A × A))
    (hC : ∀ a : A, (∑' z : A, C.mass (a, z)) = (fiberCount S f a : ℝ) / S.card) :
    (uniformFiberLaw S hS f C hC).image (fun nz => (f nz.1, nz.2)) = C := by
  apply DiscreteDistribution.ext_mass
  intro az
  exact uniform_fiber_law_image_mass S hS f C hC az.1 az.2

/-- A reusable transfer: a uniform source, an explicit fiber formula
and exactly the prescribed joint count law. -/
structure UniformFiberLift {A : Type} (S : Finset ℕ) (f : ℕ → A)
    (C : DiscreteDistribution (A × A)) where
  law : DiscreteDistribution (ℕ × A)
  massFormula : ∀ n z, law.mass (n, z) = fiberLiftMass S f C (n, z)
  firstMarginalDistribution : ∀ n, (∑' z : A, law.mass (n, z)) =
    if n ∈ S then (1 : ℝ) / S.card else 0
  imageEqual : law.image (fun nz => (f nz.1, nz.2)) = C

/-- The uniform fiber lift exists constructively as an explicit real mass. -/
def uniformFiberLift {A : Type}
    (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → A) (C : DiscreteDistribution (A × A))
    (hC : ∀ a : A, (∑' z : A, C.mass (a, z)) = (fiberCount S f a : ℝ) / S.card) :
    UniformFiberLift S f C where
  law := uniformFiberLaw S hS f C hC
  massFormula := fun _ _ => rfl
  firstMarginalDistribution := uniform_fiber_law_first_marginal_distribution S hS f C hC
  imageEqual := uniform_fiber_law_image_equal S hS f C hC

theorem exists_uniform_fiber_lift {A : Type}
    (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → A) (C : DiscreteDistribution (A × A))
    (hC : ∀ a : A, (∑' z : A, C.mass (a, z)) = (fiberCount S f a : ℝ) / S.card) :
    Nonempty (UniformFiberLift S f C) :=
  ⟨uniformFiberLift S hS f C hC⟩

namespace UniformFiberLift

variable {A : Type} {S : Finset ℕ} {f : ℕ → A} {C : DiscreteDistribution (A × A)}

/-- The entire second marginal distribution is inherited unchanged. -/
theorem second_marginal_distribution (H : UniformFiberLift S f C) (z : A) :
    (∑' n : ℕ, H.law.mass (n, z)) = ∑' a : A, C.mass (a, z) := by
  rw [← DiscreteDistribution.image_snd_mass, ← DiscreteDistribution.image_snd_mass]
  have hh := DiscreteDistribution.image_composition_mass H.law
    (fun nz => (f nz.1, nz.2)) Prod.snd z
  rw [H.imageEqual] at hh
  exact hh.symm

/-- Every test of the entire count pair has exactly the same probability. -/
theorem event_equal (H : UniformFiberLift S f C) (E : A × A → Prop) :
    H.law.eventMass (fun nz => E (f nz.1, nz.2)) = C.eventMass E := by
  have hh := H.law.event_mass_image (fun nz => (f nz.1, nz.2)) E
  rw [H.imageEqual] at hh
  exact hh.symm

/-- In particular, the global discrepancy probability remains exactly the same. -/
theorem discrepancy_equal (H : UniformFiberLift S f C) :
    H.law.eventMass (fun nz => f nz.1 ≠ nz.2) =
      C.eventMass (fun az => az.1 ≠ az.2) :=
  H.event_equal (fun az => az.1 ≠ az.2)

/-- The same equality in the literal tsum form of the model interface. -/
theorem discrepancy_sum_equal (H : UniformFiberLift S f C) :
    (∑' nz : ℕ × A, if f nz.1 ≠ nz.2 then H.law.mass nz else 0) =
      ∑' az : A × A, if az.1 ≠ az.2 then C.mass az else 0 := by
  calc
    _ = H.law.eventMass (fun nz => f nz.1 ≠ nz.2) := by
      unfold DiscreteDistribution.eventMass
      apply tsum_congr
      intro nz
      by_cases h : f nz.1 = nz.2 <;> simp [h]
    _ = C.eventMass (fun az => az.1 ≠ az.2) := H.discrepancy_equal
    _ = _ := by
      unfold DiscreteDistribution.eventMass
      apply tsum_congr
      intro az
      by_cases h : az.1 = az.2 <;> simp [h]

theorem discrepancy_le (H : UniformFiberLift S f C) {δ : ℝ}
    (hδ : C.eventMass (fun az => az.1 ≠ az.2) ≤ δ) :
    H.law.eventMass (fun nz => f nz.1 ≠ nz.2) ≤ δ := by
  rw [H.discrepancy_equal]
  exact hδ

end UniformFiberLift

#print axioms fiber_lift_mass_has_sum
#print axioms uniform_fiber_law_image_equal
#print axioms exists_uniform_fiber_lift
#print axioms UniformFiberLift.second_marginal_distribution
#print axioms UniformFiberLift.discrepancy_sum_equal

end LambertDigits.Arithmetic.Model
