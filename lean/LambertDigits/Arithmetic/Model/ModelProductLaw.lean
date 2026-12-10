import LambertDigits.Arithmetic.Model.CouplingLift
import LambertDigits.Arithmetic.Model.ModelImportData

/-!
# The two actual laws of the prime count vector

The independent Poisson vector and the pushforward of the uniform
arithmetic sample are constructed as normalized discrete distributions.
Their masses agree literally with both marginals of the model count
coupling. No model or coupling existence is assumed. Empty coordinate
sets and zero Poisson means are included.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

namespace DiscreteDistribution

/-- The existing product normalization on `Fin k` applies, after exact
reindexing, to every finite coordinate type. -/
theorem finite_product_has_sum {I : Type} [Fintype I]
    (q : I → DiscreteDistribution ℕ) :
    HasSum (fun z : I → ℕ => ∏ i, (q i).mass (z i)) 1 := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let pfade : (I → ℕ) ≃ (Fin (Fintype.card I) → ℕ) :=
    { toFun := fun z j => z (e.symm j)
      invFun := fun z i => z (e i)
      left_inv := by intro z; funext i; simp
      right_inv := by intro z; funext j; simp }
  have hs : HasSum (fun z : Fin (Fintype.card I) → ℕ =>
      ∏ j, (q (e.symm j)).mass (z j)) 1 := by
    simpa only [Finset.prod_const_one] using
      fin_product_hasSum (fun j n => (q (e.symm j)).mass n)
        (fun _ => (1 : ℝ)) (fun j => (q (e.symm j)).sum)
        (fun j n => (q (e.symm j)).nonneg n)
  apply (pfade.hasSum_iff.mpr hs).congr_fun
  intro z
  change (∏ i, (q i).mass (z i)) =
    ∏ j : Fin (Fintype.card I), (q (e.symm j)).mass (z (e.symm j))
  exact (Fintype.prod_equiv e.symm _ _ (fun _ => rfl)).symm

/-- The full independent product of natural laws; no Poisson support
is truncated or supplemented with extra coordinates. -/
def finiteProduct {I : Type} [Fintype I]
    (q : I → DiscreteDistribution ℕ) : DiscreteDistribution (I → ℕ) where
  mass := fun z => ∏ i, (q i).mass (z i)
  nonneg := fun z => Finset.prod_nonneg (fun i _ => (q i).nonneg (z i))
  sum := finite_product_has_sum q

@[simp] theorem finite_product_mass {I : Type} [Fintype I]
    (q : I → DiscreteDistribution ℕ) (z : I → ℕ) :
    (finiteProduct q).mass z = ∏ i, (q i).mass (z i) := rfl

/-- The uniform distribution on an actual nonempty finite sample. -/
def uniformFinsetLaw (S : Finset ℕ) (hS : S.Nonempty) :
    DiscreteDistribution ℕ where
  mass := fun n => if n ∈ S then (1 : ℝ) / S.card else 0
  nonneg := fun n => by split_ifs <;> positivity
  sum := uniform_finset_mass_has_sum S hS

@[simp] theorem uniform_finset_law_mass (S : Finset ℕ) (hS : S.Nonempty) (n : ℕ) :
    (uniformFinsetLaw S hS).mass n =
      if n ∈ S then (1 : ℝ) / S.card else 0 := rfl

/-- The mass of a pushforward value is its exact finite fiber ratio,
even when the target type itself is infinite. -/
theorem uniform_finset_law_image_mass {A : Type}
    (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → A) (a : A) :
    ((uniformFinsetLaw S hS).image f).mass a =
      ((S.filter fun n => f n = a).card : ℝ) / S.card := by
  rw [image_mass]
  calc
    _ = ∑ n ∈ S.filter (fun n => f n = a), (1 : ℝ) / S.card := by
      rw [tsum_eq_sum (s := S.filter (fun n => f n = a))]
      · apply sum_congr rfl
        intro n hn
        obtain ⟨hnS, hfa⟩ := mem_filter.mp hn
        simp [hfa, hnS]
      · intro n hn
        by_cases hfa : f n = a
        · have hnS : n ∉ S := fun hh => hn (mem_filter.mpr ⟨hh, hfa⟩)
          simp [hfa, hnS]
        · simp [hfa]
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

end DiscreteDistribution

namespace ModelImport

/-- The full independent Poisson vector on the actual shifts. -/
def poissonLaw (T P : Finset ℕ) : DiscreteDistribution (Offset T → ℕ) :=
  DiscreteDistribution.finiteProduct
    (fun _ : Offset T => poissonDistribution (mean P) (mean_nonneg P))

@[simp] theorem poisson_law_mass (T P : Finset ℕ) (z : Offset T → ℕ) :
    (poissonLaw T P).mass z =
      ∏ t : Offset T, PaperParameter.poissonMass (mean P) (z t) := rfl

/-- The actual arithmetic count law is the pushforward of the uniform
sample in the prescribed initial class. -/
def arithmeticCountLaw (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) : DiscreteDistribution (Offset T → ℕ) :=
  (DiscreteDistribution.uniformFinsetLaw (probe N Q s) hS).image (count T P)

@[simp] theorem arithmetic_count_law_mass
    (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) (v : Offset T → ℕ) :
    (arithmeticCountLaw N Q T P s hS).mass v =
      ((countFiber N Q T P s v).card : ℝ) / (probe N Q s).card := by
  unfold arithmeticCountLaw
  rw [DiscreteDistribution.uniform_finset_law_image_mass]
  unfold countFiber
  congr 2
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]

#print axioms DiscreteDistribution.finite_product_has_sum
#print axioms DiscreteDistribution.uniform_finset_law_image_mass
#print axioms poissonLaw
#print axioms arithmetic_count_law_mass

end ModelImport

end LambertDigits.Arithmetic.Model
