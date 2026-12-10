import LambertDigits.NumberFields.Binary.Law.WeightedCount

/-! # Independent weighted rows retain the entire colored source -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law.WeightedCount
variable {ι J : Type} [Fintype ι] [Fintype J]
set_option backward.isDefEq.respectTransparency false

/-- Exact regrouping of the finite product into its full rows. -/
theorem product_curry (p : J → ι → DiscreteDistribution ℕ) :
    (productLaw (fun ji : J × ι => p ji.1 ji.2)).image (Equiv.curry J ι ℕ) =
      productLaw (fun j => productLaw (p j)) := by
  apply ext_mass
  intro z
  rw [image_equiv_mass]
  exact Fintype.prod_prod_type (fun ji => (p ji.1 ji.2).mass (z ji.1 ji.2))

/-- Different sites have independent actual weighted count laws. -/
theorem rows_image (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    (productLaw (fun ji : J × ι => poissonDistribution (μ ji.2) (hμ ji.2))).image
      (fun z j => count w (fun i => z (j, i))) =
    productLaw (fun _ : J => law w μ hμ) := by
  calc
    _ = ((productLaw (fun ji : J × ι => poissonDistribution (μ ji.2) (hμ ji.2))).image
      (Equiv.curry J ι ℕ)).image (fun z j => count w (z j)) :=
        (image_composition _ _ _).symm
    _ = _ := by
      rw [product_curry (fun (_ : J) i => poissonDistribution (μ i) (hμ i))]
      exact product_law_image_components _ _

/-- A bijection of sites is applied after summing each entire class row. -/
theorem rows_image_reindex {K : Type} [Fintype K] (e : K ≃ J)
    (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    (productLaw (fun ji : J × ι => poissonDistribution (μ ji.2) (hμ ji.2))).image
      (fun z k => count w (fun i => z (e k, i))) =
    productLaw (fun _ : K => law w μ hμ) := by
  calc
    _ = ((productLaw (fun ji : J × ι => poissonDistribution (μ ji.2) (hμ ji.2))).image
      (fun z j => count w (fun i => z (j, i)))).image (fun z k => z (e k)) :=
        (image_composition _ _ _).symm
    _ = _ := by rw [rows_image]; exact product_law_image_reindexing _ e

#print axioms rows_image_reindex
end LambertDigits.NumberFields.Binary.Law.WeightedCount
