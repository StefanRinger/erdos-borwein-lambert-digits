import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableProductSplit
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonProduct

/-! Exact hit/rest factorization for the actual product-Poisson law. -/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem poisson_product_hit_rest {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    (i : ι) (E : Set ℕ) (F : Set ({j : ι // j ≠ i} → ℕ)) :
    weightedEventMass (poissonProductWeight mu)
      {x | x i ∈ E ∧ (fun j : {j : ι // j ≠ i} => x j) ∈ F} =
      poissonEventMass (mu i) E *
        weightedEventMass (poissonProductWeight (fun j : {j : ι // j ≠ i} => mu j)) F :=
  weightedEventMass_coordinate_rest (fun j => poissonWeight_nonneg (hmu j))
    (fun j => hasSum_poissonWeight (hmu j)) i E F

end
end LambertDigits.Digits.Foundation.EntropyTransfer
