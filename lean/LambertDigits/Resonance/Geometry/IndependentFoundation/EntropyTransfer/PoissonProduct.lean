import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableProductEvents

/-!
# Actual finite-coordinate product-Poisson laws

The sample space is countable: a finite family of natural-valued
coordinates. Normalization and block independence are proved from the
literal product of the Poisson weights. The sigma-coordinate formulation
makes disjointness of blocks explicit in the coordinate type.
-/

universe u v

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical

noncomputable section

variable {ι : Type u} [Fintype ι]

def poissonProductWeight (mu : ι → ℝ) (x : ι → ℕ) : ℝ :=
  finiteProductWeight (fun i => poissonWeight (mu i)) x

theorem poissonProductWeight_nonneg {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    (x : ι → ℕ) : 0 ≤ poissonProductWeight mu x :=
  finiteProductWeight_nonneg (fun i => poissonWeight_nonneg (hmu i)) x

theorem hasSum_poissonProductWeight {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i) :
    HasSum (poissonProductWeight mu) 1 :=
  hasSum_finiteProductWeight (fun i => poissonWeight_nonneg (hmu i))
    (fun i => hasSum_poissonWeight (hmu i))

theorem poisson_product_rectangle_mass {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    (E : ι → Set ℕ) :
    weightedEventMass (poissonProductWeight mu) {x | ∀ i, x i ∈ E i} =
      ∏ i, poissonEventMass (mu i) (E i) :=
  weightedEventMass_rectangle (fun i => poissonWeight_nonneg (hmu i))
    (fun i => (hasSum_poissonWeight (hmu i)).summable) E

theorem poisson_product_noHit_le_exp {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    (E : ι → Set ℕ) :
    weightedEventMass (poissonProductWeight mu) {x | ∀ i, x i ∉ E i} ≤
      Real.exp (-(∑ i, poissonEventMass (mu i) (E i))) :=
  weightedEventMass_noHit_le_exp (fun i => poissonWeight_nonneg (hmu i))
    (fun i => hasSum_poissonWeight (hmu i)) E

variable {κ : ι → Type v} [∀ i, Fintype (κ i)]

theorem poissonProductWeight_curry (mu : ∀ i, κ i → ℝ)
    (x : (Σ i, κ i) → ℕ) :
    poissonProductWeight (fun p : Σ i, κ i => mu p.1 p.2) x =
      finiteProductWeight (fun i => poissonProductWeight (mu i))
        (fun i j => x ⟨i, j⟩) := by
  exact Fintype.prod_sigma (fun p => poissonWeight (mu p.1 p.2) (x p))

theorem poisson_product_block_mass {mu : ∀ i, κ i → ℝ}
    (hmu : ∀ i j, 0 ≤ mu i j) (E : ∀ i, Set (κ i → ℕ)) :
    weightedEventMass
      (poissonProductWeight (fun p : Σ i, κ i => mu p.1 p.2))
      {x | ∀ i, (fun j => x ⟨i, j⟩) ∈ E i} =
      ∏ i, weightedEventMass (poissonProductWeight (mu i)) (E i) := by
  let e := Equiv.piCurry (fun (i : ι) (_ : κ i) => ℕ)
  have he : finiteProductWeight (fun i => poissonProductWeight (mu i)) ∘ e =
      poissonProductWeight (fun p : Σ i, κ i => mu p.1 p.2) := by
    funext x
    exact (poissonProductWeight_curry mu x).symm
  rw [← he]
  change weightedEventMass
      (finiteProductWeight (fun i => poissonProductWeight (mu i)) ∘ e)
      (e ⁻¹' {x | ∀ i, x i ∈ E i}) = _
  rw [weightedEventMass_equiv]
  exact weightedEventMass_rectangle (fun i => poissonProductWeight_nonneg (hmu i))
    (fun i => (hasSum_poissonProductWeight (hmu i)).summable) E

theorem poisson_product_block_noHit_eq_prod {mu : ∀ i, κ i → ℝ}
    (hmu : ∀ i j, 0 ≤ mu i j) (E : ∀ i, Set (κ i → ℕ)) :
    weightedEventMass
      (poissonProductWeight (fun p : Σ i, κ i => mu p.1 p.2))
      {x | ∀ i, (fun j => x ⟨i, j⟩) ∉ E i} =
      ∏ i, (1 - weightedEventMass (poissonProductWeight (mu i)) (E i)) := by
  have h := poisson_product_block_mass hmu (fun i => (E i)ᶜ)
  simpa only [Set.mem_compl_iff, weightedEventMass_compl
    (hasSum_poissonProductWeight (hmu _))] using h

theorem poisson_product_block_noHit_le_exp {mu : ∀ i, κ i → ℝ}
    (hmu : ∀ i j, 0 ≤ mu i j) (E : ∀ i, Set (κ i → ℕ)) :
    weightedEventMass
      (poissonProductWeight (fun p : Σ i, κ i => mu p.1 p.2))
      {x | ∀ i, (fun j => x ⟨i, j⟩) ∉ E i} ≤
      Real.exp (-(∑ i, weightedEventMass (poissonProductWeight (mu i)) (E i))) := by
  let e := Equiv.piCurry (fun (i : ι) (_ : κ i) => ℕ)
  have he : finiteProductWeight (fun i => poissonProductWeight (mu i)) ∘ e =
      poissonProductWeight (fun p : Σ i, κ i => mu p.1 p.2) := by
    funext x
    exact (poissonProductWeight_curry mu x).symm
  rw [← he]
  change weightedEventMass
      (finiteProductWeight (fun i => poissonProductWeight (mu i)) ∘ e)
      (e ⁻¹' {x | ∀ i, x i ∉ E i}) ≤ _
  rw [weightedEventMass_equiv]
  exact weightedEventMass_noHit_le_exp (fun i => poissonProductWeight_nonneg (hmu i))
    (fun i => hasSum_poissonProductWeight (hmu i)) E

end
end LambertDigits.Digits.Foundation.EntropyTransfer
