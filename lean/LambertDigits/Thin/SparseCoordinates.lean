import LambertDigits.Thin.SparseUnion

/-!
# Coordinate adapters for the four individual probabilities

For statements concerning only N, one witness is chosen from the actual
nonempty conditional σ set. No additional independence claim is introduced.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- The initial coordinates from K3 in the form needed by the first
two counting theorems, without superfluous σ and t' variables. -/
theorem sparse_first_coordinates_of_window_bounds {b M z T X L₁ L₂ : ℕ}
    (hM : 0 < M) (hT : 0 < T)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    ∀ w ∈ sparseInitialSample M z T,
      (0 < sparseInitialPosition b M z w ∧ sparseInitialPosition b M z w ≤ X) ∧
        ∀ i ∈ sparseWindowOffsets L₁ L₂,
          0 < sparseInitialPosition b M z w + i ∧ sparseInitialPosition b M z w + i ≤ X := by
  intro w hw
  obtain ⟨σ, hσ⟩ := allowedSigma_nonempty hM z (sparseInitialPosition b M z w)
  have ht' : (1 : ℤ) ∈ Icc (1 : ℤ) (T : ℤ) := mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hT⟩
  have hb := hcoords w hw σ hσ 1 ht'
  refine ⟨⟨?_, hb.first_upper⟩, ?_⟩
  · have h := hb.first_center
    omega
  · intro i hi
    have h := hb.first_window i (mem_filter.mp hi).1
    exact ⟨by omega, h.2⟩

/-- The shifted coordinates explicitly retain the conditional choice of σ. -/
theorem sparse_second_coordinates_of_window_bounds {b M z T X L₁ L₂ : ℕ}
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          (0 < sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t' ∧
            sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t' ≤ X) ∧
          ∀ i ∈ sparseWindowOffsets L₁ L₂,
            0 < sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t' + i ∧
              sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t' + i ≤
                ((2 * X : ℕ) : ℤ) := by
  intro w hw σ hσ t' ht'
  have hb := hcoords w hw σ hσ t' ht'
  refine ⟨⟨?_, hb.second_upper⟩, ?_⟩
  · have h := hb.second_center
    omega
  · intro i hi
    have h := hb.second_window i (mem_filter.mp hi).1
    exact ⟨by omega, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.2⟩

end LambertDigits.Thin
