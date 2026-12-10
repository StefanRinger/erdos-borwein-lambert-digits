import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableProductEvents
import Mathlib.Logic.Equiv.Prod

/-!
# Isolating one actual product coordinate

The joint mass of a coordinate hit and an arbitrary event of all remaining
coordinates factors exactly. This is the explicit bridge needed before
applying a rank-loss estimate to the original remaining Poisson marginals.
-/

universe u v

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical

noncomputable section

theorem weightedEventMass_pair {Ω Ψ : Type*} {w : Ω → ℝ} {v : Ψ → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hsw : Summable w) (hsv : Summable v) (E : Set Ω) (F : Set Ψ) :
    weightedEventMass (fun p : Ω × Ψ => w p.1 * v p.2) (E ×ˢ F) =
      weightedEventMass w E * weightedEventMass v F := by
  have hE0 : ∀ x, 0 ≤ E.indicator w x := by
    intro x
    by_cases hx : x ∈ E <;> simp [Set.indicator, hx, hw x]
  have hF0 : ∀ y, 0 ≤ F.indicator v y := by
    intro y
    by_cases hy : y ∈ F <;> simp [Set.indicator, hy, hv y]
  have hE := hsw.indicator E
  have hF := hsv.indicator F
  have hh := hE.hasSum.mul hF.hasSum (hE.mul_of_nonneg hF hE0 hF0)
  unfold weightedEventMass
  rw [← hh.tsum_eq]
  apply tsum_congr
  intro p
  by_cases he : p.1 ∈ E <;> by_cases hf : p.2 ∈ F <;>
    simp [Set.indicator, he, hf]

variable {ι : Type u} [Fintype ι] {X : ι → Type v}

theorem weightedEventMass_coordinate_rest {w : ∀ i, X i → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, HasSum (w i) 1)
    (i : ι) (E : Set (X i)) (F : Set (∀ j : {j : ι // j ≠ i}, X j)) :
    weightedEventMass (finiteProductWeight w)
      {x | x i ∈ E ∧ (fun j : {j : ι // j ≠ i} => x j) ∈ F} =
      weightedEventMass (w i) E *
        weightedEventMass (finiteProductWeight (fun j : {j : ι // j ≠ i} => w j)) F := by
  classical
  let e := Equiv.piSplitAt i X
  let v := finiteProductWeight (fun j : {j : ι // j ≠ i} => w j)
  let W := fun p : X i × (∀ j : {j : ι // j ≠ i}, X j) => w i p.1 * v p.2
  have he : W ∘ e = finiteProductWeight w := by
    funext x
    exact (Fintype.prod_eq_mul_prod_subtype_ne (fun j => w j (x j)) i).symm
  rw [← he]
  change weightedEventMass (W ∘ e) (e ⁻¹' (E ×ˢ F)) = _
  rw [weightedEventMass_equiv]
  exact weightedEventMass_pair (w := w i) (v := v) (hw i)
    (finiteProductWeight_nonneg (fun j : {j : ι // j ≠ i} => hw j)) (hs i).summable
    (hasSum_finiteProductWeight (fun j : {j : ι // j ≠ i} => hw j)
      (fun j : {j : ι // j ≠ i} => hs j)).summable E F

end
end LambertDigits.Digits.Foundation.EntropyTransfer
