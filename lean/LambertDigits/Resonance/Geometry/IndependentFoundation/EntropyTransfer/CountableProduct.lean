import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonEventMass
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic

/-!
# Finite products of actual countable nonnegative distributions

All products are proved summable and normalized by finite-type induction.
The construction uses literal weights, not an independence assumption or
an external probability-space axiom.
-/

universe u v

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Filter
open scoped Topology Classical

noncomputable section

set_option maxHeartbeats 1200000 in
theorem hasSum_finite_pi_product (ι : Type u) [Fintype ι] :
    ∀ (X : ι → Type v) (w : ∀ i, X i → ℝ) (a : ι → ℝ),
      (∀ i x, 0 ≤ w i x) → (∀ i, HasSum (w i) (a i)) →
        HasSum (fun x : ∀ i, X i => ∏ i, w i (x i)) (∏ i, a i) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun I _ => ∀ (X : I → Type v) (w : ∀ i, X i → ℝ) (a : I → ℝ),
      (∀ i x, 0 ≤ w i x) → (∀ i, HasSum (w i) (a i)) →
        HasSum (fun x : ∀ i, X i => ∏ i, w i (x i)) (∏ i, a i)) ?_ ?_ ?_ ι
  · intro α β hβ e ih X w a h0 hs
    letI : Fintype α := Fintype.ofEquiv β e.symm
    have hh := ih (fun i => X (e i)) (fun i => w (e i)) (fun i => a (e i))
      (fun i x => h0 (e i) x) (fun i => hs (e i))
    apply (Equiv.piCongrLeft X e).hasSum_iff.mp
    convert hh using 1
    · funext x
      exact (Fintype.prod_equiv e (fun i => w (e i) (x i))
        (fun j => w j (Equiv.piCongrLeft X e x j)) (fun i => by simp)).symm
    · exact (Fintype.prod_equiv e (fun i => a (e i)) a (fun i => rfl)).symm
  · intro X w a h0 hs
    simpa only [Fintype.prod_empty] using
      (hasSum_unique (fun x : ∀ i : PEmpty, X i => ∏ i, w i (x i)))
  · intro α hα ih X w a h0 hs
    have htail := ih (fun i => X (some i)) (fun i => w (some i)) (fun i => a (some i))
      (fun i x => h0 (some i) x) (fun i => hs (some i))
    have htail0 : ∀ x : ∀ i : α, X (some i), 0 ≤ ∏ i, w (some i) (x i) :=
      fun x => prod_nonneg (fun i hi => h0 (some i) (x i))
    have hprod := (hs none).mul htail
      ((hs none).summable.mul_of_nonneg htail.summable (h0 none) htail0)
    have hh := (Equiv.piOptionEquivProd (β := X)).hasSum_iff.mpr hprod
    change HasSum (fun x : ∀ i : Option α, X i =>
      w none (x none) * ∏ i : α, w (some i) (x (some i)))
      (a none * ∏ i : α, a (some i)) at hh
    simpa only [Fintype.prod_option] using hh

end
end LambertDigits.Digits.Foundation.EntropyTransfer
