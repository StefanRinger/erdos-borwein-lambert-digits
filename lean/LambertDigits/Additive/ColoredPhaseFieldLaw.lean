import LambertDigits.Additive.ColoredPhaseField

/-! # The phase field is the image of the one actual coupling

Unread offsets have empty lists, so masking their arithmetic remainder
does not alter the literal model target lists used in the loss balance.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
At every coupled sample, the budget read value yields exactly the genuine
model phase targets, including at the offsets with zero masked remainder. -/
theorem coloredPhaseListAtCoupling (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) (i : Fin T.card) :
    coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read (coloredOffsetEquiv T i).val
      (weightedColorPath C T nz.2 i +
        coloredRestPath w C cap upper T (fun t => read t.val) nz.1 i) =
      encodePhaseCells ds x₀ ell hg hx hphase a b
        (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz
          (coloredOffsetEquiv T i)) := by
  by_cases ht : read (coloredOffsetEquiv T i).val
  · simp only [coloredPhaseList, weightedColorPath, coloredRestPath, ht, ite_true,
      coloredModelPhaseTargets]
  · simp only [coloredPhaseList, coloredModelPhaseTargets, coloredPhaseTargets,
      rawTargetList, ht, ite_false, filter_empty, encodePhaseCellsEmpty]

section Field

variable (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
  (hC : ∀ p ∈ P, w p ≤ C) (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ}
  (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
  {N ξ : ℝ}
  (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
  (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual finite path mass is the pushforward of the same original full
colour coupling used in all arithmetic and phase-loss comparisons. -/
theorem coloredPhaseFieldActualLaw (a : Fin Q)
    (x : Fin T.card → Finset (Fin (phaseCellCount ds x₀ ell g))) :
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).P a x =
      ((K a).law.image (fun nz i => encodePhaseCells ds x₀ ell hg hx hphase a.val b
        (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a.val g b (read a) nz
          (coloredOffsetEquiv T i)))).mass x := by
  change (((coloredBudgetData w C cap upper T P hC (K a)
    (fun t => read a t.val)).X).image (fun y i =>
      coloredPhaseList w ds x₀ ell L Q hg hx hphase a.val b (read a)
        (coloredOffsetEquiv T i).val (y i))).mass x = _
  have hX : (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).X =
      (K a).law.image (fun nz i => weightedColorPath C T nz.2 i +
        coloredRestPath w C cap upper T (fun t => read a t.val) nz.1 i) := by
    apply ext_mass
    exact coloredBudgetActualLaw w C cap upper T P hC (K a) (fun t => read a t.val)
  rw [hX, image_composition]
  apply congrArg (fun f => ((K a).law.image f).mass x)
  funext nz i
  exact coloredPhaseListAtCoupling w C cap upper ds T x₀ ell L Q hg hx hphase
    a.val b (read a) nz i

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every finite phase-path expectation is the literal expectation under the
original full coupling; no intermediate independent model is introduced. -/
theorem coloredPhaseFieldExpectation (a : Fin Q)
    (f : (Fin T.card → Finset (Fin (phaseCellCount ds x₀ ell g))) → ℝ) :
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).expectation a f =
      (K a).law.mean (fun nz => f (fun i =>
        encodePhaseCells ds x₀ ell hg hx hphase a.val b
          (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a.val g b (read a) nz
            (coloredOffsetEquiv T i)))) := by
  unfold ReadField.expectation
  simp_rw [coloredPhaseFieldActualLaw]
  exact mean_image_fintype _ _ _

end Field
end LambertDigits.Additive
