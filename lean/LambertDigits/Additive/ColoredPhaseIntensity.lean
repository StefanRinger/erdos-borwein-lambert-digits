import LambertDigits.Additive.ColoredPhaseFieldLaw

/-! # The genuine phase-field intensity as an original coupling mean

This file concerns `ReadField.b`, whose expectation is taken under the
actual joint path mass. The independent reference convolution is used
separately for the entropy and small-atom estimates.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Coding the actual phase lists preserves their complete incidence sum. -/
theorem coloredPhasePathTotal (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) :
    (∑ c : Fin (phaseCellCount ds x₀ ell g), ReadField.hits
      (fun i : Fin T.card => encodePhaseCells ds x₀ ell hg hx hphase a b
        (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz
          (coloredOffsetEquiv T i))) c) =
      ∑ t : Offset T,
        (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).card := by
  rw [ReadField.sum_hits_eq_sum_card]
  calc
    _ = ∑ i : Fin T.card,
        (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz
          (coloredOffsetEquiv T i)).card := by
      apply sum_congr rfl
      intro i _
      exact encodePhaseCellsCard ds x₀ ell hg hx hphase a b _
        (coloredPhaseTargetsSubset w ds x₀ ell L Q a g b read (coloredOffsetEquiv T i).val _)
    _ = _ := Fintype.sum_equiv (coloredOffsetEquiv T) _ _ (fun _ => rfl)

section Field

variable (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
  (hC : ∀ p ∈ P, w p ≤ C) (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ}
  (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
  {N ξ : ℝ}
  (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
  (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The total actual target-cell expectation in one initial class equals the
literal original coupling mean of all genuine phase-target incidences. -/
theorem coloredPhaseFieldTotalExpectation (a : Fin Q) :
    (∑ c : Fin (phaseCellCount ds x₀ ell g),
      (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).expectation
        a (fun x => (ReadField.hits x c : ℝ))) =
      (K a).law.mean (fun nz =>
        ((∑ t : Offset T,
          (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a.val g b (read a) nz t).card) : ℝ)) := by
  calc
    _ = (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).expectation
        a (fun x => ((∑ c, ReadField.hits x c) : ℝ)) := by
      unfold ReadField.expectation
      simp only [Nat.cast_sum, mul_sum]
      rw [sum_comm]
    _ = _ := by
      rw [coloredPhaseFieldExpectation]
      congr 1
      funext nz
      exact_mod_cast coloredPhasePathTotal w C cap upper ds T x₀ ell L Q hg hx hphase
        a.val b (read a) nz

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true phase-field intensity is the original uniform class mean of its
actual coupled target count divided by the exact original cell count. -/
theorem coloredPhaseIntensityEq :
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).b =
      ((1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
        ((∑ t : Offset T,
          (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a.val g b (read a) nz t).card) : ℝ))) /
        (phaseCellCount ds x₀ ell g : ℝ) := by
  unfold ReadField.b
  simp_rw [coloredPhaseFieldTotalExpectation, coloredPhaseFieldInitialWeight]
  rw [← mul_sum, one_div]

end Field
end LambertDigits.Additive
