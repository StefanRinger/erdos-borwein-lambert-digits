import LambertDigits.Collision.LowFrequencyTauTransfer
import LambertDigits.Collision.MarksPoissonBound

/-! # The marked low frequency collision value πγ²/2

The actual marked source
contribution is connected to the true marked Poisson sum by the
established model coupling. Its evaluation uses a fixed periodic
cutoff before taking the limit. The only assumption remaining in
this entire low frequency part is Lemma.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Collision

theorem low_frequency_tau_of_model (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∀ R : ℕ, 1 ≤ R → ∀ γ : LambertDigits.Digits.Laws.OddResidue R,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
        ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
          ‖deepTauContribution R γ X u -
            (((LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2 : ℝ) : ℂ)‖ ≤ ε := by
  intro R hR γ ε hε
  have he : 0 < ε / 2 := by linarith
  filter_upwards [low_tau_transfer_uniform hModell (ε / 2) he,
    marks_poisson_sum_uniform R hR γ (ε / 2) he] with X hTransfer hPoisson
  intro u hu huX
  have hcast : (((LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2 : ℝ) : ℂ) =
      (LambertDigits.Digits.Laws.elementaryMarkDensity R γ : ℂ) ^ 2 / 2 := by
    push_cast
    rfl
  rw [hcast]
  calc
    _ ≤ ‖deepTauContribution R γ X u - marksPoissonSum R γ X u‖ +
        ‖marksPoissonSum R γ X u - (LambertDigits.Digits.Laws.elementaryMarkDensity R γ : ℂ) ^ 2 / 2‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 :=
      add_le_add (hTransfer u ⟨hu, huX⟩ R γ) (hPoisson u ⟨hu, huX⟩)
    _ = ε := by ring

#print axioms low_frequency_tau_of_model

end LambertDigits.Collision
