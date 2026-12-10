import LambertDigits.Additive.ColoredPhaseGeometry
import LambertDigits.Arithmetic.Model.ReadBudget
import LambertDigits.Arithmetic.Model.Deletion
import LambertDigits.Probability.Coupling.Budget
import LambertDigits.Probability.Coupling.Projection

/-! # The genuine entropy budget of the coloured phase field

The universal budget and list-projection theorems are already proved.
Only actually read offsets pay the entropy of their own arithmetic rest.
The original uniform class measure gives the exact divisor-support mean.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The KL cost of the actual finite phase field is bounded by the entropies of
its true rest marginals, using the proved universal budget and projection. -/
theorem coloredPhaseFieldBudgetEntropy (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ)
    (ds T P : Finset ℕ) (hC : ∀ p ∈ P, w p ≤ C)
    (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Fin Q → ℕ → Prop) :
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).Kbar ≤
      2 * ∑ a : Fin Q, (Q : ℝ)⁻¹ * ∑ i : Fin T.card,
        discreteEntropy
          ((coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).W i) :=
  budget_to_list_projection LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
    (fun a => coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val))
    (fun a i => coloredPhaseList w ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val)
    (coloredPhaseFieldProjection w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
    (fun a => coloredBudgetRawAC w C cap upper T P hC (K a) (fun t => read a t.val))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual retained phase field pays the weighted rest cap only on the
original divisor support. Its cost is uniform in the chosen height phase. -/
theorem coloredPhaseFieldBudget (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ)
    (ds full T P : Finset ℕ) (hC : ∀ p ∈ P, w p ≤ C)
    (D x₀ ell L Q mStar B₁ : ℕ) (hQ : 0 < Q) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
    (hpos : ∀ d ∈ ds, 0 < d) (hhalf : ds ⊆ Ioc (D / 2) D)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ Q)
    (good : Fin Q → Prop) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a) :
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K
      (fun a => coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q)).Kbar ≤
      2 * (T.card : ℝ) * divisorDensity D * Real.log ((C * cap : ℕ) + 1) := by
  let read : Fin Q → ℕ → Prop :=
    fun a => coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q
  refine budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
    (fun a => coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val))
    (fun a i => coloredPhaseList w ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val)
    (coloredPhaseFieldProjection w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
    (fun a => coloredBudgetRawAC w C cap upper T P hC (K a) (fun t => read a t.val))
    (fun a i => read a (coloredOffsetEquiv T i).val)
    (fun a i => ∃ d ∈ Ioc (D / 2) D, d ∣ a.val + (coloredOffsetEquiv T i).val)
    ?_ (C * cap)
    (fun a => coloredBudgetRestSupport w C cap upper T P hC (K a) (fun t => read a t.val))
    (fun a => coloredBudgetUnreadRest w C cap upper T P hC (K a) (fun t => read a t.val))
    (divisorDensity D) ?_
  · intro a i hi
    obtain ⟨d, hd, hdv⟩ :=
      coloredPhaseReadHasDivisor (good a) ds full D L a.val mStar B₁ Q hpos hi
    exact ⟨d, hhalf hd, hdv⟩
  · intro i
    have hperiod : divisorModulus D ∣ Q := divisor_modulus_dvd fun d hd =>
      hdQ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    convert (fin_mean_divisor_support hQ hperiod (coloredOffsetEquiv T i).val).le using 1
    apply sum_congr rfl
    intro a _
    simp only [coloredPhaseFieldInitialWeight]
    split_ifs <;> rfl

end LambertDigits.Additive
