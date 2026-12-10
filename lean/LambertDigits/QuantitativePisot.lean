import LambertDigits.Rates.Pisot.ParryGibbs
import LambertDigits.Rates.Pisot.ParryMixing

/-!
# Quantitative Parry bounds for actual greedy Pisot digits

Quantitative inequalities for the original greedy cylinders and Parry
measure. Their constants are finite formulas in the actual Markov
partition. An algorithm computing a complete threshold for the later
Pisot rate theorem is not asserted here.
-/
noncomputable section
open Set LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry MeasureTheory
namespace LambertDigits

/-- Gibbs part: every nonempty original greedy
cylinder has a uniform positive lower bound of order `β^(-r)`. -/
theorem quantitative_parry_gibbs {β : ℝ} (hβ : IsPisot β) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ∀ w : Fin r → ℕ,
      (greedyCylinder β r w).Nonempty →
        c / β^r ≤ (parryMeasure β).real (greedyCylinder β r w) :=
  LambertDigits.Rates.Pisot.exists_parry_gibbs hβ

/-- The mixing
prefactor is at least one, and the geometric rate lies strictly between
zero and one. The future event is arbitrary and measurable. -/
theorem quantitative_parry_psi_mixing {β : ℝ} (hβ : IsPisot β) :
    ∃ C θ : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ r : ℕ, ∀ w : Fin r → ℕ, ∀ g : ℕ, ∀ F : Set ℝ, MeasurableSet F →
        (parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) ≤
          (1 + C * θ^g) * (parryMeasure β).real (greedyCylinder β r w) *
            (parryMeasure β).real ((betaMap β)^[r+g] ⁻¹' F) :=
  LambertDigits.Rates.Pisot.parry_psi_mixing hβ

/-- the literal finite-partition constants
satisfy the required ranges and give the stronger two-sided relative
error bound for the actual cylinders and future events. -/
theorem quantitative_parry_literal_constants {β : ℝ} (hβ : IsPisot β) :
    0 < LambertDigits.Rates.Pisot.gibbsConstant hβ ∧
    1 ≤ LambertDigits.Rates.Pisot.parryMixingConstant hβ ∧
    0 < LambertDigits.Rates.Pisot.parryMixingRate hβ ∧
    LambertDigits.Rates.Pisot.parryMixingRate hβ < 1 ∧
    ∀ r : ℕ, ∀ w : Fin r → ℕ, ∀ g : ℕ, ∀ F : Set ℝ, MeasurableSet F →
      |(parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) -
        (parryMeasure β).real (greedyCylinder β r w) * (parryMeasure β).real F| ≤
        LambertDigits.Rates.Pisot.parryMixingConstant hβ * LambertDigits.Rates.Pisot.parryMixingRate hβ ^ g *
          (parryMeasure β).real (greedyCylinder β r w) * (parryMeasure β).real F :=
  ⟨LambertDigits.Rates.Pisot.gibbsConstant_pos hβ, LambertDigits.Rates.Pisot.parryMixingConstant_ge_one hβ,
    (LambertDigits.Rates.Pisot.parryMixingRate_bounds hβ).1,
    (LambertDigits.Rates.Pisot.parryMixingRate_bounds hβ).2,
    fun _ w g _ hF => LambertDigits.Rates.Pisot.greedyCylinder_future_mixing hβ w g hF⟩

/-- the actual Parry reference law is
simultaneously Gibbs and geometrically ψ-mixing, with no symbolic-model
or mixing hypothesis in the statement. -/
theorem quantitative_parry_reference {β : ℝ} (hβ : IsPisot β) :
    ∃ c C θ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      (∀ r : ℕ, ∀ w : Fin r → ℕ, (greedyCylinder β r w).Nonempty →
        c / β^r ≤ (parryMeasure β).real (greedyCylinder β r w)) ∧
      (∀ r : ℕ, ∀ w : Fin r → ℕ, ∀ g : ℕ, ∀ F : Set ℝ, MeasurableSet F →
        (parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) ≤
          (1 + C * θ^g) * (parryMeasure β).real (greedyCylinder β r w) *
            (parryMeasure β).real ((betaMap β)^[r+g] ⁻¹' F)) :=
  ⟨LambertDigits.Rates.Pisot.gibbsConstant hβ, LambertDigits.Rates.Pisot.parryMixingConstant hβ,
    LambertDigits.Rates.Pisot.parryMixingRate hβ, LambertDigits.Rates.Pisot.gibbsConstant_pos hβ,
    LambertDigits.Rates.Pisot.parryMixingConstant_ge_one hβ,
    (LambertDigits.Rates.Pisot.parryMixingRate_bounds hβ).1,
    (LambertDigits.Rates.Pisot.parryMixingRate_bounds hβ).2,
    fun _ w hw => LambertDigits.Rates.Pisot.parry_gibbs_lower hβ w hw,
    fun _ w g _ hF => LambertDigits.Rates.Pisot.greedyCylinder_future_upper hβ w g hF⟩

end LambertDigits

#print axioms LambertDigits.quantitative_parry_gibbs
#print axioms LambertDigits.quantitative_parry_psi_mixing
#print axioms LambertDigits.quantitative_parry_literal_constants
#print axioms LambertDigits.quantitative_parry_reference
