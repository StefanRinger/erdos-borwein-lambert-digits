import LambertDigits.Additive.GroupedTameField

/-! # Unchanged actual entropy budget under the independent grouping shift -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), averaging
the independent grouping residue leaves every original class test unchanged. -/
theorem sumUniformPatternResidue (F : Finset ℕ) (Q : ℕ) (test : Fin Q → ℝ) :
    (∑s : Fin Q×Fin (patternSpan F),(Q : ℝ)⁻¹*(patternSpan F : ℝ)⁻¹*test s.1)=
      ∑a : Fin Q,(Q : ℝ)⁻¹*test a := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have hM : (patternSpan F : ℝ)≠0 := by exact_mod_cast (patternSpanPositive F).ne'
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

namespace GroupedTame
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), grouping
does not change the true dependent-rest entropy budget or the original
divisor-support average; all original classes keep their original mass. -/
theorem fieldBudget (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (hη : η≤1/2) (hdQ : ∀d : ℕ,0<d → d≤D Y → d∣Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a) :
    (field F f C Y η good K).Kbar≤
      2*(k C Y : ℝ)*divisorDensity (D Y)*Real.log ((w Y : ℝ)+1) := by
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (field F f C Y η good K)
    (fun s => budgetData C Y η good s.1 (K s.1))
    (list F f C Y η good) (fieldProjection F f C Y η good K)
    (fun s => budget_data_raw_ac C Y η good s.1 (K s.1))
    (fun s i => read C Y η good s.1 i.val)
    (fun s i => ∃d∈Ioc (D Y/2) (D Y),d∣s.1.val+i.val)
    (fun s i hi => read_has_divisor C Y η hη good s.1 hi) (w Y)
    (fun s => budget_data_w_support C Y η good s.1 (K s.1))
    (fun s => budget_data_w_unread C Y η good s.1 (K s.1))
  intro i
  have hp : divisorModulus (D Y)∣Q Y := divisor_modulus_dvd fun d hd =>
    hdQ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have hsum := sumUniformPatternResidue F (Q Y)
    (fun a => if ∃d∈Ioc (D Y/2) (D Y),d∣a.val+i.val then (1 : ℝ) else 0)
  have hs : (∑s : Fin (Q Y)×Fin (patternSpan F),(field F f C Y η good K).π s*
      (if ∃d∈Ioc (D Y/2) (D Y),d∣s.1.val+i.val then (1 : ℝ) else 0))=
      ∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*
        (if ∃d∈Ioc (D Y/2) (D Y),d∣a.val+i.val then (1 : ℝ) else 0) := by
    simpa only [fieldInitialWeight] using hsum
  have hr : (∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*
      (if ∃d∈Ioc (D Y/2) (D Y),d∣a.val+i.val then (1 : ℝ) else 0))≤divisorDensity (D Y) := by
    convert (fin_mean_divisor_support (Q_pos Y) hp i.val).le using 1
  convert hs.le.trans hr using 1
  apply sum_congr rfl
  intro s _
  split_ifs <;> rfl

end GroupedTame
end LambertDigits.Additive

#print axioms LambertDigits.Additive.GroupedTame.fieldBudget
