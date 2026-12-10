import LambertDigits.NumberFields.Galois.ResonanceUWindowSchema
import LambertDigits.NumberFields.Galois.WindowKernelRates

/-! # Unchanged reference and budget rates of the joint U-field -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveUField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem field_atom (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hμ : 2 ≤ ActiveSourceModel.mean d.factors.P₀ Y) :
    ∀ s i a, (field d r C R Y η good K).referenceHitMass s i a ≤
      ActiveSourceModel.eta d.factors.P₀ Y := by
  let A := (data d r C Y η good K).marked (residueLabel d r C R Y η)
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    A.field A.P A.q A.A A.projection
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k C Y) (ActiveSourceModel.budgetData (K s) _)).1
  · exact A.ll
  · apply (data d r C Y η good K).marked_one_read
    intro s i a y y' hy hy'
    exact sourceList_one_read d r C Y η good s i
      (mem_filter.mp hy).1 (mem_filter.mp hy').1
  · unfold ActiveSourceModel.eta
    positivity
  · intro s i y
    exact ActiveSourceModel.budget_data_q_atom_le (K s) _ _
      (poisson_mass_le_two_div_sqrt hμ) i y

theorem field_budget_density (r C R : ℕ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    (field d r C R Y η good K).Kbar ≤
      2 * k C Y * divisorDensity (D Y) * Real.log (w Y + 1) := by
  let A := (data d r C Y η good K).marked (residueLabel d r C R Y η)
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    A.field (fun s => ActiveSourceModel.budgetData (K s)
      (fun i => read C Y η good s i.val)) A.A A.projection A.ll
    (fun s i => read C Y η good s i.val)
    (fun s i => ∃ a ∈ Ioc (D Y / 2) (D Y), a ∣ s.val + i.val)
    (fun s i hi => LambertDigits.Additive.Model.TameModel.read_has_divisor C Y η hη good s hi) (w Y)
    (fun s => ActiveSourceModel.budget_data_w_support (K s) _)
    (fun s => ActiveSourceModel.budget_data_w_unread (K s) _)
  intro i
  have hmod : divisorModulus (D Y) ∣ Q Y := divisor_modulus_dvd fun a ha =>
    hdQ a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  calc
    _ = ∑ s : Fin (Q Y), (Q Y : ℝ)⁻¹ *
        (if ∃ a ∈ Ioc (D Y / 2) (D Y), a ∣ s.val + i.val then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro s hs
      dsimp only [A, data, ListData.marked, ListData.filtered, ListData.field,
        PartiallyActiveMarkField.data, readFieldFromDiscreteLaws, initialDistribution, initialWeight]
      split_ifs <;> rfl
    _ ≤ divisorDensity (D Y) := (fin_mean_divisor_support (Q_pos Y) hmod i.val).le

theorem kernel_data_eventually (r C R : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (η : ℝ) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * ((c ^ r) ^ R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = field d r C R Y η (goodClass C Y) K) :
    ∀ᶠ Y in l,
      Geometry (F Y) (LambertDigits.Additive.Model.TameParameters.I C Y η) (degree d C Y) (mStar Y)
        (arrayMultiplicity C Y η (goodClass C Y)) ∧
      0 < ActiveSourceModel.eta d.factors.P₀ Y ∧
      ActiveSourceModel.eta d.factors.P₀ Y ≤ Real.exp (-6) ∧
      (∀ s i a, (F Y).referenceHitMass s i a ≤ ActiveSourceModel.eta d.factors.P₀ Y) ∧
      (F Y).Kbar ≤ 2 * k C Y * divisorDensity (D Y) * Real.log (w Y + 1) := by
  filter_upwards [hmodel,
    (D_tendsto.eventually_ge_atTop (d.factors.S₀.sup id)).filter_mono hl,
    (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl,
    ((ActiveSourceModel.mean_tendsto d.factors.κ₀_pos
      d.factors.active_mertens).eventually_ge_atTop 2).filter_mono hl,
    ((ActiveSourceModel.eta_tendsto d.factors.κ₀_pos d.factors.active_mertens).eventually
      (ge_mem_nhds (Real.exp_pos (-6)))).filter_mono hl]
    with Y hF hS hlam hnu hμ heta
  obtain ⟨K, hFK⟩ := hF
  rw [hFK]
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha (haD.trans (by nlinarith [D_pos Y]))
  refine ⟨field_geometry d r C R hr hC Y η hηhalf
    (fun p hp => (le_sup (f := id) hp).trans hS) hdQ (goodClass C Y) K,
    ?_, heta, field_atom d r C R Y η (goodClass C Y) K hμ,
    field_budget_density d r C R Y η hηhalf hdQ (goodClass C Y) K⟩
  unfold ActiveSourceModel.eta
  exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))

#print axioms field_atom
#print axioms field_budget_density
#print axioms kernel_data_eventually
end LambertDigits.NumberFields.Galois.PartiallyActiveUField
