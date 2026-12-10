import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceUWindowSchema
import LambertDigits.NumberFields.Binary.Law.WindowKernelRates

/-! # Unchanged reference and budget rates of the joint U-field -/
noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem field_atom (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hμ : 2 ≤ DataSourceModel.mean d Y) :
    ∀ s i a, (field d r C R Y η good K).referenceHitMass s i a ≤
      DataSourceModel.eta d Y := by
  let A := (data d r C Y η good K).marked (residueLabel d r C R Y η)
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    A.field A.P A.q A.A A.projection
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k C Y) (DataSourceModel.budgetData d (K s) _)).1
  · exact A.ll
  · apply (data d r C Y η good K).marked_one_read
    intro s i a y y' hy hy'
    exact sourceList_one_read d r C Y η good s i
      (mem_filter.mp hy).1 (mem_filter.mp hy').1
  · unfold DataSourceModel.eta
    positivity
  · intro s i y
    exact DataSourceModel.budget_data_q_atom_le d (K s) _ hμ i y

theorem field_budget_density (r C R : ℕ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C R Y η good K).Kbar ≤
      2 * k C Y * divisorDensity (D Y) * Real.log (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y + 1) := by
  let A := (data d r C Y η good K).marked (residueLabel d r C R Y η)
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    A.field (fun s => DataSourceModel.budgetData d (K s)
      (fun i => read C Y η good s i.val)) A.A A.projection A.ll
    (fun s i => read C Y η good s i.val)
    (fun s i => ∃ a ∈ Ioc (D Y / 2) (D Y), a ∣ s.val + i.val)
    (fun s i hi => LambertDigits.Additive.Model.TameModel.read_has_divisor C Y η hη good s hi) (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y)
    (fun s => DataSourceModel.budget_data_w_support d (K s) _)
    (fun s => DataSourceModel.budget_data_w_unread d (K s) _)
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
      ∃ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
        F Y = field d r C R Y η (goodClass C Y) K) :
    ∀ᶠ Y in l,
      Geometry (F Y) (LambertDigits.Additive.Model.TameParameters.I C Y η) (degree d C Y) (mStar Y)
        (arrayMultiplicity C Y η (goodClass C Y)) ∧
      0 < DataSourceModel.eta d Y ∧
      DataSourceModel.eta d Y ≤ Real.exp (-6) ∧
      (∀ s i a, (F Y).referenceHitMass s i a ≤ DataSourceModel.eta d Y) ∧
      (F Y).Kbar ≤ 2 * k C Y * divisorDensity (D Y) * Real.log (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y + 1) := by
  filter_upwards [hmodel,
    (D_tendsto.eventually_ge_atTop (d.factors.S₀.sup id)).filter_mono hl,
    (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl,
    ((DataSourceModel.mean_tendsto d).eventually_ge_atTop 2).filter_mono hl,
    ((DataSourceModel.eta_tendsto d).eventually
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
  unfold DataSourceModel.eta
  exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUField
