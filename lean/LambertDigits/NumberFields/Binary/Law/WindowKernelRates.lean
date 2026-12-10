import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceKernelBound
import LambertDigits.Additive.Model.TameInitialClasses
import LambertDigits.NumberFields.Binary.Law.PartiallyActiveMarksField

/-! # The kernel rates for arbitrary joint finite mark fields -/

noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law.WindowKernel
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem rates_of_budget (C : ℕ) (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop) {S : ℝ → Type} [∀ Y, Fintype (S Y)]
    {J k' : ℝ → ℕ} (F : ∀ Y, ReadField (S Y) (J Y) (k' Y))
    (hbudget : ∀ᶠ Y in l, (F Y).Kbar ≤
      2 * LambertDigits.Additive.Model.TameModel.k C Y * divisorDensity (D Y) * Real.log (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y + 1)) :
    Tendsto (fun Y => (degree d C Y : ℝ) * (F Y).Kbar /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 0) ∧
    Tendsto (fun Y => (F Y).s2Star (LambertDigits.Additive.Model.TameParameters.I C Y η) (mStar Y)
      (DataSourceModel.eta d Y) /
        LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 0) := by
  obtain ⟨A, hA, hbound⟩ := kernel_bounds_eventually d C η hη hηhalf
  have hb := hbound.filter_mono hl
  constructor
  · apply squeeze_zero' (Eventually.of_forall (fun Y =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (F Y).Kbar_nonneg) (Nat.cast_nonneg _))) _
      ((norm_codegree_budget_tendsto ((degreeFactor d C : ℝ) * A) η).mono_left hl)
    filter_upwards [hb, hbudget] with Y hB hK
    exact (hB (S Y) (J Y) (k' Y) (F Y) hK).2.1
  · apply squeeze_zero' ?_ ?_
      ((DataSourceModel.S2_majorant_tendsto d A η).mono_left hl)
    · filter_upwards [((DataSourceModel.mean_tendsto d).eventually_gt_atTop 0).filter_mono hl,
        ((DataSourceModel.eta_tendsto d).eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).filter_mono hl] with Y hμ heta
      have hapos : 0 < DataSourceModel.eta d Y := by
        unfold DataSourceModel.eta
        exact div_pos (by norm_num) (Real.sqrt_pos.mpr hμ)
      exact div_nonneg ((F Y).s2_star_nonneg _ _ hapos heta (F Y).Kbar_nonneg)
        (Nat.cast_nonneg _)
    · filter_upwards [hb, hbudget] with Y hB hK
      exact (hB (S Y) (J Y) (k' Y) (F Y) hK).2.2

theorem marked_geometry_reference (r C G : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (η : ℝ) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (label : ∀ Y, Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * G) (k C Y))
    (hmodel : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
      F Y = PartiallyActiveMarkField.field d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) K (label Y)) :
    ∀ᶠ Y in l,
      Geometry (F Y) (LambertDigits.Additive.Model.TameParameters.I C Y η) (degree d C Y) (mStar Y)
        (LambertDigits.Additive.Model.TameModel.arrayMultiplicity C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y)) ∧
      0 < DataSourceModel.eta d Y ∧
      DataSourceModel.eta d Y ≤ Real.exp (-6) ∧
      ∀ s i a, (F Y).referenceHitMass s i a ≤ DataSourceModel.eta d Y := by
  filter_upwards [hmodel,
    (D_tendsto.eventually_ge_atTop (d.factors.S₀.sup id)).filter_mono hl,
    (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl,
    ((DataSourceModel.mean_tendsto d).eventually_ge_atTop 2).filter_mono hl,
    ((DataSourceModel.eta_tendsto d).eventually
      (ge_mem_nhds (Real.exp_pos (-6)))).filter_mono hl]
      with Y hF hS hlam hnu hμ heta
  obtain ⟨K, hF⟩ := hF
  rw [hF]
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha (haD.trans (by nlinarith [D_pos Y]))
  refine ⟨PartiallyActiveMarkField.field_geometry d r C hr hC Y η hηhalf
    (fun p hp => (Finset.le_sup (f := id) hp).trans hS) hdQ (LambertDigits.Additive.Model.TameModel.goodClass C Y) K (label Y), ?_, heta, ?_⟩
  · unfold DataSourceModel.eta
    exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  · exact PartiallyActiveMarkField.field_atom d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) K (label Y) hμ

theorem marked_rates (r C G : ℕ) (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (label : ∀ Y, Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * G) (k C Y))
    (hmodel : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
      F Y = PartiallyActiveMarkField.field d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) K (label Y)) :
    Tendsto (fun Y => (degree d C Y : ℝ) * (F Y).Kbar /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 0) ∧
    Tendsto (fun Y => (F Y).s2Star (LambertDigits.Additive.Model.TameParameters.I C Y η) (mStar Y)
      (DataSourceModel.eta d Y) /
        LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 0) := by
  apply rates_of_budget d C η hη hηhalf hl F
  filter_upwards [hmodel, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl] with Y hF hlam hnu
  obtain ⟨K, hF⟩ := hF
  rw [hF]
  apply PartiallyActiveMarkField.field_budget_density d r C Y η hηhalf _ (LambertDigits.Additive.Model.TameModel.goodClass C Y) K (label Y)
  intro a ha haD
  exact dvd_Q_of_le_D_sq hlam hnu ha (haD.trans (by nlinarith [D_pos Y]))

end LambertDigits.NumberFields.Binary.Law.WindowKernel
