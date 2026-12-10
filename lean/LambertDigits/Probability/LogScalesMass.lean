import LambertDigits.Probability.LogScalesBasis
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The logarithmic weighted measure

Extended integrals may initially be infinite. Finite bounds and Markov
are applied directly in ENNReal; only afterward is a finite exceptional
quantity read as a real number.
-/
noncomputable section
open scoped Classical Topology ENNReal
open MeasureTheory Set Filter
namespace LambertDigits.Probability

/-- Weight dY/Y on the positive half-line; the intervals used lie above one. -/
def logScalesMass : Measure ℝ :=
  volume.withDensity (fun u : ℝ => ENNReal.ofReal u⁻¹)

/-- The exact mass of a positive logarithmic interval. -/
theorem log_scales_mass_ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    logScalesMass (Ioc a b) = ENNReal.ofReal (Real.log b - Real.log a) := by
  have hb : 0 < b := ha.trans_le hab
  have hc : ContinuousOn (fun u : ℝ => u⁻¹) (Icc a b) := by
    apply continuousOn_id.inv₀
    intro u hu
    exact ne_of_gt (ha.trans_le hu.1)
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc a b) volume :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : ∀ᵐ u ∂volume.restrict (Ioc a b), 0 ≤ u⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact inv_nonneg.mpr (ha.trans hu.1).le
  rw [logScalesMass, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb,
    Real.log_div hb.ne' ha.ne']

@[simp] theorem log_scales_mass_ioc_exp {a b : ℝ} (hab : a ≤ b) :
    logScalesMass (Ioc (Real.exp a) (Real.exp b)) = ENNReal.ofReal (b - a) := by
  rw [log_scales_mass_ioc (Real.exp_pos a) (Real.exp_le_exp.mpr hab)]
  simp

@[simp] theorem log_scales_mass_singleton (x : ℝ) : logScalesMass {x} = 0 := by
  simp [logScalesMass, withDensity_apply]

/-- The exact bridge to the real exceptional measure, including empty intervals. -/
theorem log_scales_mass_exception {Y : Set ℝ} (hY : MeasurableSet Y) (X : ℝ) :
    logScalesMass (Yᶜ ∩ Ioc (1 : ℝ) X) = ENNReal.ofReal (logScalesException Y X) := by
  have hnn : ∀ᵐ u ∂volume.restrict (Ioc (1 : ℝ) X),
      0 ≤ Yᶜ.indicator (fun u : ℝ => u⁻¹) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [Set.indicator_apply]
    split_ifs
    · exact inv_nonneg.mpr (by linarith [hu.1])
    · exact le_rfl
  have hi := ofReal_integral_eq_lintegral_ofReal (log_scales_exception_integrable hY X) hnn
  have he : (fun u : ℝ => ENNReal.ofReal (Yᶜ.indicator (fun u : ℝ => u⁻¹) u)) =
      Yᶜ.indicator (fun u : ℝ => ENNReal.ofReal u⁻¹) := by
    funext u
    by_cases hu : u ∈ Y <;> simp [hu]
  rw [he, lintegral_indicator hY.compl, Measure.restrict_restrict hY.compl] at hi
  rw [logScalesMass, withDensity_apply _ (hY.compl.inter measurableSet_Ioc)]
  exact hi.symm

/-- No infinite value is hidden by toReal in this real bridge. -/
theorem log_scales_mass_exception_real {Y : Set ℝ} (hY : MeasurableSet Y) (X : ℝ) :
    logScalesMass.real (Yᶜ ∩ Ioc (1 : ℝ) X) = logScalesException Y X := by
  rw [measureReal_def, log_scales_mass_exception hY X,
    ENNReal.toReal_ofReal (log_scales_exception_nonneg Y X)]

theorem log_scales_mass_prefix_ne_top (X : ℝ) :
    logScalesMass (Ioc (1 : ℝ) X) ≠ ⊤ := by
  have h := log_scales_mass_exception (Y := ∅) MeasurableSet.empty X
  simp only [compl_empty, univ_inter] at h
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem log_scales_mass_prefix_real {X : ℝ} (hX : 1 ≤ X) :
    logScalesMass.real (Ioc (1 : ℝ) X) = Real.log X := by
  rw [measureReal_def, log_scales_mass_ioc (by norm_num) hX, Real.log_one, sub_zero,
    ENNReal.toReal_ofReal (Real.log_nonneg hX)]

/-- The logarithmic mass of an arbitrary fixed subset up to X. -/
def logScalesPartialMass (B : Set ℝ) (X : ℝ) : ℝ :=
  logScalesMass.real (B ∩ Ioc (1 : ℝ) X)

@[simp] theorem log_scales_partial_mass_compl {Y : Set ℝ} (hY : MeasurableSet Y) (X : ℝ) :
    logScalesPartialMass Yᶜ X = logScalesException Y X :=
  log_scales_mass_exception_real hY X

theorem log_scales_partial_mass_nonneg (B : Set ℝ) (X : ℝ) : 0 ≤ logScalesPartialMass B X :=
  ENNReal.toReal_nonneg

theorem log_scales_partial_mass_monotone (B : Set ℝ) : Monotone (logScalesPartialMass B) := by
  intro X X' hX
  apply measureReal_mono
  · exact Set.inter_subset_inter_right _ (Ioc_subset_Ioc_right hX)
  · exact measure_ne_top_of_subset inter_subset_right (log_scales_mass_prefix_ne_top X')

theorem log_scales_partial_mass_le (B : Set ℝ) {X : ℝ} (hX : 1 ≤ X) :
    logScalesPartialMass B X ≤ Real.log X := by
  calc
    _ ≤ logScalesMass.real (Ioc (1 : ℝ) X) :=
      measureReal_mono inter_subset_right (log_scales_mass_prefix_ne_top X)
    _ = _ := log_scales_mass_prefix_real hX

/-- Finite decomposition at an intermediate endpoint; all measures are established to be finite. -/
theorem log_scales_partial_mass_add {B : Set ℝ} (hB : MeasurableSet B)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    logScalesPartialMass B b = logScalesPartialMass B a + logScalesMass.real (B ∩ Ioc a b) := by
  have hs : B ∩ Ioc (1 : ℝ) b = (B ∩ Ioc (1 : ℝ) a) ∪ (B ∩ Ioc a b) := by
    ext u
    simp only [mem_inter_iff, mem_union, mem_Ioc]
    constructor
    · rintro ⟨huB, hu1, hub⟩
      by_cases hua : u ≤ a
      · exact Or.inl ⟨huB, hu1, hua⟩
      · exact Or.inr ⟨huB, lt_of_not_ge hua, hub⟩
    · rintro (⟨huB, hu1, hua⟩ | ⟨huB, hau, hub⟩)
      · exact ⟨huB, hu1, hua.trans hab⟩
      · exact ⟨huB, ha.trans_lt hau, hub⟩
  have hd : Disjoint (B ∩ Ioc (1 : ℝ) a) (B ∩ Ioc a b) := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact (not_lt_of_ge hu.2.2) hv.2.1
  have h1 : logScalesMass (B ∩ Ioc (1 : ℝ) a) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (log_scales_mass_prefix_ne_top a)
  have h2 : logScalesMass (B ∩ Ioc a b) ≠ ⊤ := by
    have hsub : B ∩ Ioc a b ⊆ Ioc (1 : ℝ) b := by
      intro u hu
      exact ⟨ha.trans_lt hu.2.1, hu.2.2⟩
    exact measure_ne_top_of_subset hsub (log_scales_mass_prefix_ne_top b)
  unfold logScalesPartialMass
  rw [hs, measureReal_union hd (hB.inter measurableSet_Ioc) h1 h2]

/-- Markov without a hidden integrability assumption; the upper integral
bound supplies finiteness only in the proof. -/
theorem log_scales_markov {μ : Measure ℝ} {F : ℝ → ℝ} (hF : Measurable F)
    {A : Set ℝ} {δ W : ℝ} (hδ : 0 < δ) (hW : 0 ≤ W)
    (hI : (∫⁻ u in A, ENNReal.ofReal (F u) ∂μ) ≤ ENNReal.ofReal W) :
    μ.real {u ∈ A | δ < F u} ≤ W / δ := by
  have hδ0 : ENNReal.ofReal δ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hδ
  have hm := meas_ge_le_lintegral_div (μ := μ.restrict A)
    hF.ennreal_ofReal.aemeasurable hδ0 ENNReal.ofReal_ne_top
  have hmeas : MeasurableSet {u : ℝ | δ < F u} := measurableSet_lt measurable_const hF
  have he : μ {u ∈ A | δ < F u} = (μ.restrict A) {u | δ < F u} := by
    rw [Measure.restrict_apply hmeas]
    congr 1
    ext u
    simp only [mem_setOf_eq, mem_inter_iff]
    tauto
  have hle : μ {u ∈ A | δ < F u} ≤ ENNReal.ofReal W / ENNReal.ofReal δ := by
    rw [he]
    calc
      _ ≤ (μ.restrict A) {u | ENNReal.ofReal δ ≤ ENNReal.ofReal (F u)} :=
        measure_mono (fun u hu => ENNReal.ofReal_le_ofReal hu.le)
      _ ≤ (∫⁻ u in A, ENNReal.ofReal (F u) ∂μ) / ENNReal.ofReal δ := hm
      _ ≤ _ := by gcongr
  have hr := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top hδ0) hle
  simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_ofReal hW,
    ENNReal.toReal_ofReal hδ.le] using hr

#print axioms log_scales_mass_exception_real
#print axioms log_scales_markov
end LambertDigits.Probability
