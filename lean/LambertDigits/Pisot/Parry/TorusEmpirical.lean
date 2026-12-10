import LambertDigits.Pisot.Parry.EmpiricalMass
import LambertDigits.Pisot.Geometry.TorusAssembly
import LambertDigits.Pisot.Transfer.WeakTorusMean

/-!
# From the unchanged Haar genericity to empirical interval estimates

Compact sets on the torus are used with the upper Portmanteau inequality.
The geometric covering hypothesis is displayed explicitly, independently of
any beta-expansion normality statement.
-/

noncomputable section
open Filter Finset MeasureTheory Set
open scoped Topology ENNReal Classical

namespace LambertDigits.Pisot.Parry

theorem integral_empiricalLaw {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [BorelSpace α] [T1Space α]
    (F : BoundedContinuousFunction α ℂ) (x : ℕ → α) (N : ℕ) :
    (∫ z, F z ∂(empiricalLaw x N : Measure α)) =
      (∑ n ∈ range (N + 1), F (x n)) / (N + 1 : ℕ) := by
  change (∫ z, F z ∂(((N + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ n ∈ range (N + 1), Measure.dirac (x n))) = _
  rw [integral_smul_measure,
    integral_finsetSum_measure (fun n _ => F.integrable (Measure.dirac (x n)))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [div_eq_mul_inv, mul_comm]

theorem empiricalLaw_tendsto_of_haarGeneric {q : ℕ}
    (z : ℕ → UnitAddTorus (Fin q)) (hz : LambertDigits.Pisot.Geometry.HaarGeneric z) :
    Tendsto (empiricalLaw z) atTop (𝓝 (LambertDigits.Pisot.Transfer.haarLaw q)) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).2
  intro F
  have h := (hz F.toContinuousMap).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), F (z n)) / (N + 1 : ℕ))
    atTop (𝓝 (∫ w, F w ∂LambertDigits.Averages.jointTorusHaar (Fin q))) at h
  simp only [integral_empiricalLaw]
  convert h using 1 <;> rfl

/-- Pointwise containment of visits compares the two actual empirical masses. -/
theorem empiricalLaw_apply_le_of_visits {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ]
    (x : ℕ → α) (z : ℕ → γ) (s : Set α) (K : Set γ)
    (hs : MeasurableSet s) (hK : MeasurableSet K)
    (hvisits : ∀ n, x n ∈ s → z n ∈ K) (N : ℕ) :
    (empiricalLaw x N : Measure α) s ≤ (empiricalLaw z N : Measure γ) K := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (empiricalLaw x N : Measure α).real s ≤ (empiricalLaw z N : Measure γ).real K
  rw [empiricalLaw_real_apply x N s hs, empiricalLaw_real_apply z N K hK]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro n hn
  by_cases hxn : x n ∈ s
  · simp only [if_pos hxn, if_pos (hvisits n hxn), le_refl]
  · simp only [if_neg hxn]
    split_ifs <;> norm_num

/-- A compact torus covering with mass proportional to interval length
    supplies the upper empirical estimate. -/
theorem limsup_empiricalInterval_le_of_compact_cover {q : ℕ}
    (x : ℕ → ℝ) (z : ℕ → UnitAddTorus (Fin q))
    (hz : LambertDigits.Pisot.Geometry.HaarGeneric z) (C : ℝ≥0∞)
    (hcover : ∀ a b : ℝ, ∃ K : Set (UnitAddTorus (Fin q)),
      IsCompact K ∧ LambertDigits.Averages.jointTorusHaar (Fin q) K ≤
        C * ENNReal.ofReal (b - a) ∧
      ∀ n, x n ∈ Icc a b → z n ∈ K) :
    ∀ a b : ℝ,
      atTop.limsup (fun N => (empiricalLaw x N : Measure ℝ) (Icc a b)) ≤
        C * ENNReal.ofReal (b - a) := by
  intro a b
  obtain ⟨K, hK, hmass, hvisits⟩ := hcover a b
  calc
    _ ≤ atTop.limsup (fun N =>
        (empiricalLaw z N : Measure (UnitAddTorus (Fin q))) K) :=
      limsup_le_limsup (Eventually.of_forall
        (empiricalLaw_apply_le_of_visits x z (Icc a b) K measurableSet_Icc
          hK.measurableSet hvisits))
    _ ≤ LambertDigits.Averages.jointTorusHaar (Fin q) K :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        (empiricalLaw_tendsto_of_haarGeneric z hz) hK.isClosed
    _ ≤ _ := hmass

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.integral_empiricalLaw
#print axioms LambertDigits.Pisot.Parry.empiricalLaw_tendsto_of_haarGeneric
#print axioms LambertDigits.Pisot.Parry.limsup_empiricalInterval_le_of_compact_cover
