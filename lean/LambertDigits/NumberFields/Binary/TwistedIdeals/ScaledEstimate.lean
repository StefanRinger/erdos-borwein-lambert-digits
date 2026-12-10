import LambertDigits.NumberFields.Binary.TwistedIdeals.LatticeEstimate
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Uniform estimates for the actual dilates of a fixed lattice region -/
noncomputable section
open Set Finset MeasureTheory MeasureTheory.Measure
open scoped Classical NNReal Pointwise
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {k J : ℕ}

/-- The actual real volume of a positive dilate. -/
theorem volume_real_pos_smul (D : Set (Fin (k + 1) → ℝ)) {R : ℝ} (hR : 0 < R) :
    volume.real (R • D) = R ^ (k + 1) * volume.real D := by
  rw [Measure.real, addHaar_smul_of_nonneg volume hR.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Measure.real]

/-- A fixed actual Lipschitz boundary gives one constant for every positive
dilate and every literal periodic bounded lattice weight. -/
theorem periodic_scaled_lattice_sum_with_main_term
    (D : Set (Fin (k + 1) → ℝ)) (hD : MeasurableSet D) (hbounded : Bornology.IsBounded D)
    (L : ℝ≥0) (f : Fin J → (Fin k → ℝ) → (Fin (k + 1) → ℝ))
    (hf : ∀ j, LipschitzOnWith L (f j) (unitBox k))
    (hcover : ∀ y ∈ frontier D, ∃ j x, x ∈ unitBox k ∧ f j x = y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M → ∀ R : ℝ, 0 < R →
      ∀ S : Finset (Fin (k + 1) → ℤ),
      (∀ x : Fin (k + 1) → ℤ, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ R • D) →
      ∀ w : (Fin (k + 1) → ℤ) → ℝ, (∀ x, |w x| ≤ 1) →
      (∀ z r, w (cellPoint M z r) = w (fun i => (r i).val)) →
      |(∑ x ∈ S, w x) - residueMean M w * volume.real D * R ^ (k + 1)| ≤
        C * ((M : ℝ) ^ (k + 1) + M * R ^ k) := by
  obtain ⟨A, hA, hnorm⟩ := hbounded.exists_pos_norm_le
  refine ⟨chartErrorConstant J k L, by unfold chartErrorConstant; positivity, ?_⟩
  intro M hM R hR S hS w hw hperiod
  have hscaled : MeasurableSet (R • D) :=
    (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding.measurableSet_image.mpr hD
  have hbound : ∀ x ∈ R • D, ∀ i, |x i| ≤ R * A := by
    rintro x ⟨y, hy, rfl⟩ i
    change |R * y i| ≤ R * A
    rw [abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm y i).trans (hnorm y hy)) hR.le
  have hcov : ∀ y ∈ frontier (R • D), ∃ j x, x ∈ unitBox k ∧ R • f j x = y := by
    intro y hy
    have hfront : R • frontier D = frontier (R • D) := by
      simpa only [Homeomorph.smulOfNeZero_apply, Set.image_smul] using
        (Homeomorph.smulOfNeZero R hR.ne').image_frontier D
    rw [← hfront] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨j, x, hx, hfx⟩ := hcover z hz
    exact ⟨j, x, hx, congr_arg (fun t => R • t) hfx⟩
  have he := periodic_lattice_sum_with_main_term M hM R hR.le L f hf S (R • D)
    hscaled hS (R * A) (by positivity) hbound hcov w hw hperiod
  rw [volume_real_pos_smul D hR] at he
  simpa only [mul_assoc, mul_comm (R ^ (k + 1)) (volume.real D)] using he

end LambertDigits.NumberFields.Binary.TwistedIdeals
