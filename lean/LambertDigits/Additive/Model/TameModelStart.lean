import LambertDigits.Additive.Model.TameModelLaws
import LambertDigits.Additive.Model.TameInitialClasses

/-!
# Established initialization of the tame model on all large real scales

The coupling is chosen from the established sieve lemma. The divisor
condition and normalization follow from the parameter limits. This is
existence of the concrete geometric model; no nonvalue or Poisson
statement is assumed or asserted.
-/

noncomputable section
open LambertDigits.Arithmetic.Model
open scoped Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- For fixed f, C, and eta, the actual model with intensity at most
1+epsilon exists on every sufficiently large real scale. -/
theorem model_start_threshold {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      ∃ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
        Geometry (modelField f C Y η (goodClass C Y) K)
          (TameParameters.I C Y η) (codegree C Y) (mStar Y)
          (arrayMultiplicity C Y η (goodClass C Y)) ∧
        (modelField f C Y η (goodClass C Y) K).b ≤ 1 + ε := by
  obtain ⟨YK, hYK1, hK⟩ := TameParameters.model_coupling_threshold C
  obtain ⟨YD, hD⟩ := dvd_q_threshold
  obtain ⟨YR, _hYR1, hR⟩ := TameParameters.normalization_threshold C ε hε
  refine ⟨max YK (max YD YR), hYK1.trans (le_max_left _ _), ?_⟩
  intro Y hY
  have hYK : YK ≤ Y := (le_max_left _ _).trans hY
  have hYDR : max YD YR ≤ Y := (le_max_right _ _).trans hY
  have hYD : YD ≤ Y := (le_max_left _ _).trans hYDR
  have hYR : YR ≤ Y := (le_max_right _ _).trans hYDR
  let K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s :=
    fun s => Classical.choice (hK Y hYK s)
  have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
    intro d hd hdD
    apply hD Y hYD d hd
    have hD1 : 1 ≤ D Y := D_pos Y
    nlinarith
  have hn := hR Y hYR
  refine ⟨K, model_field_geometry hf C hC Y η hη hdQ (goodClass C Y) K, ?_⟩
  calc
    _ ≤ (TameParameters.I C Y η : ℝ) / TameParameters.J C Y η :=
      model_field_intensity_le hf C hC Y η hη hdQ (goodClass C Y) K
    _ = (TameParameters.LPrime C Y : ℝ) /
        (ell Y - TameParameters.x0 C Y : ℕ) :=
      TameParameters.normalization_eq C Y η hη0 (by linarith) hn.1
    _ ≤ 1 + ε := hn.2

/-- A tame member of the class supplies a suitable constant and
the established model initialization itself; the stated contracts are established.
-/
theorem model_start_tame {f : ℕ → ℕ} (hf : Class f) (hz : tame f)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧
      (∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) ∧
      ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
        ∃ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
          Geometry (modelField f C Y η (goodClass C Y) K)
            (TameParameters.I C Y η) (codegree C Y) (mStar Y)
            (arrayMultiplicity C Y η (goodClass C Y)) ∧
          (modelField f C Y η (goodClass C Y) K).b ≤ 1 + ε := by
  obtain ⟨C, hC1, hC⟩ := hz
  exact ⟨C, hC1, hC, model_start_threshold hf.additive C hC hη0 hη hε⟩

#print axioms model_start_threshold
#print axioms model_start_tame

end LambertDigits.Additive.Model.TameModel
