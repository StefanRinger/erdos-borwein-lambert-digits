import LambertDigits.Foundations.Analytic.ArithmeticAntipinningCore
import LambertDigits.Foundations.Analytic.ArithmeticMajorantBudget
import LambertDigits.Foundations.Analytic.ActiveAntipinningRate
import LambertDigits.NumberFields.Galois.ResonanceKernelBound

/-!
# The printed arithmetic rate for an actual finite read field
-/

noncomputable section
open Filter LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.NumberFields.Galois

/-- Paper: eq:arith-antipin (Equation B.40), the original incidence
normalization dominates the central-cell normalization. -/
theorem arithmeticCentralCountLeIncidence (C : ℕ) (Y η : ℝ) :
    LambertDigits.Additive.Model.TameParameters.J C Y η ≤ LambertDigits.Additive.Model.TameParameters.I C Y η := by
  unfold LambertDigits.Additive.Model.TameParameters.J LambertDigits.Additive.Model.TameParameters.I
    LambertDigits.Additive.Model.TameParameters.LPrime
  exact Nat.mul_le_mul_left _ (by omega)

/-- Paper: eq:arith-antipin (Equation B.40), both inequalities of the
display, for the actual finite read field with its unchanged reference
mass, original I, and literal attained maximum atom. The scale is real. -/
theorem activeArithmeticAntipinningBounds {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (C : ℕ) {η : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (S : Type) [Fintype S] (J k : ℕ) (F : ReadField S J k)
        (degree : ℕ) (multiplicity : S → Fin k → ℕ),
      Geometry F (LambertDigits.Additive.Model.TameParameters.I C Y η) degree (mStar Y) multiplicity →
      (∀ s i a, F.referenceHitMass s i a ≤
        poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y)) →
      F.Kbar ≤ 2 * LambertDigits.Additive.Model.TameModel.k C Y * divisorDensity (D Y) *
        Real.log (w Y + 1) →
      (LambertDigits.Probability.Coupling.toCore F).S2 / (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
        Real.sqrt (poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y)) +
          3 * m1 Y * F.Kbar / ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) *
            Real.log (1 / poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y))) ∧
      Real.sqrt (poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y)) +
          3 * m1 Y * F.Kbar / ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) *
            Real.log (1 / poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y))) ≤
        B * arithmeticAntipinningRate Y := by
  obtain ⟨A, hA, hnorm⟩ := PartiallyActiveField.kernel_bounds_eventually d C η hη hηhalf
  obtain ⟨B, hB, hrate⟩ := activeAntipinningMajorantBound d.factors.κ₀_pos
    d.factors.active_mertens hA.le hη
  refine ⟨B, hB, ?_⟩
  filter_upwards [hnorm, hrate,
    LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    nu_tendsto.eventually_ge_atTop 16,
    (ActiveSourceModel.mean_tendsto d.factors.κ₀_pos
      d.factors.active_mertens).eventually_ge_atTop 2,
    (ActiveSourceModel.eta_tendsto d.factors.κ₀_pos d.factors.active_mertens).eventually
      (ge_mem_nhds (Real.exp_pos (-6)))] with Y hnormY hrateY hx hν hμ hcap
  intro S inst J k F degree multiplicity hgeometry hatom hbudget
  have hJ : 0 < LambertDigits.Additive.Model.TameParameters.J C Y η :=
    LambertDigits.Additive.Model.TameParameters.J_pos C Y hη (by linarith) hx
  have hJI := arithmeticCentralCountLeIncidence C Y η
  have hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η := hJ.trans_le hJI
  have hmax := poissonMaximumAtomPos (by linarith : 0 ≤ ActiveSourceModel.mean d.factors.P₀ Y)
  have hmaxcap : poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y) ≤
      ActiveSourceModel.eta d.factors.P₀ Y := poissonMaximumAtomLePracticalCap hμ
  have hcap1 : ActiveSourceModel.eta d.factors.P₀ Y < 1 :=
    hcap.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hnormalized := (hnormY S J k F hbudget).1
  constructor
  · exact arithmeticFiniteAntipinning F hgeometry hI hmax (hmaxcap.trans hcap)
      hatom (Nat.floor_le hm1)
  · have hb := arithmeticMajorantLeBudget
      (I := (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) hmax hmaxcap hcap1 hm1 F.Kbar_nonneg
      (by exact_mod_cast hJ) (by exact_mod_cast hJI) hnormalized
    apply hb.trans
    apply le_trans _ hrateY
    linarith [Real.sqrt_nonneg (ActiveSourceModel.eta d.factors.P₀ Y)]

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.arithmeticCentralCountLeIncidence
#print axioms LambertDigits.Foundations.Analytic.activeArithmeticAntipinningBounds
