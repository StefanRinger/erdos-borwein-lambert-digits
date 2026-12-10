import LambertDigits.NumberFields.Binary.TwistedIdeals.IdealCoordinates
import LambertDigits.NumberFields.Binary.TwistedIdeals.SignedNorm
import LambertDigits.NumberFields.Binary.TwistedIdeals.DimensionAdapters

/-! # The uniform periodic estimate for each actual integral-ideal sign sector -/
noncomputable section
open Set Finset NumberField NumberField.mixedEmbedding Module MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical NNReal Pointwise nonZeroDivisors
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]
variable (J : (Ideal (𝓞 K))⁰)

/-- The actual sector in the real coordinates of the given integral ideal. -/
def idealSectorRegion (s : ConeSigns K) : Set (Fin (finrank ℚ K) → ℝ) :=
  idealRealCoordinates K J ⁻¹' coneSector K s

theorem idealSectorRegion_bounded (s : ConeSigns K) : Bornology.IsBounded (idealSectorRegion K J s) :=
  (idealRealCoordinates K J).antilipschitz.isBounded_preimage
    ((isBounded_normLeOne K).subset inter_subset_left)

theorem idealSectorRegion_measurable (s : ConeSigns K) : MeasurableSet (idealSectorRegion K J s) :=
  (measurableSet_coneSector K s).preimage (idealRealCoordinates K J).continuous.measurable

/-- The literal periodic norm weight, with the actual sign correction of the sector. -/
def idealSectorWeight (s : ConeSigns K) (q : ℕ) (χ : ZMod q → ℝ)
    (x : Fin (finrank ℚ K) → ℤ) : ℝ :=
  χ ((coneNormSign K s : ZMod q) *
    ((Algebra.norm ℤ (idealIntegerMap K J x) / (Ideal.absNorm (J : Ideal (𝓞 K)) : ℤ) : ℤ) : ZMod q))

/-- The period is the true conductor parameter times the fixed ideal norm. -/
theorem idealSectorWeight_periodic (s : ConeSigns K) (q : ℕ) (χ : ZMod q → ℝ) :
    ∀ z r, idealSectorWeight K J s q χ (cellPoint (q * Ideal.absNorm (J : Ideal (𝓞 K))) z r) =
      idealSectorWeight K J s q χ (fun i => (r i).val) := by
  exact norm_quotient_weight_periodic K (idealIntegerMap K J) q (Ideal.absNorm (J : Ideal (𝓞 K)))
    (Ideal.absNorm_ne_zero_of_nonZeroDivisors J) (idealIntegerMap_norm_dvd K J)
    (fun z => χ ((coneNormSign K s : ZMod q) * z))

/-- The exact sector coefficient of the possible volume main term. -/
def idealSectorMainCoefficient (s : ConeSigns K) (q : ℕ) (χ : ZMod q → ℝ) : ℝ :=
  residueMean (q * Ideal.absNorm (J : Ideal (𝓞 K))) (idealSectorWeight K J s q χ) *
    volume.real (idealSectorRegion K J s)

/-- The actual finite weighted sum in a dilated ideal sector. -/
def idealSectorSum (s : ConeSigns K) (q : ℕ) (χ : ZMod q → ℝ) (R : ℝ) : ℝ :=
  scaledIntegerSum (idealSectorRegion K J s) (idealSectorRegion_bounded K J s) R
    (idealSectorWeight K J s q χ)

/-- The true ideal-sector sum has the uniform period-dependent error from section 3.
The constant depends only on the fixed ideal and its real sign sector. -/
theorem idealSectorSum_with_main_term (s : ConeSigns K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 0 < q → ∀ χ : ZMod q → ℝ,
      (∀ z, |χ z| ≤ 1) → ∀ R : ℝ, 0 < R →
      |idealSectorSum K J s q χ R - idealSectorMainCoefficient K J s q χ * R ^ finrank ℚ K| ≤
        C * ((q : ℝ) ^ finrank ℚ K + q * R ^ (finrank ℚ K - 1)) := by
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have hb := linear_preimage_boundary_of_pos hd (idealRealCoordinates K J) (coneSector K s)
    (coneSector_has_lipschitz_boundary K s)
  obtain ⟨C, hC, h⟩ := scaledIntegerSum_with_main_term_of_pos hd
    (idealSectorRegion K J s) (idealSectorRegion_measurable K J s) (idealSectorRegion_bounded K J s) hb
  let b := Ideal.absNorm (J : Ideal (𝓞 K))
  refine ⟨C * ((b : ℝ) ^ finrank ℚ K + b), by positivity, ?_⟩
  intro q hq χ hχ R hR
  have hbpos : 0 < b := Ideal.absNorm_pos_of_nonZeroDivisors J
  have he := h (q * b) (Nat.mul_pos hq hbpos) R hR (idealSectorWeight K J s q χ)
    (fun x => hχ _) (idealSectorWeight_periodic K J s q χ)
  change |idealSectorSum K J s q χ R - idealSectorMainCoefficient K J s q χ * R ^ finrank ℚ K| ≤
    C * (((q * b : ℕ) : ℝ) ^ finrank ℚ K + (q * b : ℕ) * R ^ (finrank ℚ K - 1)) at he
  refine he.trans ?_
  push_cast
  rw [mul_pow]
  have hqpow : 0 ≤ (q : ℝ) ^ finrank ℚ K := by positivity
  have hbpow : 0 ≤ (b : ℝ) ^ finrank ℚ K := by positivity
  have hRpow : 0 ≤ R ^ (finrank ℚ K - 1) := by positivity
  nlinarith [mul_nonneg hqpow (show (0 : ℝ) ≤ b by positivity),
    mul_nonneg hbpow (mul_nonneg (show (0 : ℝ) ≤ q by positivity) hRpow)]

end LambertDigits.NumberFields.Binary.TwistedIdeals
