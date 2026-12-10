import LambertDigits.Probability.WindowShared
import LambertDigits.Probability.MassBridge
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The mixed window-count law as an actual probability measure. -/
noncomputable section
open scoped BigOperators Classical ENNReal
open Finset MeasureTheory WithLp
namespace LambertDigits.Probability

/-- Complex integrals on a finite law are exactly the finite core averages. -/
theorem integral_c_mass_of_law {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Law Ω) (f : Ω → ℂ) :
    (∫ x, f x ∂massOfLaw P) = LambertDigits.Probability.expectationC P.mass f := by
  rw [integral_fintype Integrable.of_finite]
  simp only [LambertDigits.Probability.expectationC, mass_of_law_atom_real, Complex.real_smul]

/-- The actual count vector of the selected ordered window. -/
def windowCountVector {S : Type*} {r J k : ℕ} (u : windowSpace S r J k) :
    EuclideanSpace ℝ (Fin r) := toLp 2 (fun j => N u.2.2 (u.2.1 j))

@[simp] theorem window_count_vector_apply {S : Type*} {r J k : ℕ}
    (u : windowSpace S r J k) (j : Fin r) :
    windowCountVector u j = N u.2.2 (u.2.1 j) := rfl

namespace ReadField
variable {S : Type*} [Fintype S] {J k r : ℕ} {kap bw : ℝ}
  (F : ReadField S J k) (W : WindowScheme F r kap bw)

/-- The image of the normalized original experiment; the discrete source
alphabet needs no measurable structure as an additional input. -/
def windowCountingMass (hJ : 0 < J) (hkap : 0 < kap) :
    Measure (EuclideanSpace ℝ (Fin r)) := by
  letI : MeasurableSpace (windowSpace S r J k) := ⊤
  exact (massOfLaw (F.windowLaw W hJ hkap)).map windowCountVector

instance windowCountingMassProbability (hJ : 0 < J) (hkap : 0 < kap) :
    IsProbabilityMeasure (F.windowCountingMass W hJ hkap) := by
  letI : MeasurableSpace (windowSpace S r J k) := ⊤
  change IsProbabilityMeasure
    ((massOfLaw (F.windowLaw W hJ hkap)).map windowCountVector)
  exact (Measure.isProbabilityMeasure_map_iff .of_discrete).mpr inferInstance

/-- Mathlib's characteristic function is exactly the already controlled
characteristic function of the mixed finite window experiment. -/
theorem window_counting_mass_char_fun (hJ : 0 < J) (hkap : 0 < kap)
    (theta : EuclideanSpace ℝ (Fin r)) :
    charFun (F.windowCountingMass W hJ hkap) theta =
      F.windowMixedChar W (fun j => theta j) := by
  letI : MeasurableSpace (windowSpace S r J k) := ⊤
  rw [charFun_apply]
  change (∫ v, Complex.exp ((inner ℝ v theta : ℝ) * Complex.I)
    ∂(massOfLaw (F.windowLaw W hJ hkap)).map windowCountVector) = _
  rw [integral_map .of_discrete (by fun_prop), integral_c_mass_of_law]
  change LambertDigits.Probability.expectationC (F.windowWeight W)
    (fun u => Complex.exp ((inner ℝ (windowCountVector u) theta : ℝ) * Complex.I)) =
      LambertDigits.Probability.expectationC (F.windowWeight W)
        (fun u => Complex.exp (Complex.I * ∑ j,
          (theta j : ℂ) * (N u.2.2 (u.2.1 j) : ℂ)))
  apply congrArg (LambertDigits.Probability.expectationC (F.windowWeight W))
  funext u
  congr 1
  simp [PiLp.inner_apply, RCLike.inner_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_comm]

#print axioms windowCountingMassProbability
#print axioms window_counting_mass_char_fun
end ReadField
end LambertDigits.Probability
