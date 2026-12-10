import LambertDigits.Probability.MixedExpectation
import LambertDigits.Probability.InitialWindowMeasurable
import LambertDigits.Probability.WindowCharBounds

/-!
# The actual window-count measure over an arbitrary measurable initial space

The atom weights are first obtained from the original fiber experiment
and then integrated against the initial law. No discretization of Ω is needed.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical ENNReal NNReal
open MeasureTheory Finset WithLp
namespace LambertDigits.Probability
namespace MeasurableReadField

variable {Ω : Type*} [MeasurableSpace Ω] {J k r : ℕ} {κ bw : ℝ}
  (F : MeasurableReadField Ω J k) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (W : MeasurableWindowScheme F r κ bw)

/-- The original window-path atoms depend measurably on the initial fiber. -/
theorem window_law_atom_measurable (hJ : 0 < J) (hκ : 0 < κ)
    (u : windowSpace Unit r J k) :
    Measurable (fun s => ((F.field s).windowLaw (W.schema s) hJ hκ).mass u) := by
  rcases u with ⟨⟨⟩, w, x⟩
  change Measurable (fun s => if w ∈ (W.schema s).window () then
    ((F.field s).π () / (((W.schema s).window ()).card : ℝ)) * (F.field s).P () x else 0)
  simp only [F.unit_π]
  exact Measurable.ite (W.memberMeasurable w)
    ((measurable_const.div (measurable_finset_cardinality
      (fun s => (W.schema s).window ()) W.memberMeasurable)).mul (F.pMeasurable x))
    measurable_const

/-- The joint law of window and path after integration over the initial fiber. -/
def windowMixedLaw (hJ : 0 < J) (hκ : 0 < κ) :
    Law (windowSpace Unit r J k) :=
  mixedLaw μ (fun s => (F.field s).windowLaw (W.schema s) hJ hκ)
    (F.window_law_atom_measurable W hJ hκ)

/-- The actual count vector as the image of the mixed original law. -/
def windowCountingMass (hJ : 0 < J) (hκ : 0 < κ) :
    Measure (EuclideanSpace ℝ (Fin r)) := by
  letI : MeasurableSpace (windowSpace Unit r J k) := ⊤
  exact (massOfLaw (F.windowMixedLaw μ W hJ hκ)).map windowCountVector

instance windowCountingMassProbability (hJ : 0 < J) (hκ : 0 < κ) :
    IsProbabilityMeasure (F.windowCountingMass μ W hJ hκ) := by
  letI : MeasurableSpace (windowSpace Unit r J k) := ⊤
  change IsProbabilityMeasure
    ((massOfLaw (F.windowMixedLaw μ W hJ hκ)).map windowCountVector)
  exact (Measure.isProbabilityMeasure_map_iff .of_discrete).mpr inferInstance

/-- Integrability of the actual complex fiber characteristic function. -/
theorem window_mixed_char_integrable (hJ : 0 < J) (hκ : 0 < κ)
    (theta : Fin r → ℝ) :
    Integrable (fun s => (F.field s).windowMixedChar (W.schema s) theta) μ :=
  fiber_expectation_c_integrable μ
    (fun s => (F.field s).windowLaw (W.schema s) hJ hκ)
    (F.window_law_atom_measurable W hJ hκ) (fun u =>
      Complex.exp (Complex.I * ∑ j, (theta j : ℂ) * (N u.2.2 (u.2.1 j) : ℂ)))

/-- The exact characteristic-function mixture over the original initial law. -/
theorem window_counting_mass_char_fun (hJ : 0 < J) (hκ : 0 < κ)
    (theta : EuclideanSpace ℝ (Fin r)) :
    charFun (F.windowCountingMass μ W hJ hκ) theta =
      ∫ s, (F.field s).windowMixedChar (W.schema s) (fun j => theta j) ∂μ := by
  letI : MeasurableSpace (windowSpace Unit r J k) := ⊤
  rw [charFun_apply]
  change (∫ v, Complex.exp ((inner ℝ v theta : ℝ) * Complex.I)
    ∂(massOfLaw (F.windowMixedLaw μ W hJ hκ)).map windowCountVector) = _
  rw [integral_map .of_discrete (by fun_prop), integral_c_mass_of_law]
  have he (u : windowSpace Unit r J k) :
      Complex.exp ((inner ℝ (windowCountVector u) theta : ℝ) * Complex.I) =
        Complex.exp (Complex.I * ∑ j, (theta j : ℂ) * (N u.2.2 (u.2.1 j) : ℂ)) := by
    congr 1
    simp [PiLp.inner_apply, RCLike.inner_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, mul_comm]
  simp_rw [he]
  exact mixed_law_expectation_c μ
    (fun s => (F.field s).windowLaw (W.schema s) hJ hκ)
    (F.window_law_atom_measurable W hJ hκ) _

/-- First control the absolute fiber error, then integrate over Ω. -/
theorem window_counting_mass_poisson_error_le (hJ : 0 < J) (hκ : 0 < κ)
    (hbw : 0 ≤ bw) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) {L : ℝ} (hL : 0 ≤ L)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (v : Fin r → ℝ≥0)
    (hfix : ∀ s w, w ∈ (W.schema s).window () → ∀ j, lam s (w j) = (v j : ℝ))
    (theta : EuclideanSpace ℝ (Fin r)) :
    ‖charFun (F.windowCountingMass μ W hJ hκ) theta -
        charFun (poissonVectorMass v) theta‖ ≤
      F.windowErrorMean μ W lam (fun j => theta j) := by
  rw [F.window_counting_mass_char_fun μ W hJ hκ]
  have hchar := F.window_mixed_char_integrable μ W hJ hκ (fun j => theta j)
  have he : (∫ s, (F.field s).windowMixedChar (W.schema s) (fun j => theta j) ∂μ) -
      charFun (poissonVectorMass v) theta =
      ∫ s, (F.field s).windowMixedChar (W.schema s) (fun j => theta j) -
        charFun (poissonVectorMass v) theta ∂μ := by
    rw [integral_sub hchar (integrable_const _)]
    simp
  rw [he]
  apply norm_integral_le_of_norm_le
    (F.window_error_integrable μ hJ W hκ hbw lam hlam hL hlam0 hlamL _)
  apply Filter.Eventually.of_forall
  intro s
  rw [← (F.field s).window_counting_mass_char_fun (W.schema s) hJ hκ]
  exact (F.field s).window_counting_mass_poisson_error_le (W.schema s) hJ hκ
    (fun _ => lam s) v (fun _ w hw => hfix s w hw) theta

#print axioms window_law_atom_measurable
#print axioms windowCountingMassProbability
#print axioms window_counting_mass_char_fun
#print axioms window_counting_mass_poisson_error_le
end MeasurableReadField
end LambertDigits.Probability
