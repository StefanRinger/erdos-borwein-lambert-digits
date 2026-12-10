import LambertDigits.NumberFields.Binary.Distance.ASFromDistance
import LambertDigits.NumberFields.Binary.Distance.CaseIV
import LambertDigits.NumberFields.Binary.Distance.FieldBounds
import LambertDigits.NumberFields.Binary.FieldTests
import LambertDigits.NumberFields.Binary.Law.OriginalMarkCorrelations

/-! # Closed correlations in the fourth arithmetic case

In case IV, all finite exceptions are absorbed before
choosing the character modulus, frequency or source progression.
-/
noncomputable section
open Filter
open scoped Classical Topology NumberField
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- The actual field phase tests inherit the closed AS estimate. -/
theorem field_caseIV_phases_exponential (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K) (hIV : (fieldBinaryAction K h).CaseIV) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ X : ℝ in atTop,
      ∀ R : ℕ, ∀ χ ψ : DirichletCharacter ℂ (2 ^ R), ∀ θ₁ θ₂ : ℝ,
      LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ))
        (((fieldBinaryAction K h).gcd : ℝ) * θ₁) →
      ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
        (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) → h₁ ≠ h₂ →
        |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) →
        |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) →
        ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
          ‖LambertDigits.Collision.normalizedCorrelation ((fieldData K h).phasesTest χ θ₁)
              ((fieldData K h).phasesTest ψ θ₂) ℓ r h₁ h₂ u‖ ≤
            C * Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda X))) := by
  obtain ⟨c, hc, hdist⟩ := field_caseIV_distance K h hdegree hIV
  have hgcd := (fieldBinaryAction K h).caseIV_gcd_one hIV
  obtain ⟨C, a, hC, ha, hAS⟩ :=
    Distance.exponential_correlation_of_uniform_distance (fieldExponentPrimeData K h)
      (k := (fieldBinaryAction K h).gcd) c hc (fun A => by
        filter_upwards [hdist A] with X hX
        intro g θ hg hp hgap
        exact hX g θ hg hp (by simpa only [hgcd, Nat.cast_one, one_mul] using hgap))
  refine ⟨C, a, hC, ha, ?_⟩
  filter_upwards [hAS 1, LambertDigits.Collision.lambda_tendsto.eventually_ge_atTop
    (((LambertDigits.Applications.Classical.idealRamifiedPrimes K).sup id : ℕ) : ℝ)] with X hX hram
  intro R χ ψ θ₁ θ₂ hgap r h₁ h₂ ℓ hℓ hℓup hneq hh₁ hh₂ u hu huX
  exact hX _ _ θ₁ (field_phases_one_bounded K h χ θ₁)
    (field_phases_one_bounded K h ψ θ₂)
    (field_phases_primeValues K h χ 1 X θ₁ (by simpa only [Real.rpow_one] using hram))
    hgap r h₁ h₂ ℓ hℓ hℓup hneq hh₁ hh₂ u hu huX

/-- Character orthogonality restores both original unit classes with
absolute coefficient mass exactly one. -/
theorem field_caseIV_marked_exponential (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K) (hIV : (fieldBinaryAction K h).CaseIV) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ X : ℝ in atTop,
      ∀ R : ℕ, ∀ v₁ v₂ : (ZMod (2 ^ R))ˣ, ∀ θ₁ θ₂ : ℝ,
      LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ))
        (((fieldBinaryAction K h).gcd : ℝ) * θ₁) →
      ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
        (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) → h₁ ≠ h₂ →
        |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) →
        |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) →
        ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
          ‖LambertDigits.Collision.normalizedCorrelation
              (Law.originalMarkTest (fieldData K h) v₁ θ₁)
              (Law.originalMarkTest (fieldData K h) v₂ θ₂) ℓ r h₁ h₂ u‖ ≤
            C * Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda X))) := by
  obtain ⟨C, a, hC, ha, hbound⟩ := field_caseIV_phases_exponential K h hdegree hIV
  refine ⟨C, a, hC, ha, ?_⟩
  filter_upwards [hbound] with X hX
  intro R v₁ v₂ θ₁ θ₂ hgap r h₁ h₂ ℓ hℓ hℓup hneq hh₁ hh₂ u hu huX
  apply Law.originalMarkCorrelationPointwiseLe
    (fieldData K h) v₁ v₂ θ₁ θ₂ ℓ r h₁ h₂ u _
  intro χ ψ
  exact hX R χ ψ θ₁ θ₂ hgap r h₁ h₂ ℓ hℓ hℓup hneq hh₁ hh₂ u hu huX

#print axioms field_caseIV_phases_exponential
#print axioms field_caseIV_marked_exponential
end LambertDigits.NumberFields.Binary
