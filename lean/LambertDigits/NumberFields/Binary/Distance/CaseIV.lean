import LambertDigits.NumberFields.Binary.Distance.ContainedTiny
import LambertDigits.NumberFields.Binary.Distance.UncontainedTiny
import LambertDigits.NumberFields.Binary.Distance.IVMontage
import LambertDigits.NumberFields.Binary.Distance.FieldBounds

/-! # The complete case-IV prime distance for the actual number field

Case IV. Both real-character alternatives are
closed before applying the exhaustive doubled-height montage. The
conclusion is the original uniform square-root distance, with no
hypothesis about a density theorem or a character family.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- The actual case-IV phase tests have the full original uniform distance lower bound. -/
theorem field_caseIV_distance (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K) (hIV : (fieldBinaryAction K h).CaseIV) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ,
      ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
        (∀ n : ℕ, ‖g n‖ ≤ 1) → (fieldExponentPrimeData K h).PrimeValues A X g θ →
        LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) θ →
        LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ)) (LambertDigits.PrimeInputs.modulusBound X)
          (c * Real.sqrt (LambertDigits.Collision.lambda X)) := by
  have hgcd := (fieldBinaryAction K h).caseIV_gcd_one hIV
  obtain ⟨cF, hcF, hF⟩ := (fieldBinaryAction K h).phaseLoss_quadratic
  obtain ⟨cIn, hcIn, hIn⟩ := field_contained_tiny_distance K h hIV.2
  obtain ⟨cOut, hcOut, hOut⟩ := field_uncontained_tiny_distance K h hdegree hIV.1
  refine Distance.distance_eventually_of_real_tiny (fieldExponentPrimeData K h)
    (fieldHalfArcBounds K h hdegree hgcd) cF hcF ?_
    (min cIn cOut) (lt_min hcIn hcOut) ?_
  · intro δ θ hδ hgap
    change cF * δ ^ 2 ≤ (fieldBinaryAction K h).phaseLoss θ
    exact hF δ θ hδ (by simpa only [hgcd, Nat.cast_one, one_mul] using hgap)
  · intro A
    filter_upwards [hIn A, hOut A, LambertDigits.Collision.lambda_tendsto.eventually_ge_atTop 0]
      with X hIn hOut hl
    intro g θ hg hprime hnear q hq hqX χ hχ hnon t ht
    letI : NeZero q := ⟨by omega⟩
    by_cases hemb : Nonempty (quadraticCharacterField q χ →ₐ[ℚ] LambertDigits.NumberFields.Ideals.FieldSplittingField K)
    · exact (mul_le_mul_of_nonneg_right (min_le_left cIn cOut) hl).trans
        (hIn g θ hg hprime hnear q inferInstance hqX χ hχ hnon hemb t ht)
    · exact (mul_le_mul_of_nonneg_right (min_le_right cIn cOut) hl).trans
        (hOut g θ hg hprime hnear q inferInstance hqX χ hχ hnon hemb t ht)

#print axioms field_caseIV_distance
end LambertDigits.NumberFields.Binary
