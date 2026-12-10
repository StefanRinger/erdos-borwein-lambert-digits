import LambertDigits.NumberFields.Binary.Distance.PrimeDistance
import LambertDigits.NumberFields.Binary.Distance.CaseIV

/-! # The binary field distance with all finite interfaces discharged -/
noncomputable section
open Filter LambertDigits.NumberFields.Binary LambertDigits.NumberFields.Ideals
open scoped Classical Topology
namespace LambertDigits.NumberFields.Words
variable (K : Type*) [Field K] [NumberField K]

/-- `prop:fields-distance`: the closed fourth case bounds the actual infimum. -/
theorem field_caseIV_infimum (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K) (hIV : (fieldBinaryAction K h).CaseIV) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ,
      ∀ᶠ X : ℝ in atTop, ∀ (f : ℕ → ℂ) (θ : ℝ),
        (∀ n : ℕ, ‖f n‖ ≤ 1) → (fieldExponentPrimeData K h).PrimeValues A X f θ →
        LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) θ →
        c * Real.sqrt (LambertDigits.Collision.lambda X) ≤
          LambertDigits.PrimeInputs.M f (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ)) := by
  obtain ⟨c, hc, hbound⟩ := field_caseIV_distance K h hdegree hIV
  refine ⟨c, hc, fun A => ?_⟩
  filter_upwards [hbound A, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hX hlog
  intro f θ hf hp hgap
  apply LambertDigits.PrimeInputs.le_M (sq_nonneg X)
    (Real.one_le_rpow hlog (by norm_num : (0 : ℝ) ≤ 1 / 125))
  intro q hq hqQ χ t ht
  rw [← LambertDigits.Correlation.Natural.dist_q_eq_distance_square]
  exact hX f θ hf hp hgap q hq hqQ χ t ht

/-- `prop:fields-distance`: the actual resonance lattice and a uniform
positive lower bound, with no supplied phase bounds or twist estimates. -/
theorem binary_field_distance_complete (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K) :
    ∃ k : ℕ, 0 < k ∧
      (∀ θ : ℝ, (fieldBinaryAction K h).IsResonant θ ↔
        ∃ z : ℤ, (k : ℝ) * θ = z) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ,
        ∀ᶠ X : ℝ in atTop, ∀ (f : ℕ → ℂ) (θ : ℝ),
          (∀ n : ℕ, ‖f n‖ ≤ 1) → (fieldExponentPrimeData K h).PrimeValues A X f θ →
          LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ))
            ((k : ℝ) * θ) →
          c * Real.sqrt (LambertDigits.Collision.lambda X) ≤
            LambertDigits.PrimeInputs.M f (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ)) := by
  have hX : 2 ≤ Fintype.card (FieldRoots K) := by
    simpa only [fieldRoots_fintypeCard] using hdegree
  have hunbalanced (hp : (fieldBinaryAction K h).parityMean ≠ 0) :
      ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ,
        ∀ᶠ X : ℝ in atTop, ∀ (f : ℕ → ℂ) (θ : ℝ),
          (∀ n : ℕ, ‖f n‖ ≤ 1) → (fieldExponentPrimeData K h).PrimeValues A X f θ →
          LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ))
            (((fieldBinaryAction K h).gcd : ℝ) * θ) →
          c * Real.sqrt (LambertDigits.Collision.lambda X) ≤
            LambertDigits.PrimeInputs.M f (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ)) := by
    let b := fieldUnbalancedBounds K h hdegree hp
    exact ⟨b.distanceConstant, b.distanceConstant_pos, b.distance_infimum_eventually⟩
  rcases (fieldBinaryAction K h).cases_exhaustive with hI | hII | hIII | hIV
  · exact ⟨(fieldBinaryAction K h).gcd, (fieldBinaryAction K h).gcd_pos,
      (fieldBinaryAction K h).isResonant_iff_of_parity_ne_zero hX hI.2,
      hunbalanced hI.2⟩
  · let b := fieldCaseIIBounds K h hdegree hII
    exact ⟨2, by decide, (fieldBinaryAction K h).isResonant_iff_caseII hX hII,
      b.distanceConstant, b.distanceConstant_pos, b.distance_infimum_eventually⟩
  · exact ⟨(fieldBinaryAction K h).gcd, (fieldBinaryAction K h).gcd_pos,
      (fieldBinaryAction K h).isResonant_iff_of_parity_ne_zero hX hIII.2,
      hunbalanced hIII.2⟩
  · refine ⟨1, by decide, ?_, ?_⟩
    · simpa only [Nat.cast_one, one_mul] using
        (fieldBinaryAction K h).isResonant_iff_caseIV hX hIV
    · simpa only [Nat.cast_one, one_mul] using field_caseIV_infimum K h hdegree hIV

#print axioms field_caseIV_infimum
#print axioms binary_field_distance_complete
end LambertDigits.NumberFields.Words
