import LambertDigits.NumberFields.Binary.Law.CaseIINatural
import LambertDigits.NumberFields.Binary.Law.FieldNatural
import LambertDigits.NumberFields.Binary.Law.FieldIVNatural
import LambertDigits.NumberFields.Binary.GaloisCompatibility
import LambertDigits.NumberFields.Ideals.Endpoints

/-! # The complete binary classification for every number field

The four genuine root-action cases close the non-Galois branch. The
Galois branch uses its previously proved classification. Together with
the actual positive-density normality theorem this gives the exact
criterion, including binary base two.
-/
noncomputable section
open scoped Classical NumberField
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- A degree-one number field is the base field up to algebraic
isomorphism, so every non-Galois number field has degree at least two. -/
theorem degree_ge_two_of_not_galois (hNG : ¬ IsGalois ℚ K) :
    2 ≤ Module.finrank ℚ K := by
  by_contra hn
  have hp := Module.finrank_pos (R := ℚ) (M := K)
  have hone : Module.finrank ℚ K = 1 := by omega
  have hbij : Function.Bijective (algebraMap ℚ K) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hone
  let e : ℚ ≃ₐ[ℚ] K := AlgEquiv.ofBijective (Algebra.ofId ℚ K) hbij
  exact hNG (IsGalois.of_algEquiv e)

/-- the four corrected cases prove nonnormality
for every non-Galois number field with only binary-power root values.
-/
theorem idealLambert_notNormal_nonGalois (hNG : ¬ IsGalois ℚ K)
    (h : HasBinaryValues K) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) := by
  have hd := degree_ge_two_of_not_galois K hNG
  rcases (fieldBinaryAction K h).cases_exhaustive with hI | hII | hIII | hIV
  · exact idealLambert_notNormal_unbalanced K h hd hI.2
  · exact idealLambert_notNormal_caseII K h hd hII
  · exact idealLambert_notNormal_unbalanced K h hd hIII.2
  · exact idealLambert_notNormal_caseIV K h hd hIV

/-- The proved non-Galois theorem and the existing Galois theorem
together cover every number field with binary-power root values. -/
theorem idealLambert_notNormal_of_binary_values (h : HasBinaryValues K) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) := by
  by_cases hG : IsGalois ℚ K
  · letI : IsGalois ℚ K := hG
    exact idealLambert_notNormal_galois K h
  · exact idealLambert_notNormal_nonGalois K hG h

/-- binary normality is equivalent to an actual
occurring root value that is not a power of two.
-/
theorem idealLambert_binary_normal_iff_not_power :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) ↔
      ∃ v ∈ LambertDigits.NumberFields.Ideals.valueSet K, ¬∃ e : ℕ, v = 2 ^ e := by
  constructor
  · intro hn
    by_contra hnone
    have hbinary : HasBinaryValues K := by
      intro v hv
      by_contra hpow
      exact hnone ⟨v, hv, hpow⟩
    exact idealLambert_notNormal_of_binary_values K hbinary hn
  · rintro ⟨v, hv, hpow⟩
    exact LambertDigits.NumberFields.Ideals.idealLambert_binary_normal_of_not_power K hv hpow

/-- the binary criterion is the same literal
multiplicative-independence criterion as in every larger integer base.
-/
theorem idealLambert_binary_normal_iff_independent :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) ↔
      ∃ v ∈ LambertDigits.NumberFields.Ideals.valueSet K,
        LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent v 2 := by
  rw [idealLambert_binary_normal_iff_not_power]
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, hv, (LambertDigits.MultiValue.Model.independent_two_iff_not_power
      (LambertDigits.NumberFields.Ideals.valueSet_bounds K hv).1).mpr hp⟩
  · rintro ⟨v, hv, hi⟩
    exact ⟨v, hv, (LambertDigits.MultiValue.Model.independent_two_iff_not_power
      (LambertDigits.NumberFields.Ideals.valueSet_bounds K hv).1).mp hi⟩

/-- the complete normality classification in
every integer base, with no Galois restriction or density premise.
-/
theorem idealLambert_normal_iff_independent_all_bases (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) ↔
      ∃ v ∈ LambertDigits.NumberFields.Ideals.valueSet K,
        LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent v B := by
  by_cases htwo : B = 2
  · subst B
    simpa only [Nat.cast_ofNat] using idealLambert_binary_normal_iff_independent K
  · exact LambertDigits.NumberFields.Ideals.idealLambert_normal_iff_independent K B (by omega)

#print axioms idealLambert_notNormal_nonGalois
#print axioms idealLambert_notNormal_of_binary_values
#print axioms idealLambert_binary_normal_iff_not_power
#print axioms idealLambert_binary_normal_iff_independent
#print axioms idealLambert_normal_iff_independent_all_bases
end LambertDigits.NumberFields.Binary
