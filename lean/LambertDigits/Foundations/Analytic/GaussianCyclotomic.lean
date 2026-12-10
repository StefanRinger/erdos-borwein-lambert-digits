import LambertDigits.Applications.Classical.CyclotomicField
import LambertDigits.Applications.Classical.GaussLattice
import LambertDigits.Applications.Natural.DivisorCoefficients
import LambertDigits.Distribution.PisotApplications

/-! Gaussian lattice and prime cyclotomic series. -/
noncomputable section
open LambertDigits.Applications.Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: cor:gaussian (Corollary 9.15), the exact positive-prime-power
exception for a Galois field with odd prime degree plus one.
-/
theorem primeDegreeIntegerClassification
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdegree : Module.finrank ℚ K + 1 = p) (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (idealLambertValue K (B : ℝ)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = p ^ r := by
  have hex : ¬ (B = 2 ∧ ∃ s : ℕ, 2 ≤ s ∧ Module.finrank ℚ K + 1 = 2 ^ s) := by
    rintro ⟨_, s, hs, heq⟩
    exact oddPrime_not_two_power hp hp2 ⟨s, by omega, by simpa only [hdegree] using heq⟩
  rw [LambertDigits.Distribution.galoisIntegerClassificationExceptHigherBinaryResonance K B hB hex,
    hdegree]
  simpa only [pow_one] using
    LambertDigits.Binary.independent_power_iff_not_power (c := p) (t := 1) (B := B)
      hp.two_le (by decide) hB (LambertDigits.Applications.Classical.prime_isPrimitiveBase hp)

/-- Paper: cor:gaussian (Corollary 9.15), the literal lattice series
uses the factor 1/4 and omits the zero vector in gaussianLatticeValue.
-/
theorem gaussianIntegerClassification (B : ℕ) (hB : 2 ≤ B) :
    idealLambertValue GaussianNumberField (B : ℝ) = gaussianLatticeValue (B : ℝ) ∧
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (gaussianLatticeValue (B : ℝ)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 3 ^ r) := by
  have hB' : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have heq := idealLambertValue_gaussian_eq_lattice hB'
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact primeDegreeIntegerClassification GaussianNumberField
    Nat.prime_three (by decide) gaussianNumberField_degree_add_one B hB

/-- Paper: cor:gaussian (Corollary 9.15), every odd prime conductor,
with the actual cyclotomic field and its proved degree.
-/
theorem cyclotomicIntegerClassification (ℓ : ℕ) (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (idealLambertValue (PrimeCyclotomicNumberField ℓ) (B : ℝ)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = ℓ ^ r :=
  primeDegreeIntegerClassification (PrimeCyclotomicNumberField ℓ) hℓ hodd
    (primeCyclotomicNumberField_degree_add_one hℓ) B hB

/-- Paper: cor:gaussian (Corollary 9.15), every noninteger Pisot base,
both the lattice series and the identified Gaussian ideal series.
-/
theorem gaussianPisotNormal (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hnotint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    idealLambertValue GaussianNumberField β = gaussianLatticeValue β ∧
    LambertDigits.Pisot.Geometry.IsBetaNormal β (gaussianLatticeValue β) ∧
    LambertDigits.Pisot.Geometry.IsBetaNormal β (idealLambertValue GaussianNumberField β) := by
  have heq := idealLambertValue_gaussian_eq_lattice hβ.1
  have hn := LambertDigits.Distribution.galoisPisotNormal GaussianNumberField β hβ hnotint
  exact ⟨heq, heq ▸ hn, hn⟩

/-- Paper: cor:gaussian (Corollary 9.15), the ideal series in every
odd prime cyclotomic field is normal in every noninteger Pisot base.
-/
theorem cyclotomicPisotNormal (ℓ : ℕ) (_hℓ : ℓ.Prime) (_hodd : ℓ ≠ 2)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hnotint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (idealLambertValue (PrimeCyclotomicNumberField ℓ) β) :=
  LambertDigits.Distribution.galoisPisotNormal (PrimeCyclotomicNumberField ℓ) β hβ hnotint

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.primeDegreeIntegerClassification
#print axioms LambertDigits.Foundations.Analytic.gaussianIntegerClassification
#print axioms LambertDigits.Foundations.Analytic.cyclotomicIntegerClassification
#print axioms LambertDigits.Foundations.Analytic.gaussianPisotNormal
#print axioms LambertDigits.Foundations.Analytic.cyclotomicPisotNormal
