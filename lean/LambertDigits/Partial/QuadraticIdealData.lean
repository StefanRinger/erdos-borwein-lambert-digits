import LambertDigits.Partial.GaloisPrimeData

/-! # Ternary original data for an arbitrary quadratic number field

The Galois instance is derived from the field degree. It is not an extra
hypothesis of the actual quadratic ideal-Lambert data.
-/

noncomputable section
open scoped NumberField
universe u
namespace LambertDigits.Partial

variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-ternary (Corollary G.6), every actual
quadratic number field has ternary pure partially active data; its Galois
property is inferred from degree two.
-/
def quadraticIdealData (hdegree : Module.finrank ℚ K = 2) : LambertDigits.NumberFields.Galois.PartiallyActiveData 3 1 :=
  letI : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hdegree }
  galoisPrimeData K 3 1 (by decide) (by decide) (by simp [hdegree])

/-- Paper: cor:galois-ternary (Corollary G.6), the actual quadratic
active density is exactly one half.
-/
theorem quadraticIdealDataDensity (hdegree : Module.finrank ℚ K = 2) :
    (quadraticIdealData K hdegree).factors.κ₀ = 1 / 2 := by
  simp [quadraticIdealData, galoisPrimeDataActiveDensity, hdegree]

/-- Paper: cor:galois-ternary (Corollary G.6), the active primes
are the actual completely split rational primes of K.
-/
theorem quadraticIdealDataActiveSet (hdegree : Module.finrank ℚ K = 2) :
    (quadraticIdealData K hdegree).factors.P₀ =
      LambertDigits.Applications.Classical.idealCompletelySplitPrimes K := rfl

/-- Paper: cor:galois-ternary (Corollary G.6), the exceptional
primes are exactly the actual discriminant prime support.
-/
theorem quadraticIdealDataExceptionalSet (hdegree : Module.finrank ℚ K = 2) :
    (quadraticIdealData K hdegree).factors.S₀ =
      LambertDigits.Applications.Classical.idealRamifiedPrimes K := rfl

/-- Paper: cor:galois-ternary (Corollary G.6), the ternary data
represent the original ideal Lambert series in every integer base B>=2.
-/
theorem quadraticIdealDataSeries (hdegree : Module.finrank ℚ K = 2)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B (quadraticIdealData K hdegree).factors.coeff =
      LambertDigits.Applications.Classical.idealLambertValue K (B : ℝ) := by
  letI : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hdegree }
  unfold quadraticIdealData
  exact galoisPrimeDataSeries K 3 1 (by decide) (by decide) (by simp [hdegree]) B hB

/-- Paper: cor:galois-ternary (Corollary G.6), the original
exponent is v_3 of the literal ideal-divisor coefficient.
-/
theorem quadraticIdealDataExponent (hdegree : Module.finrank ℚ K = 2)
    {n : ℕ} (hn : 0 < n) :
    (quadraticIdealData K hdegree).exponent n =
      (LambertDigits.Applications.Classical.idealDivisorCount K n).factorization 3 := by
  letI : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hdegree }
  unfold quadraticIdealData
  exact galoisPrimeDataExponent K 3 1 (by decide) (by decide) (by simp [hdegree]) hn

/-- Paper: cor:galois-ternary (Corollary G.6), the original unit
mark is the literal coefficient after removing its full power of three.
-/
theorem quadraticIdealDataUnitMark (hdegree : Module.finrank ℚ K = 2)
    {n : ℕ} (hn : 0 < n) :
    (quadraticIdealData K hdegree).unitMark n =
      (ordCompl[3] (LambertDigits.Applications.Classical.idealDivisorCount K n) : ℤ) := by
  letI : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hdegree }
  unfold quadraticIdealData
  exact galoisPrimeDataUnitMark K 3 1 (by decide) (by decide) (by simp [hdegree]) hn

end LambertDigits.Partial
