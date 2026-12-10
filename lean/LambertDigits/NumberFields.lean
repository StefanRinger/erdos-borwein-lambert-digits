import LambertDigits.NumberFields.Ideals.Endpoints
import LambertDigits.NumberFields.Ideals.UnramifiedFrobenius
import LambertDigits.NumberFields.Ideals.IdealMultiValue
import LambertDigits.MultiValue
import LambertDigits.Applications.Classical.IdealsSeries

/-! # Ideal Lambert series of arbitrary number fields
-/

noncomputable section
open Filter
open scoped NumberField Topology
universe u
namespace LambertDigits

/-- the active values `1 + #X^σ`, defined using
the actual splitting-field Galois action on the roots of a generating
polynomial. The inactive derangement value one is omitted.
-/
abbrev numberFieldValues (K : Type u) [Field K] [NumberField K] : Finset ℕ :=
  LambertDigits.NumberFields.Ideals.valueSet K

/-- The actual ideal-divisor
coefficients of every number field belong to the multi-value class;
ramified prime factors retain their true arithmetic values.
-/
theorem number_field_coefficients_multi_value
    (K : Type u) [Field K] [NumberField K] :
    isMultiValueMultiplicative (LambertDigits.NumberFields.Ideals.idealPrimeValue K)
      (LambertDigits.Applications.Classical.idealDivisorCoefficients K) :=
  LambertDigits.NumberFields.Ideals.idealDivisorCoefficients_isMultiValue K

/-- Every unramified rational
prime has the exact fixed-root count of an actual arithmetic Frobenius.
There is no exclusion for the index of a primitive order.
-/
theorem number_field_frobenius_fixed_points
    (K : Type u) [Field K] [NumberField K] (p : Nat.Primes)
    (hdiscr : ¬ ((p : ℕ) : ℤ) ∣ NumberField.discr K) :
    LambertDigits.Applications.Classical.idealNormCount K p =
      LambertDigits.NumberFields.Ideals.rootFixedCount (LambertDigits.NumberFields.Ideals.fieldPolynomial K)
        (LambertDigits.NumberFields.Ideals.fieldFrobenius K p) :=
  LambertDigits.NumberFields.Ideals.idealNormCount_prime_eq_rootFixedCount K p hdiscr

/-- the literal harmonic density of every
unramified ideal-count class is its fixed-point proportion in the
actual splitting-field Galois group.
-/
theorem number_field_prime_value_mertens
    (K : Type u) [Field K] [NumberField K] (b : Fin (Module.finrank ℚ K)) :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens (LambertDigits.NumberFields.Ideals.idealPrimeClass K b)
      (LambertDigits.NumberFields.Ideals.idealClassDensity K b) :=
  LambertDigits.NumberFields.Ideals.idealPrimeClass_mertens K b

/-- Every occurring active root value
has a genuine prime class with positive relative mass.
-/
theorem number_field_value_positive_mass
    (K : Type u) [Field K] [NumberField K] {v : ℕ} (hv : v ∈ numberFieldValues K) :
    ∃ b : Fin (Module.finrank ℚ K), LambertDigits.NumberFields.Ideals.idealPrimeValue K b = v ∧
      (LambertDigits.NumberFields.Ideals.idealMultiValueData K).HasPositiveMassShare b :=
  LambertDigits.NumberFields.Ideals.valueSet_hasPositiveMassShare K hv

/-- in every integer base at least three, the
ideal Lambert value of an arbitrary number field is normal exactly when
one of its active splitting-field root values is independent of the base.
-/
theorem number_field_lambert_normal_iff
    (K : Type u) [Field K] [NumberField K] (B : ℕ) (hB : 3 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) ↔
      ∃ v ∈ numberFieldValues K,
        LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent v B :=
  LambertDigits.NumberFields.Ideals.idealLambert_normal_iff_independent K B hB

/-- the asserted binary direction holds as soon
as an occurring active root value is not a power of two.
-/
theorem number_field_binary_lambert_normal_of_not_power
    (K : Type u) [Field K] [NumberField K] {v : ℕ}
    (hv : v ∈ numberFieldValues K) (hpow : ¬∃ e : ℕ, v = 2 ^ e) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) :=
  LambertDigits.NumberFields.Ideals.idealLambert_binary_normal_of_not_power K hv hpow

/-- on Galois fields the root-value criterion
is exactly the degree-plus-one criterion of `galois_lambert_normal_iff`.
-/
theorem number_field_galois_criterion_agrees
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K] (B : ℕ) :
    (∃ v ∈ numberFieldValues K,
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent v B) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (Module.finrank ℚ K + 1) B :=
  LambertDigits.NumberFields.Ideals.galois_exists_independent_value_iff K B

/-- every number field has a Parry-generic
full greedy ideal Lambert expansion in every Pisot base of degree at
least two. No Galois or density hypothesis is required.
-/
theorem number_field_pisot_lambert_normal
    (K : Type u) [Field K] [NumberField K]
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Applications.Classical.idealLambertValue K β) := by
  rw [LambertDigits.Applications.Classical.idealLambertValue_eq_betaSeries K hβ.1]
  exact multi_value_pisot_series_normal β hβ hq _ _
    (number_field_coefficients_multi_value K)

/-- the actual ideal Lambert value also
has the full Haar-generic companion orbit.
-/
theorem number_field_pisot_lambert_orbit
    (K : Type u) [Field K] [NumberField K]
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Applications.Classical.idealLambertValue K β) (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  rw [LambertDigits.Applications.Classical.idealLambertValue_eq_betaSeries K hβ.1]
  exact multi_value_pisot_torus_uniform β hβ hq _ _
    (number_field_coefficients_multi_value K)

/-- the literal Parry frequency of every
word in the full greedy expansion of the actual ideal Lambert value.
-/
theorem number_field_pisot_lambert_word_frequency
    (K : Type u) [Field K] [NumberField K]
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    (length : ℕ) (word : Fin length → ℕ) :
    Tendsto (LambertDigits.Pisot.Geometry.greedyFrequency β
      (LambertDigits.Pisot.Geometry.normalizedValue β (LambertDigits.Applications.Classical.idealLambertValue K β)) length word) atTop
      (𝓝 ((LambertDigits.Pisot.Geometry.parryMeasure β).real (LambertDigits.Pisot.Geometry.greedyCylinder β length word))) := by
  rw [LambertDigits.Applications.Classical.idealLambertValue_eq_betaSeries K hβ.1]
  exact multi_value_pisot_word_frequency β hβ hq _ _
    (number_field_coefficients_multi_value K) length word

#print axioms number_field_coefficients_multi_value
#print axioms number_field_pisot_lambert_normal
#print axioms number_field_pisot_lambert_orbit
#print axioms number_field_pisot_lambert_word_frequency
end LambertDigits
