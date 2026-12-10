import LambertDigits.NumberFields.Examples.QuarticValues
import LambertDigits.NumberFields.Ideals.Endpoints
import LambertDigits.MultiValue.Model.CommonBase

/-! # Every-base normality from the computed quartic value sets -/

noncomputable section
open Finset LambertDigits.NumberFields.Ideals LambertDigits.Resonance.Geometry.Converse
open scoped Classical NumberField

namespace LambertDigits.NumberFields.Examples

/-- `rem:field-examples`, two coprime values at
least two cannot both resonate with one integer base at least two.
-/
theorem coprime_values_have_independent_member {u v B : ℕ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hB : 2 ≤ B) (hcop : Nat.Coprime u v) :
    MultiplicativelyIndependent u B ∨ MultiplicativelyIndependent v B := by
  by_contra hn
  have hnotu : ¬ MultiplicativelyIndependent u B := fun h => hn (Or.inl h)
  have hnotv : ¬ MultiplicativelyIndependent v B := fun h => hn (Or.inr h)
  let values : Bool → ℕ := fun b => if b then u else v
  have hlarge : ∀ b, 2 ≤ values b := by
    intro b
    cases b
    · exact hv
    · exact hu
  have hdep : ∀ b, ¬ MultiplicativelyIndependent (values b) B := by
    intro b
    cases b
    · exact hnotv
    · exact hnotu
  obtain ⟨c, t, hc, ht, hBc, exponent, he, hval⟩ :=
    LambertDigits.MultiValue.Model.common_base_of_no_independent_value B hB values hlarge hdep
  have huEq : u = c ^ exponent true := by simpa [values] using hval true
  have hvEq : v = c ^ exponent false := by simpa [values] using hval false
  have hcu : c ∣ u := by
    rw [huEq]
    exact dvd_pow_self _ (by have := he true; omega)
  have hcv : c ∣ v := by
    rw [hvEq]
    exact dvd_pow_self _ (by have := he false; omega)
  have hc1 : c ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hcu hcv
  have := Nat.le_of_dvd (by decide : 0 < 1) hc1
  omega

/-- `rem:field-examples`, an occurring independent
value gives normality in every integer base, including the binary case.
-/
theorem idealLambert_normal_of_independent_value
    (K : Type*) [Field K] [NumberField K] {v B : ℕ}
    (hB : 2 ≤ B) (hv : v ∈ valueSet K) (hind : MultiplicativelyIndependent v B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) := by
  by_cases htwo : B = 2
  · subst B
    apply idealLambert_binary_normal_of_not_power K hv
    exact (LambertDigits.MultiValue.Model.independent_two_iff_not_power (valueSet_bounds K hv).1).mp hind
  · exact (idealLambert_normal_iff_independent K B (by omega)).mpr ⟨v, hv, hind⟩

/-- `rem:field-examples`, two occurring coprime
active values force normality of the actual ideal Lambert series in every base.
-/
theorem idealLambert_normal_of_coprime_active_values
    (K : Type*) [Field K] [NumberField K] {u v B : ℕ}
    (hB : 2 ≤ B) (hu : u ∈ valueSet K) (hv : v ∈ valueSet K)
    (hcop : Nat.Coprime u v) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) := by
  rcases coprime_values_have_independent_member
    (valueSet_bounds K hu).1 (valueSet_bounds K hv).1 hB hcop with h | h
  · exact idealLambert_normal_of_independent_value K hB hu h
  · exact idealLambert_normal_of_independent_value K hB hv h

/-- `rem:field-examples`: order twelve and degree four already
force the printed all-base normality conclusion for the alternating case.
-/
theorem quartic_A4_normal_of_card (K : Type*) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 4) (hcard : Nat.card (FieldGaloisGroup K) = 12)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) := by
  have hvalues := quartic_A4_values_of_card K hdegree hcard
  apply idealLambert_normal_of_coprime_active_values K hB (u := 2) (v := 5)
  · rw [hvalues]; decide
  · rw [hvalues]; decide
  · decide

/-- `rem:field-examples`: order eight and degree four already
force the printed all-base normality conclusion for the dihedral case.
-/
theorem quartic_D4_normal_of_card (K : Type*) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 4) (hcard : Nat.card (FieldGaloisGroup K) = 8)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) := by
  have hvalues := quartic_D4_values_of_card K hdegree hcard
  apply idealLambert_normal_of_coprime_active_values K hB (u := 3) (v := 5)
  · rw [hvalues]; decide
  · rw [hvalues]; decide
  · decide

/-- `rem:field-examples`: order twenty-four and degree four
force the printed all-base normality conclusion for the symmetric case.
-/
theorem quartic_S4_normal_of_card (K : Type*) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 4) (hcard : Nat.card (FieldGaloisGroup K) = 24)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) := by
  have hvalues := quartic_S4_values_of_card K hdegree hcard
  apply idealLambert_normal_of_coprime_active_values K hB (u := 2) (v := 5)
  · rw [hvalues]; decide
  · rw [hvalues]; decide
  · decide

#print axioms coprime_values_have_independent_member
#print axioms idealLambert_normal_of_independent_value
#print axioms idealLambert_normal_of_coprime_active_values
#print axioms quartic_A4_normal_of_card
#print axioms quartic_D4_normal_of_card
#print axioms quartic_S4_normal_of_card

end LambertDigits.NumberFields.Examples
