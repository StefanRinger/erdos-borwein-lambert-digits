import LambertDigits.NumberFields.Binary.FieldFactors
import LambertDigits.NumberFields.Binary.Law.CircleModel
import LambertDigits.Applications.Classical.IdealsSeries

/-! # The genuine weighted binary datum of any number field

Every exponent and unit is
computed from the actual ideal-divisor coefficient. The phase period
is the gcd of the root-exponent values, with no Galois assumption.
-/
noncomputable section
open Finset Filter LambertDigits.NumberFields.Galois LambertDigits.Applications.Classical LambertDigits.NumberFields.Ideals
open scoped Classical NumberField BigOperators Topology
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

theorem field_unit_growth {p : ℕ} (hp : p.Prime) (v : ℕ) :
    |(LambertDigits.NumberFields.Galois.galoisLocalUnit K p v : ℝ)| ≤
      (Module.finrank ℚ K : ℝ) * (1 + (v : ℝ)) ^ (Module.finrank ℚ K : ℝ) := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hpow : (0 : ℝ) ≤ (1 + (v : ℝ)) ^ Module.finrank ℚ K := by positivity
  have hbound : (LambertDigits.NumberFields.Galois.galoisLocalUnitNat K p v : ℝ) ≤
      (1 + (v : ℝ)) ^ Module.finrank ℚ K := by
    have h := LambertDigits.NumberFields.Galois.galois_local_unit_le K hp v
    exact_mod_cast (by simpa only [Nat.add_comm v 1] using h)
  rw [Real.rpow_natCast]
  simpa only [LambertDigits.NumberFields.Galois.galoisLocalUnit, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg (LambertDigits.NumberFields.Galois.galoisLocalUnitNat K p v) :
      (0 : ℝ) ≤ (LambertDigits.NumberFields.Galois.galoisLocalUnitNat K p v : ℝ))] using
    hbound.trans (le_mul_of_one_le_left hpow hd)

/-- The actual local carrier with phase period equal to the group gcd. -/
def fieldData (h : HasBinaryValues K) :
    Law.PartiallyActiveData 2 (fieldBinaryAction K h).gcd where
  two_le_c := by decide
  one_le_t := (fieldBinaryAction K h).gcd_pos
  factors := fieldFactors K h
  e := localExponent K
  u := galoisLocalUnit K
  factor := by
    intro p hp v
    rw [fieldFactors_localFactor]
    exact galois_local_factor_int K p v
  zero := by
    intro p hp v hz
    rw [fieldFactors_localFactor] at hz
    have hn : idealDivisorCount K (p ^ v) = 0 := by exact_mod_cast hz
    exact False.elim ((galois_local_positive K hp v).ne' hn)
  unit := by intro p hp v _; exact galois_local_unit_coprime K hp v
  ordinary_zero := by intro p _ _; exact ⟨galois_local_exponent_zero K p,
    galois_local_unit_zero K p⟩
  ordinary_one_active := by
    intro p hp
    change p ∈ (idealMultiValueData K).P₀ at hp
    rw [idealMultiValueData_activePrimes] at hp
    refine ⟨(fieldPrimeMultiplier_factor K h hp).symm, ?_⟩
    change (localUnit K p 1 : ℤ) = 1
    exact_mod_cast unramified_local_unit_one K h ⟨p, hp.1⟩ hp.2.1
  ordinary_one_inactive := by
    intro p hp hnot hinactive
    have hv := (idealMultiValueData K).G_one_inactive p hp hnot hinactive
    change idealDivisorCount K (p ^ 1) = 1 at hv
    simp only [pow_one] at hv
    simp [localExponent, galoisLocalExponent, galoisLocalUnit, galoisLocalUnitNat, hv]
  C := Module.finrank ℚ K
  one_le_C := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  exponent_ordinary := by
    intro p hp _ v
    exact_mod_cast (galois_exponent_le K (field_degree_eq K h) hp).trans
      (Nat.mul_le_mul_right v (galois_exponent_parameter_le_degree K (field_degree_eq K h)))
  exponent_exceptional := by
    intro p hp v
    have hprime := idealRamifiedPrimes_prime K hp
    have hbound : (galoisLocalExponent K p v : ℝ) ≤
        (Module.finrank ℚ K : ℝ) * v := by
      exact_mod_cast (galois_exponent_le K (field_degree_eq K h) hprime).trans
        (Nat.mul_le_mul_right v (galois_exponent_parameter_le_degree K (field_degree_eq K h)))
    simpa only [localExponent, galois_local_exponent_zero, Nat.cast_zero, zero_add] using hbound
  unit_growth := by intro p hp v; exact field_unit_growth K hp v

/-- The series of the datum is the original ideal Lambert value. -/
theorem fieldData_series (h : HasBinaryValues K) (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B (fieldData K h).factors.coeff =
      idealLambertValue K (B : ℝ) := by
  rw [idealLambertValue_eq_seriesValue K hB]
  apply LambertDigits.Resonance.ZeroBlocks.seriesValue_congr
  intro n hn
  exact fieldFactors_coeff K h hn

/-- The global exponent is indeed `v₂(g_K(n))`. -/
theorem fieldData_exponent (h : HasBinaryValues K) {n : ℕ} (hn : 0 < n) :
    (fieldData K h).exponent n =
      (LambertDigits.Applications.Classical.idealDivisorCount K n).factorization 2 := by
  classical
  let f : ℕ → ℕ := fun p => galoisLocalExponent K p (n.factorization p)
  have hsmall : (∑ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K ∩ n.factorization.support,
      f p) = ∑ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p := by
    apply sum_subset inter_subset_left
    intro p hp hnot
    have hnotsupport : p ∉ n.factorization.support := by
      intro hsupp
      exact hnot (mem_inter.mpr ⟨hp, hsupp⟩)
    have hz := Finsupp.notMem_support_iff.mp hnotsupport
    simp only [f, hz, galois_local_exponent_zero]
  have htotal : (fieldData K h).exponent n =
      ∑ p ∈ n.factorization.support, f p := by
    change (∑ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p) +
      (∑ p ∈ n.factorization.support \ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p) = _
    rw [← hsmall, inter_comm]
    exact sum_inter_add_sum_sdiff _ _ _
  rw [htotal, Nat.support_factorization,
    LambertDigits.Applications.Classical.idealDivisorCount_prod_primeFactors K hn.ne']
  have hfac := Nat.factorization_prod (S := n.primeFactors)
    (g := fun p => LambertDigits.Applications.Classical.idealDivisorCount K (p ^ n.factorization p))
    (fun p hp => (galois_local_positive K (Nat.prime_of_mem_primeFactors hp) _).ne')
  have heval := congrArg (fun F : ℕ →₀ ℕ => F 2) hfac
  simpa only [Finsupp.finsetSum_apply, f, galoisLocalExponent] using heval.symm

private theorem field_ordCompl_two_prod {ι : Type*} (S : Finset ι) (g : ι → ℕ) :
    ordCompl[2] (∏ i ∈ S, g i) = ∏ i ∈ S, ordCompl[2] (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp only [prod_insert ha, Nat.ordCompl_mul, ih]

/-- The global mark is indeed the odd part of `g_K(n)`. -/
theorem fieldData_unitMark (h : HasBinaryValues K) {n : ℕ} (hn : 0 < n) :
    (fieldData K h).unitMark n =
      ((ordCompl[2] (LambertDigits.Applications.Classical.idealDivisorCount K n) : ℕ) : ℤ) := by
  classical
  let f : ℕ → ℤ := fun p => galoisLocalUnit K p (n.factorization p)
  have hsmall : (∏ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K ∩ n.factorization.support,
      f p) = ∏ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p := by
    apply prod_subset inter_subset_left
    intro p hp hnot
    have hnotsupport : p ∉ n.factorization.support := by
      intro hsupp
      exact hnot (mem_inter.mpr ⟨hp, hsupp⟩)
    have hz := Finsupp.notMem_support_iff.mp hnotsupport
    simp only [f, hz, galois_local_unit_zero]
  have htotal : (fieldData K h).unitMark n =
      ∏ p ∈ n.factorization.support, f p := by
    change (∏ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p) *
      (∏ p ∈ n.factorization.support \ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p) = _
    rw [← hsmall, inter_comm]
    exact prod_inter_mul_prod_sdiff _ _ _
  rw [htotal, Nat.support_factorization,
    LambertDigits.Applications.Classical.idealDivisorCount_prod_primeFactors K hn.ne', field_ordCompl_two_prod]
  simp only [f, galoisLocalUnit, galoisLocalUnitNat, Nat.cast_prod]

/-- The model properties are closed before any arithmetic limit is asserted. -/
theorem fieldData_modelProperties (h : HasBinaryValues K) :
    ∀ ψ : ℕ, ψ < LambertDigits.Binary.phasePeriod 1 (fieldBinaryAction K h).gcd →
      MeasureTheory.IsProbabilityMeasure ((fieldData K h).circleMeasure 1 ψ) ∧
      MeasureTheory.NullSingletonClass ((fieldData K h).circleMeasure 1 ψ) ∧
      LambertDigits.Digits.Laws.circleFourier ((fieldData K h).circleMeasure 1 ψ) 1 ≠ 0 :=
  (fieldData K h).circleModelProperties (by decide)

#print axioms fieldData
#print axioms fieldData_series
#print axioms fieldData_exponent
#print axioms fieldData_unitMark
#print axioms fieldData_modelProperties
end LambertDigits.NumberFields.Binary
