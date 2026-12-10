import LambertDigits.Partial.GaloisPrimeLocal
import LambertDigits.NumberFields.Galois.GaloisData

/-! # The actual ideal Lambert series as prime-base partially active data

This is the prime-base extension of the existing binary adapter. Its
coefficients, ramified set, completely split active set, active density,
and growth constant are unchanged. The global exponent and unit mark are
identified with the actual valuation and prime complement of the original
ideal-divisor coefficient.
-/

noncomputable section
open Finset Filter
open scoped NumberField BigOperators Topology Classical
universe u
namespace LambertDigits.Partial

variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the actual
ideal factors with resonance parameter `c^t`; no local factor is replaced.
-/
def galoisPrimeFactors (c t : ℕ) (hdegree : Module.finrank ℚ K + 1 = c ^ t) :
    LambertDigits.NumberFields.Galois.PartiallyActiveFactors (c ^ t) :=
  LambertDigits.NumberFields.Galois.partiallyActiveFactorsOfMStar (LambertDigits.NumberFields.Galois.galoisMStarData K) hdegree

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the prime-base
adapter retains every actual local ideal divisor coefficient.
-/
@[simp] theorem galoisPrimeFactorsLocalFactor (c t : ℕ)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) (p v : ℕ) :
    (galoisPrimeFactors K c t hdegree).localFactor p v =
      (LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v) : ℤ) := by
  simp [LambertDigits.NumberFields.Galois.PartiallyActiveFactors.localFactor, galoisPrimeFactors,
    LambertDigits.NumberFields.Galois.partiallyActiveFactorsOfMStar, LambertDigits.NumberFields.Galois.galoisMStarData,
    LambertDigits.Applications.Classical.idealMStarData_of_normEquivalences]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the prime-base
factors yield the literal ideal-divisor coefficients at every positive index.
-/
theorem galoisPrimeFactorsCoeff (c t : ℕ)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) {n : ℕ} (hn : 0 < n) :
    (galoisPrimeFactors K c t hdegree).coeff n = LambertDigits.Applications.Classical.idealDivisorCoefficients K n :=
  LambertDigits.Applications.Classical.idealMStarData_coeff_of_normEquivalences K
    (LambertDigits.Applications.Classical.actualIdealPrimeNormEquivalences K)
    (LambertDigits.Applications.Classical.idealCompletelySplitPrimes_activeMertens K) hn

/-- Paper: cor:galois-ternary (Corollary G.6) and
cor:galois-pure-resonance (Corollary G.7), the actual partially active
pure data of the ideal Lambert series for an arbitrary prime base.
-/
def galoisPrimeData (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) : LambertDigits.NumberFields.Galois.PartiallyActiveData c t where
  two_le_c := hc.two_le
  one_le_t := ht
  factors := galoisPrimeFactors K c t hdegree
  e := galoisPrimeLocalExponent K c
  u := galoisPrimeLocalUnit K c
  factor := by
    intro p hp v
    rw [galoisPrimeFactorsLocalFactor]
    exact galoisPrimeLocalFactorInt K c p v
  zero := by
    intro p hp v hz
    rw [galoisPrimeFactorsLocalFactor] at hz
    have hn : LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v) = 0 := by exact_mod_cast hz
    exact False.elim ((LambertDigits.NumberFields.Galois.galois_local_positive K hp v).ne' hn)
  unit := by intro p hp v _; exact galoisPrimeLocalUnitCoprime K hc hp v
  ordinary_zero := by intro p _ _; exact ⟨galoisPrimeLocalExponentZero K c p,
    galoisPrimeLocalUnitZero K c p⟩
  ordinary_one_active := by
    intro p hp
    exact galoisPrimeLocalFirstActive K hc hdegree hp
  ordinary_one_inactive := by
    intro p hp hnot hinactive
    exact galoisPrimeLocalFirstInactive K c hp hnot hinactive
  C := Module.finrank ℚ K
  one_le_C := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  exponent_ordinary := by
    intro p hp _ v
    exact_mod_cast (galoisPrimeExponentLe K hdegree hp).trans
      (Nat.mul_le_mul_right v (galoisPrimeExponentParameterLeDegree K hc hdegree))
  exponent_exceptional := by
    intro p hp v
    have hprime := LambertDigits.Applications.Classical.idealRamifiedPrimes_prime K hp
    have hbound : (galoisPrimeLocalExponent K c p v : ℝ) ≤
        (Module.finrank ℚ K : ℝ) * v := by
      exact_mod_cast (galoisPrimeExponentLe K hdegree hprime).trans
        (Nat.mul_le_mul_right v (galoisPrimeExponentParameterLeDegree K hc hdegree))
    simpa only [galoisPrimeLocalExponentZero, Nat.cast_zero, zero_add] using hbound
  unit_growth := by intro p hp v; exact galoisPrimeUnitGrowth K c hp v

/-- Paper: cor:galois-ternary (Corollary G.6) and
cor:galois-pure-resonance (Corollary G.7), the actual active density
is the reciprocal field degree for every prime resonance base.
-/
@[simp] theorem galoisPrimeDataActiveDensity (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) :
    (galoisPrimeData K c t hc ht hdegree).factors.κ₀ =
      1 / (Module.finrank ℚ K : ℝ) := rfl

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the prime-base
adapter retains the actual completely split active prime set.
-/
@[simp] theorem galoisPrimeDataActiveSet (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) :
    (galoisPrimeData K c t hc ht hdegree).factors.P₀ =
      LambertDigits.Applications.Classical.idealCompletelySplitPrimes K := rfl

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the prime-base
adapter retains the actual ramified exceptional prime set.
-/
@[simp] theorem galoisPrimeDataExceptionalSet (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) :
    (galoisPrimeData K c t hc ht hdegree).factors.S₀ =
      LambertDigits.Applications.Classical.idealRamifiedPrimes K := rfl

/-- Paper: cor:galois-ternary (Corollary G.6) and
cor:galois-pure-resonance (Corollary G.7), the constructed prime-base
data represent the original ideal Lambert series in every allowed integer base.
-/
theorem galoisPrimeDataSeries (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B (galoisPrimeData K c t hc ht hdegree).factors.coeff =
      LambertDigits.Applications.Classical.idealLambertValue K (B : ℝ) := by
  rw [LambertDigits.Applications.Classical.idealLambertValue_eq_seriesValue K hB]
  apply LambertDigits.Resonance.ZeroBlocks.seriesValue_congr
  intro n hn
  exact galoisPrimeFactorsCoeff K c t hdegree hn

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the global
exponent is the actual c-adic valuation of the original ideal-divisor coefficient.
-/
theorem galoisPrimeDataExponent (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) {n : ℕ} (hn : 0 < n) :
    (galoisPrimeData K c t hc ht hdegree).exponent n =
      (LambertDigits.Applications.Classical.idealDivisorCount K n).factorization c := by
  let f : ℕ → ℕ := fun p => galoisPrimeLocalExponent K c p (n.factorization p)
  have hsmall : (∑ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K ∩ n.factorization.support,
      f p) = ∑ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p := by
    apply sum_subset inter_subset_left
    intro p hp hnot
    have hnotsupport : p ∉ n.factorization.support := by
      intro hsupp
      exact hnot (mem_inter.mpr ⟨hp, hsupp⟩)
    have hz := Finsupp.notMem_support_iff.mp hnotsupport
    simp only [f, hz, galoisPrimeLocalExponentZero]
  have htotal : (galoisPrimeData K c t hc ht hdegree).exponent n =
      ∑ p ∈ n.factorization.support, f p := by
    change (∑ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p) +
      (∑ p ∈ n.factorization.support \ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p) = _
    rw [← hsmall, inter_comm]
    exact sum_inter_add_sum_sdiff _ _ _
  rw [htotal, Nat.support_factorization,
    LambertDigits.Applications.Classical.idealDivisorCount_prod_primeFactors K hn.ne']
  have hfac := Nat.factorization_prod (S := n.primeFactors)
    (g := fun p => LambertDigits.Applications.Classical.idealDivisorCount K (p ^ n.factorization p))
    (fun p hp => (LambertDigits.NumberFields.Galois.galois_local_positive K (Nat.prime_of_mem_primeFactors hp) _).ne')
  have heval := congrArg (fun F : ℕ →₀ ℕ => F c) hfac
  simpa only [Finsupp.finsetSum_apply, f, galoisPrimeLocalExponent] using heval.symm

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the actual
prime complement commutes with the finite local factor product.
-/
theorem primeComplementProduct {ι : Type*} (c : ℕ) (S : Finset ι) (g : ι → ℕ) :
    ordCompl[c] (∏ i ∈ S, g i) = ∏ i ∈ S, ordCompl[c] (g i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp only [prod_insert ha, Nat.ordCompl_mul, ih]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the global
mark is the actual c-free part of the original ideal-divisor coefficient.
-/
theorem galoisPrimeDataUnitMark (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) {n : ℕ} (hn : 0 < n) :
    (galoisPrimeData K c t hc ht hdegree).unitMark n =
      ((ordCompl[c] (LambertDigits.Applications.Classical.idealDivisorCount K n) : ℕ) : ℤ) := by
  let f : ℕ → ℤ := fun p => galoisPrimeLocalUnit K c p (n.factorization p)
  have hsmall : (∏ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K ∩ n.factorization.support,
      f p) = ∏ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p := by
    apply prod_subset inter_subset_left
    intro p hp hnot
    have hnotsupport : p ∉ n.factorization.support := by
      intro hsupp
      exact hnot (mem_inter.mpr ⟨hp, hsupp⟩)
    have hz := Finsupp.notMem_support_iff.mp hnotsupport
    simp only [f, hz, galoisPrimeLocalUnitZero]
  have htotal : (galoisPrimeData K c t hc ht hdegree).unitMark n =
      ∏ p ∈ n.factorization.support, f p := by
    change (∏ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p) *
      (∏ p ∈ n.factorization.support \ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p) = _
    rw [← hsmall, inter_comm]
    exact prod_inter_mul_prod_sdiff _ _ _
  rw [htotal, Nat.support_factorization,
    LambertDigits.Applications.Classical.idealDivisorCount_prod_primeFactors K hn.ne', primeComplementProduct]
  simp only [f, galoisPrimeLocalUnit, galoisPrimeLocalUnitNat, Nat.cast_prod]

/-- Paper: cor:galois-binary (Corollary G.4), at c=2 the new
prime-base adapter is exactly the existing binary data, including all records.
-/
theorem galoisPrimeDataTwo (t : ℕ) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ t) :
    galoisPrimeData K 2 t Nat.prime_two ht hdegree = LambertDigits.NumberFields.Galois.galoisData K t ht hdegree := rfl

end LambertDigits.Partial
