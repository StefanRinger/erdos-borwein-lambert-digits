import LambertDigits.NumberFields.Galois.Foundations
import LambertDigits.NumberFields.Galois.GaloisLocal
import LambertDigits.Applications.Classical.IdealsSeries

/-!
# The ideal divisor function as partially active pure data

The adapter retains all local factors, in particular ramified primes
and repeated inactive prime divisors. The prime number theorem required
in (3.94) comes from the existing ideal Mertens theorem.
-/

noncomputable section
open Finset Filter
open scoped NumberField BigOperators Topology
universe u

namespace LambertDigits.NumberFields.Galois

/-- A small type adapter; the real growth bounds remain unchanged. -/
def partiallyActiveFactorsOfMStar {a b : ℕ} (d : LambertDigits.Resonance.ZeroBlocks.MStarData a)
    (hab : a = b) : PartiallyActiveFactors b where
  two_le_a := hab ▸ d.two_le_a
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P₀ := d.P₀
  P₀_prime := d.P₀_prime
  P₀_disjoint := d.P₀_disjoint
  G := fun p v => (d.G p v : ℤ)
  H := d.H
  G_zero := by intro p hp hnot; simp only [d.G_zero p hp hnot, Nat.cast_one]
  G_one_active := by intro p hp; simp only [d.G_one_active p hp, hab]
  G_one_inactive := by
    intro p hp hnot hinactive
    simp only [d.G_one_inactive p hp hnot hinactive, Nat.cast_one]
  H_zero := d.H_zero
  K := d.K
  two_le_K := d.two_le_K
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hnot v
    simpa only [Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (d.G p v) : (0 : ℝ) ≤ (d.G p v : ℝ))]
      using d.G_growth p hp hnot v
  H_growth := d.H_growth
  κ₀ := d.κ₀
  κ₀_pos := d.κ₀_pos
  active_mertens := d.active_mertens

@[simp] theorem partially_active_factors_of_m_star_coeff {a b : ℕ}
    (d : LambertDigits.Resonance.ZeroBlocks.MStarData a) (hab : a = b) (n : ℕ) :
    (partiallyActiveFactorsOfMStar d hab).coeff n = d.coeff n := rfl

variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

def galoisMStarData : LambertDigits.Resonance.ZeroBlocks.MStarData (Module.finrank ℚ K + 1) :=
  LambertDigits.Applications.Classical.idealMStarData_of_normEquivalences K
    (LambertDigits.Applications.Classical.actualIdealPrimeNormEquivalences K)
    (LambertDigits.Applications.Classical.idealCompletelySplitPrimes_activeMertens K)

def galoisFactors (s : ℕ) (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) :
    PartiallyActiveFactors (2 ^ s) :=
  partiallyActiveFactorsOfMStar (galoisMStarData K) hdegree

@[simp] theorem galois_factors_local_factor (s : ℕ)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) (p v : ℕ) :
    (galoisFactors K s hdegree).localFactor p v =
      (LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v) : ℤ) := by
  simp [PartiallyActiveFactors.localFactor, galoisFactors,
    partiallyActiveFactorsOfMStar, galoisMStarData,
    LambertDigits.Applications.Classical.idealMStarData_of_normEquivalences]

theorem galois_factors_coeff (s : ℕ)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) {n : ℕ} (hn : 0 < n) :
    (galoisFactors K s hdegree).coeff n = LambertDigits.Applications.Classical.idealDivisorCoefficients K n :=
  LambertDigits.Applications.Classical.idealMStarData_coeff_of_normEquivalences K
    (LambertDigits.Applications.Classical.actualIdealPrimeNormEquivalences K)
    (LambertDigits.Applications.Classical.idealCompletelySplitPrimes_activeMertens K) hn

theorem galois_unit_growth {p : ℕ} (hp : p.Prime) (v : ℕ) :
    |(galoisLocalUnit K p v : ℝ)| ≤
      (Module.finrank ℚ K : ℝ) * (1 + (v : ℝ)) ^ (Module.finrank ℚ K : ℝ) := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hpow : (0 : ℝ) ≤ (1 + (v : ℝ)) ^ Module.finrank ℚ K := by positivity
  have hbound : (galoisLocalUnitNat K p v : ℝ) ≤
      (1 + (v : ℝ)) ^ Module.finrank ℚ K := by
    have h := galois_local_unit_le K hp v
    exact_mod_cast (by simpa only [Nat.add_comm v 1] using h)
  rw [Real.rpow_natCast]
  simpa only [galoisLocalUnit, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg (galoisLocalUnitNat K p v) :
      (0 : ℝ) ≤ (galoisLocalUnitNat K p v : ℝ))] using
    hbound.trans (le_mul_of_one_le_left hpow hd)

/-- The actual data from Corollary, with `c=2` and `t=s`.
-/
def galoisData (s : ℕ) (hs : 1 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) : PartiallyActiveData 2 s where
  two_le_c := by decide
  one_le_t := hs
  factors := galoisFactors K s hdegree
  e := galoisLocalExponent K
  u := galoisLocalUnit K
  factor := by
    intro p hp v
    rw [galois_factors_local_factor]
    exact galois_local_factor_int K p v
  zero := by
    intro p hp v hz
    rw [galois_factors_local_factor] at hz
    have hn : LambertDigits.Applications.Classical.idealDivisorCount K (p ^ v) = 0 := by exact_mod_cast hz
    exact False.elim ((galois_local_positive K hp v).ne' hn)
  unit := by intro p hp v _; exact galois_local_unit_coprime K hp v
  ordinary_zero := by intro p _ _; exact ⟨galois_local_exponent_zero K p,
    galois_local_unit_zero K p⟩
  ordinary_one_active := by
    intro p hp
    exact galois_local_first_active K hdegree hp
  ordinary_one_inactive := by
    intro p hp hnot hinactive
    exact galois_local_first_inactive K hp hnot hinactive
  C := Module.finrank ℚ K
  one_le_C := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  exponent_ordinary := by
    intro p hp _ v
    exact_mod_cast (galois_exponent_le K hdegree hp).trans
      (Nat.mul_le_mul_right v (galois_exponent_parameter_le_degree K hdegree))
  exponent_exceptional := by
    intro p hp v
    have hprime := LambertDigits.Applications.Classical.idealRamifiedPrimes_prime K hp
    have hbound : (galoisLocalExponent K p v : ℝ) ≤
        (Module.finrank ℚ K : ℝ) * v := by
      exact_mod_cast (galois_exponent_le K hdegree hprime).trans
        (Nat.mul_le_mul_right v (galois_exponent_parameter_le_degree K hdegree))
    simpa only [galois_local_exponent_zero, Nat.cast_zero, zero_add] using hbound
  unit_growth := by intro p hp v; exact galois_unit_growth K hp v

@[simp] theorem galois_data_active_density (s : ℕ) (hs : 1 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) :
    (galoisData K s hs hdegree).factors.κ₀ = 1 / (Module.finrank ℚ K : ℝ) := rfl

theorem galois_data_series (s : ℕ) (hs : 1 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B (galoisData K s hs hdegree).factors.coeff =
      LambertDigits.Applications.Classical.idealLambertValue K (B : ℝ) := by
  rw [LambertDigits.Applications.Classical.idealLambertValue_eq_seriesValue K hB]
  apply LambertDigits.Resonance.ZeroBlocks.seriesValue_congr
  intro n hn
  exact galois_factors_coeff K s hdegree hn

/-- The global exponent is indeed `v₂(g_K(n))`. -/
theorem galois_data_exponent (s : ℕ) (hs : 1 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) {n : ℕ} (hn : 0 < n) :
    (galoisData K s hs hdegree).exponent n =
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
  have htotal : (galoisData K s hs hdegree).exponent n =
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

private theorem ordCompl_two_prod {ι : Type*} (S : Finset ι) (g : ι → ℕ) :
    ordCompl[2] (∏ i ∈ S, g i) = ∏ i ∈ S, ordCompl[2] (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp only [prod_insert ha, Nat.ordCompl_mul, ih]

/-- The global mark is indeed the odd part of `g_K(n)`. -/
theorem galois_data_unit_mark (s : ℕ) (hs : 1 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) {n : ℕ} (hn : 0 < n) :
    (galoisData K s hs hdegree).unitMark n =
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
  have htotal : (galoisData K s hs hdegree).unitMark n =
      ∏ p ∈ n.factorization.support, f p := by
    change (∏ p ∈ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p) *
      (∏ p ∈ n.factorization.support \ LambertDigits.Applications.Classical.idealRamifiedPrimes K, f p) = _
    rw [← hsmall, inter_comm]
    exact prod_inter_mul_prod_sdiff _ _ _
  rw [htotal, Nat.support_factorization,
    LambertDigits.Applications.Classical.idealDivisorCount_prod_primeFactors K hn.ne', ordCompl_two_prod]
  simp only [f, galoisLocalUnit, galoisLocalUnitNat, Nat.cast_prod]

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.galoisData
#print axioms LambertDigits.NumberFields.Galois.galois_data_series
#print axioms LambertDigits.NumberFields.Galois.galois_data_exponent
#print axioms LambertDigits.NumberFields.Galois.galois_data_unit_mark
