import LambertDigits.NumberFields.Ideals.IdealPrimeDivergence

/-! # Every number field supplies genuine multi-value local data

The classes are defined by the
actual number of ideals of prime norm, while every ramified prime keeps
its actual ideal-divisor factor at every valuation. All local bounds and
the active divergence are proved for arbitrary number fields.
-/

noncomputable section
open Finset LambertDigits.Applications.Classical
open scoped BigOperators NumberField Classical
universe u

namespace LambertDigits.NumberFields.Ideals

variable (K : Type u) [Field K] [NumberField K]

/-- actual local data for an arbitrary number field.
-/
def idealMultiValueData : LambertDigits.MultiValue.Model.MultiValueData (idealPrimeValue K) where
  rank_pos := Module.finrank_pos (R := ℚ) (M := K)
  two_le_value := by
    intro b
    unfold idealPrimeValue
    omega
  S₀ := idealRamifiedPrimes K
  S₀_prime := fun _ hp => idealRamifiedPrimes_prime K hp
  P := idealPrimeClass K
  P_prime := idealPrimeClass_prime K
  P_disjoint := fun _ _ hp => hp.2.1
  P_pairwise := idealPrimeClass_pairwise K
  G := fun p v => idealDivisorCount K (p ^ v)
  H := fun p v => (idealDivisorCount K (p ^ v) : ℤ)
  G_zero := by intros; simp
  G_one_active := by
    intro b p hp
    rw [pow_one, idealDivisorCount_prime K hp.1, hp.2.2]
    unfold idealPrimeValue
    omega
  G_one_inactive := by
    intro p hp hnot hactive
    have hz : idealNormCount K p = 0 := by
      by_contra hn
      apply hactive
      rw [activePrimes_idealPrimeClass]
      exact ⟨hp, hnot, Nat.pos_of_ne_zero hn⟩
    rw [pow_one, idealDivisorCount_prime K hp, hz, add_zero]
  H_zero := by intros; simp
  K := ((Module.finrank ℚ K + 1 : ℕ) : ℝ)
  two_le_K := by
    exact_mod_cast (show 2 ≤ Module.finrank ℚ K + 1 from by
      have hd := Module.finrank_pos (R := ℚ) (M := K)
      omega)
  value_le_K := by
    intro b
    exact_mod_cast (show idealPrimeValue K b ≤ Module.finrank ℚ K + 1 from by
      unfold idealPrimeValue
      omega)
  C := fun _ => 1
  one_le_C := by intros; rfl
  G_growth := by
    intro p hp _ v
    exact_mod_cast idealDivisorCount_prime_pow_le_of_normEquivalences K
      (actualIdealPrimeNormEquivalences K) hp v
  H_growth := by
    intro p hp v
    have hb : (idealDivisorCount K (p ^ v) : ℝ) ≤
        ((Module.finrank ℚ K + 1 : ℕ) : ℝ) ^ v := by
      exact_mod_cast idealDivisorCount_prime_pow_le_of_normEquivalences K
        (actualIdealPrimeNormEquivalences K) (idealRamifiedPrimes_prime K hp) v
    simpa only [Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (idealDivisorCount K (p ^ v))), one_mul] using hb
  active_divergence := by
    rw [activePrimes_idealPrimeClass]
    exact idealActivePrimes_divergence K

/-- Ramified factors are the actual values, with no substitution by one. -/
theorem idealMultiValueData_exceptionalFactor (p v : ℕ) :
    (idealMultiValueData K).H p v = (idealDivisorCount K (p ^ v) : ℤ) := rfl

theorem idealMultiValueData_activePrimes :
    (idealMultiValueData K).P₀ = idealActivePrimes K :=
  activePrimes_idealPrimeClass K

/-- The multi-value Euler product agrees with the actual ideal-divisor coefficients. -/
theorem idealMultiValueData_coeff {n : ℕ} (hn : 0 < n) :
    (idealMultiValueData K).coeff n = idealDivisorCoefficients K n := by
  let F : ℕ → ℤ := fun p => (idealDivisorCount K (p ^ n.factorization p) : ℤ)
  have hsmall : (∏ p ∈ idealRamifiedPrimes K ∩ n.factorization.support, F p) =
      ∏ p ∈ idealRamifiedPrimes K, F p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hnot
    have hnotsupport : p ∉ n.factorization.support := by
      intro hs
      exact hnot (Finset.mem_inter.mpr ⟨hp, hs⟩)
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hnotsupport
    simp [F, hz]
  have hproduct : (idealMultiValueData K).coeff n =
      ∏ p ∈ n.factorization.support, F p := by
    change (∏ p ∈ idealRamifiedPrimes K, F p) *
      (∏ p ∈ n.factorization.support \ idealRamifiedPrimes K, F p) = _
    rw [← hsmall, Finset.inter_comm]
    exact Finset.prod_inter_mul_prod_sdiff _ _ _
  rw [hproduct]
  change (∏ p ∈ n.factorization.support, (idealDivisorCount K (p ^ n.factorization p) : ℤ)) =
    (idealDivisorCount K n : ℤ)
  rw [← Nat.cast_prod]
  congr 1
  simpa only [Nat.support_factorization] using
    (idealDivisorCount_prod_primeFactors K (Nat.ne_of_gt hn)).symm

/-- membership in the multi-value class for every number field.
-/
theorem idealDivisorCoefficients_isMultiValue :
    LambertDigits.MultiValue.Model.IsMultiValue (idealPrimeValue K) (idealDivisorCoefficients K) := by
  refine ⟨idealMultiValueData K, ?_⟩
  intro n hn
  exact (idealMultiValueData_coeff K hn).symm

theorem idealDivisorCoefficients_pos {n : ℕ} (hn : 0 < n) :
    0 < idealDivisorCoefficients K n := by
  unfold idealDivisorCoefficients
  exact_mod_cast idealDivisorCount_pos K hn

end LambertDigits.NumberFields.Ideals
