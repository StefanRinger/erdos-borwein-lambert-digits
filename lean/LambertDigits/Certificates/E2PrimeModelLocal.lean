import LambertDigits.Certificates.E2PrimeModelData
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityBasis.MultiplicationTableCRT
import Mathlib.Data.Nat.Prime.Factorial

/-! Local exact valuation masses and the deterministic prime decomposition.
All identities concern the actual gcd-based periodic mark. -/

open Finset LambertDigits.Averages LambertDigits.Averages.Ordinary
open scoped BigOperators

namespace LambertDigits.Certificates
noncomputable section

instance e2PrimePower_neZero (M : ℕ) (p : ↥M.primeFactors) :
    NeZero (p.val ^ M.factorization p.val) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩

/-- Exact mass of a nonterminal valuation on a full prime-power period. -/
theorem e2_uniform_valuation_atom {p e v : ℕ} (hp : p.Prime)
    [NeZero (p ^ e)] (hv : v < e) :
    uniformMean (fun x : ZMod (p ^ e) =>
      if truncatedValuation p e x.val = v then (1 : ℝ) else 0) =
    (e2LocalPrimeWeight p v : ℝ) := by
  classical
  have hpoint (x : ZMod (p ^ e)) :
      (if truncatedValuation p e x.val = v then (1 : ℝ) else 0) =
        (if p ^ v ∣ x.val then 1 else 0) -
        (if p ^ (v + 1) ∣ x.val then 1 else 0) := by
    simp_rw [← le_truncatedValuation_iff hp hv.le,
      ← le_truncatedValuation_iff hp (by omega : v + 1 ≤ e)]
    split_ifs <;> first | omega | norm_num
  calc
    uniformMean (fun x : ZMod (p ^ e) =>
        if truncatedValuation p e x.val = v then (1 : ℝ) else 0) =
      uniformMean (fun x : ZMod (p ^ e) => if p ^ v ∣ x.val then (1 : ℝ) else 0) -
      uniformMean (fun x : ZMod (p ^ e) => if p ^ (v + 1) ∣ x.val then (1 : ℝ) else 0) := by
        simp only [uniformMean]
        simp_rw [hpoint]
        rw [sum_sub_distrib, sub_div]
    _ = 1 / (p : ℝ) ^ v - 1 / (p : ℝ) ^ (v + 1) := by
      rw [uniformMean_truncated_tail hp hv.le,
        uniformMean_truncated_tail hp (by omega : v + 1 ≤ e)]
    _ = (e2LocalPrimeWeight p v : ℝ) := by
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      unfold e2LocalPrimeWeight
      push_cast
      rw [Nat.cast_sub hp.one_lt.le]
      simp only [Nat.cast_one, pow_succ]
      field_simp

/-- The gcd valuation depends only on its prime-power coordinate, including zero. -/
theorem e2_factorization_gcd_eq_truncated {M : ℕ} (hM : M ≠ 0)
    {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n.gcd M).factorization p = truncatedValuation p (M.factorization p) n := by
  have hg0 : n.gcd M ≠ 0 := Nat.gcd_ne_zero_right hM
  have hle : (n.gcd M).factorization p ≤ M.factorization p :=
    ((Nat.factorization_le_iff_dvd hg0 hM).mpr (Nat.gcd_dvd_right n M)) p
  apply le_antisymm
  · apply (le_truncatedValuation_iff hp hle n).mpr
    exact ((hp.pow_dvd_iff_le_factorization hg0).mpr le_rfl).trans (Nat.gcd_dvd_left n M)
  · apply (hp.pow_dvd_iff_le_factorization hg0).mp
    apply Nat.dvd_gcd
    · exact (le_truncatedValuation_iff hp (truncatedValuation_le hp _ n) n).mp le_rfl
    · exact (hp.pow_dvd_iff_le_factorization hM).mpr (truncatedValuation_le hp _ n)

/-- Extend the existing exact mark product to all primes of the period. -/
theorem e2_mark_gcd_prime_product {M : ℕ} (hM : M ≠ 0) (n : ℕ) :
    LambertDigits.Digits.Laws.markU (n.gcd M) =
      ∏ p ∈ M.primeFactors,
        ordCompl[2] (truncatedValuation p (M.factorization p) n + 1) := by
  have hg0 : n.gcd M ≠ 0 := Nat.gcd_ne_zero_right hM
  rw [LambertDigits.Digits.Laws.markU_eq_primeFactors_prod hg0]
  calc
    (∏ p ∈ (n.gcd M).primeFactors, ordCompl[2] ((n.gcd M).factorization p + 1)) =
        ∏ p ∈ M.primeFactors, ordCompl[2] ((n.gcd M).factorization p + 1) := by
      apply prod_subset (Nat.primeFactors_mono (Nat.gcd_dvd_right n M) hM)
      intro p hp hpg
      have hz : (n.gcd M).factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hpg
      simp [hz]
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      rw [e2_factorization_gcd_eq_truncated hM (Nat.prime_of_mem_primeFactors hp)]

/-- The primes of the original factorial period are exactly those at most K. -/
theorem e2_markPeriod_primeFactors (K : ℕ) :
    (LambertDigits.Digits.Laws.markPeriod K).primeFactors = K.primesLE := by
  rw [LambertDigits.Digits.Laws.markPeriod, Nat.primeFactors_pow _ (by omega : 2 * K + 2 ≠ 0)]
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_ne_zero K), Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨hp.dvd_factorial.mp hd, hp⟩
  · rintro ⟨hK, hp⟩
    exact ⟨hp, hp.dvd_factorial.mpr hK⟩

/-- Coordinate formula for Mathlib's exact prime-factor CRT equivalence. -/
theorem e2_equivPi_val {M : ℕ} (hM : M ≠ 0) (n : ZMod M)
    (p : ↥M.primeFactors) :
    (ZMod.equivPi M hM n p).val = n.val % p.val ^ M.factorization p.val := by
  letI : NeZero M := ⟨hM⟩
  have h := congrFun (map_natCast (ZMod.equivPi M hM) n.val) p
  have hcast : ZMod.equivPi M hM n p = (n.val : ZMod (p.val ^ M.factorization p.val)) := by
    simpa only [ZMod.natCast_zmod_val, Pi.natCast_apply] using h
  rw [hcast, ZMod.val_natCast]

/-- A uniform full period factors exactly into independent prime-power means. -/
theorem e2_uniform_prime_product {M : ℕ} [NeZero M]
    (f : ∀ p : ↥M.primeFactors, ZMod (p.val ^ M.factorization p.val) → ℝ) :
    uniformMean (fun n : ZMod M => ∏ p : ↥M.primeFactors,
      f p (ZMod.equivPi M (NeZero.ne M) n p)) =
    ∏ p : ↥M.primeFactors, uniformMean (f p) := by
  classical
  calc
    _ = uniformMean (fun x : ∀ p : ↥M.primeFactors,
        ZMod (p.val ^ M.factorization p.val) => ∏ p, f p (x p)) :=
      uniformMean_equiv (ZMod.equivPi M (NeZero.ne M)).toEquiv _
    _ = _ := by
      convert uniformMean_pi_prod f using 1
      exact congrArg (fun inst : Fintype (∀ p : ↥M.primeFactors,
          ZMod (p.val ^ M.factorization p.val)) =>
        @uniformMean (∀ p : ↥M.primeFactors, ZMod (p.val ^ M.factorization p.val))
          ℝ inst inferInstance (fun x => ∏ p, f p (x p))) (Subsingleton.elim _ _)

end
end LambertDigits.Certificates
