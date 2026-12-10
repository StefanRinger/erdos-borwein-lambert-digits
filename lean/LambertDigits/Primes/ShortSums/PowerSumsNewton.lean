import LambertDigits.Primes.ShortSums.PowerSumsLift
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.Fintype.Perm

/-!
# Reconstruction from the first power sums

Mathlib's Newton identities reconstruct the elementary symmetric functions
from the first `k` power sums when the numbers `1, …, k` are nonzero
in the coefficient ring. This determines the multiset of coordinates and,
for distinct coordinates, the permutation representation.

This file supplies the algebraic start of nonsingular fiber counting.
The singular part of the Vinogradov iteration is treated separately.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Elementary symmetric function of the coordinates of a finite tuple. -/
def tupleEsymm {R : Type*} [CommSemiring R] {k : ℕ}
    (x : Fin k → R) (j : ℕ) : R :=
  (Finset.univ.val.map x).esymm j

/-- Newton’s recursion after evaluation at a tuple. -/
theorem tupleEsymm_newton {R : Type*} [CommRing R] {k : ℕ}
    (x : Fin k → R) (j : ℕ) :
    (j : R) * tupleEsymm x j = (-1) ^ (j + 1) *
      ∑ a ∈ Finset.antidiagonal j with a.1 < j,
        (-1) ^ a.1 * tupleEsymm x a.1 * (∑ i, x i ^ a.2) := by
  have h := congrArg (MvPolynomial.aeval x)
    (MvPolynomial.mul_esymm_eq_sum (Fin k) R j)
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
    MvPolynomial.aeval_X, tupleEsymm] using h

/-- The first `k` power sums determine all elementary symmetric
functions of a `k`-tuple, provided the required natural numbers are nonzero. -/
theorem tupleEsymm_eq_of_powerSums_eq {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} (x y : Fin k → R)
    (hcoeff : ∀ j : ℕ, 1 ≤ j → j ≤ k → (j : R) ≠ 0)
    (hpowers : ∀ j : ℕ, 1 ≤ j → j ≤ k → (∑ i, x i ^ j) = ∑ i, y i ^ j)
    {j : ℕ} (hj : j ≤ k) : tupleEsymm x j = tupleEsymm y j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
      by_cases hj0 : j = 0
      · subst j
        simp [tupleEsymm, Multiset.esymm]
      · apply mul_left_cancel₀ (hcoeff j (by omega) hj)
        rw [tupleEsymm_newton, tupleEsymm_newton]
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨ha', halt⟩ := Finset.mem_filter.mp ha
        have hasum : a.1 + a.2 = j := Finset.mem_antidiagonal.mp ha'
        rw [ih a.1 halt (by omega), hpowers a.2 (by omega) (by omega)]

/-- Equal first power sums give the same product of linear factors. -/
theorem prod_X_sub_C_eq_of_powerSums_eq {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} (x y : Fin k → R)
    (hcoeff : ∀ j : ℕ, 1 ≤ j → j ≤ k → (j : R) ≠ 0)
    (hpowers : ∀ j : ℕ, 1 ≤ j → j ≤ k → (∑ i, x i ^ j) = ∑ i, y i ^ j) :
    ((Finset.univ.val.map x).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((Finset.univ.val.map y).map fun t => Polynomial.X - Polynomial.C t).prod := by
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j hj
  have he := tupleEsymm_eq_of_powerSums_eq x y hcoeff hpowers
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  change (Finset.univ.val.map x).esymm j = (Finset.univ.val.map y).esymm j at he
  rw [he]

/-- The first `k` power sums determine the multiset of the `k` coordinates. -/
theorem multiset_eq_of_powerSums_eq {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} (x y : Fin k → R)
    (hcoeff : ∀ j : ℕ, 1 ≤ j → j ≤ k → (j : R) ≠ 0)
    (hpowers : ∀ j : ℕ, 1 ≤ j → j ≤ k → (∑ i, x i ^ j) = ∑ i, y i ^ j) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  have h := congrArg Polynomial.roots
    (prod_X_sub_C_eq_of_powerSums_eq x y hcoeff hpowers)
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using h

/-- For distinct coordinates, every tuple with equal first power
sums is a permutation of the original tuple. -/
theorem exists_perm_of_powerSums_eq {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} (x y : Fin k → R) (hx : Function.Injective x)
    (hcoeff : ∀ j : ℕ, 1 ≤ j → j ≤ k → (j : R) ≠ 0)
    (hpowers : ∀ j : ℕ, 1 ≤ j → j ≤ k → (∑ i, x i ^ j) = ∑ i, y i ^ j) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, y i = x (σ i) := by
  classical
  have hmul := multiset_eq_of_powerSums_eq x y hcoeff hpowers
  have hy : Function.Injective y := by
    apply Fintype.nodup_map_univ_iff_injective.mp
    rw [← hmul]
    exact Fintype.nodup_map_univ_iff_injective.mpr hx
  have hmem (i : Fin k) : ∃ j : Fin k, x j = y i := by
    have hi : y i ∈ Finset.univ.val.map x := by
      rw [hmul]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hi
    exact ⟨j, hj⟩
  choose f hf using hmem
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply hy
    rw [← hf i, ← hf j, hij]
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f
    ⟨hf_inj, Finite.surjective_of_injective hf_inj⟩
  exact ⟨σ, fun i => (hf i).symm⟩

/-- Special case over the residue field: `p > k` suffices. -/
theorem exists_perm_of_powerSums_eq_mod_prime {p k : ℕ}
    (hp : p.Prime) (hk : k < p) (x y : Fin k → ZMod p)
    (hx : Function.Injective x)
    (hmom : ∀ j : Fin k, powerSum x j.val = powerSum y j.val) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, y i = x (σ i) := by
  let : Fact p.Prime := ⟨hp⟩
  apply exists_perm_of_powerSums_eq x y hx
  · intro j hj1 hjk hzero
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      ((ZMod.natCast_eq_zero_iff j p).mp hzero)
  · intro j hj1 hjk
    have hj : j - 1 < k := by omega
    simpa [powerSum, Nat.sub_add_cancel hj1] using hmom ⟨j - 1, hj⟩

/-- Permuting the coordinates leaves every power sum unchanged. -/
theorem powerSum_comp_perm {R : Type*} [CommSemiring R] {k : ℕ}
    (x : Fin k → R) (σ : Equiv.Perm (Fin k)) (j : ℕ) :
    powerSum (fun i => x (σ i)) j = powerSum x j := by
  exact Equiv.sum_comp σ (fun i => x i ^ (j + 1))

/-- The full nonsingular moment fiber is a permutation orbit
modulo every prime power. Newton gives the permutation modulo `p`;
unique lifting transports it to `p^b`. -/
theorem exists_perm_of_powerSums_modEq {p k b : ℕ}
    (hp : p.Prime) (hk : k < p) (hb : 1 ≤ b) (x y : Fin k → ℤ)
    (hx : Function.Injective (fun i => (x i : ZMod p)))
    (hmom : ∀ j : Fin k,
      powerSum x j.val ≡ powerSum y j.val [ZMOD (p : ℤ) ^ b]) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, y i ≡ x (σ i) [ZMOD (p : ℤ) ^ b] := by
  have hred (j : Fin k) :
      powerSum (fun i => (x i : ZMod p)) j.val =
        powerSum (fun i => (y i : ZMod p)) j.val := by
    have hmod : powerSum x j.val ≡ powerSum y j.val [ZMOD (p : ℤ)] :=
      (hmom j).of_dvd (by simpa using pow_dvd_pow (p : ℤ) hb)
    have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
    simpa [powerSum] using hz
  obtain ⟨σ, hσ⟩ := exists_perm_of_powerSums_eq_mod_prime hp hk
    (fun i => (x i : ZMod p)) (fun i => (y i : ZMod p)) hx hred
  have hlift := powerSums_modEq_uniqueLift_all hp hk b
    (fun i => x (σ i)) y (hx.comp σ.injective)
    (fun i => (ZMod.intCast_eq_intCast_iff _ _ p).mp (hσ i).symm)
    (fun j => by simpa only [powerSum_comp_perm] using hmom j)
  exact ⟨σ, fun i => (hlift i).symm⟩

end LambertDigits.Primes.ShortSums
