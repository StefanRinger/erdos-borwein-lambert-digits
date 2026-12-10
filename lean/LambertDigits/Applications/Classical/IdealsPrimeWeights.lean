import LambertDigits.Applications.Classical.IdealsArithmetic
import LambertDigits.Applications.Classical.WeightedVectorsDefinitions
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-!
# Actual prime ideals, inertia degrees, and the finite exceptional set

Every index is an actual prime ideal above the rational prime ideal.
The weights are their Mathlib inertia degrees. Positivity, the degree
bound, Galois constancy, and unramifiedness outside the discriminant are
connected to existing Mathlib theorems.
-/

noncomputable section
open Finset
open scoped BigOperators NumberField Classical
universe u

namespace LambertDigits.Applications.Classical

variable (K : Type u) [Field K] [NumberField K]

abbrev IdealPrimesAbove (p : ℕ) :=
  (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)

noncomputable instance idealPrimesAbove_fintype (p : ℕ) : Fintype (IdealPrimesAbove K p) :=
  (Algebra.QuasiFinite.finite_primesOver (R := ℤ) (S := 𝓞 K)
    (Ideal.span {(p : ℤ)})).fintype

def idealPrimeNumber (p : ℕ) : ℕ := Fintype.card (IdealPrimesAbove K p)

def idealPrimeEnumeration (p : ℕ) : Fin (idealPrimeNumber K p) ≃ IdealPrimesAbove K p :=
  (Fintype.equivFin (IdealPrimesAbove K p)).symm

def idealPrimeWeight (p : ℕ) (P : IdealPrimesAbove K p) : ℕ := P.1.inertiaDeg ℤ

def idealPrimeWeights (p : ℕ) : Fin (idealPrimeNumber K p) → ℕ :=
  fun i => idealPrimeWeight K p (idealPrimeEnumeration K p i)

theorem idealPrimeWeight_pos (p : ℕ) (P : IdealPrimesAbove K p) :
    0 < idealPrimeWeight K p P := Ideal.inertiaDeg_pos P.1 ℤ

theorem idealPrimeWeights_pos (p : ℕ) (i : Fin (idealPrimeNumber K p)) :
    0 < idealPrimeWeights K p i := idealPrimeWeight_pos K p _

theorem idealPrimeNorm_eq (p : ℕ) (P : IdealPrimesAbove K p) :
    P.1.absNorm = p ^ idealPrimeWeight K p P := (Ideal.pow_inertiaDeg p P.1).symm

private theorem rational_prime_isPrime {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsPrime := by
  exact (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)

theorem idealPrimeNumber_pos {p : ℕ} (hp : p.Prime) : 0 < idealPrimeNumber K p := by
  letI : (Ideal.span {(p : ℤ)}).IsPrime := rational_prime_isPrime hp
  exact Fintype.card_pos_iff.mpr inferInstance

theorem idealPrime_ne_bot {p : ℕ} (hp : p.Prime) (P : IdealPrimesAbove K p) : P.1 ≠ ⊥ := by
  apply Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (P := P.1)
  exact Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)

theorem idealPrimeWeight_sum_le {p : ℕ} (hp : p.Prime) :
    (∑ P : IdealPrimesAbove K p, idealPrimeWeight K p P) ≤ Module.finrank ℚ K := by
  letI : (Ideal.span {(p : ℤ)}).IsPrime := rational_prime_isPrime hp
  calc
    (∑ P : IdealPrimesAbove K p, idealPrimeWeight K p P) ≤
        ∑ P : IdealPrimesAbove K p, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
      apply Finset.sum_le_sum
      intro P _hP
      exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos P.1 ℤ)
    _ = Module.finrank ℤ (𝓞 K) :=
      Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
    _ = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K

theorem idealPrimeWeights_sum_le {p : ℕ} (hp : p.Prime) :
    (∑ i, idealPrimeWeights K p i) ≤ Module.finrank ℚ K := by
  rw [show (∑ i, idealPrimeWeights K p i) =
      ∑ P : IdealPrimesAbove K p, idealPrimeWeight K p P from
    (idealPrimeEnumeration K p).sum_comp (idealPrimeWeight K p)]
  exact idealPrimeWeight_sum_le K hp

/-- The finite actual rational prime support of the absolute discriminant. -/
def idealRamifiedPrimes : Finset ℕ := (NumberField.discr K).natAbs.primeFactors

theorem idealRamifiedPrimes_prime {p : ℕ} (hp : p ∈ idealRamifiedPrimes K) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem idealPrime_ramification_eq_one {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ idealRamifiedPrimes K) (P : IdealPrimesAbove K p) :
    P.1.ramificationIdx ℤ = 1 := by
  have hnd : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro hd
    apply hnot
    exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hd,
      Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)⟩
  have hunr := (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).mp hnd
  exact hunr.ramificationIdx_eq_one
    (inferInstance : P.1.LiesOver (Ideal.span {(p : ℤ)}))

theorem idealPrimeWeight_sum_eq_of_unramified {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ idealRamifiedPrimes K) :
    (∑ P : IdealPrimesAbove K p, idealPrimeWeight K p P) = Module.finrank ℚ K := by
  letI : (Ideal.span {(p : ℤ)}).IsPrime := rational_prime_isPrime hp
  calc
    (∑ P : IdealPrimesAbove K p, idealPrimeWeight K p P) =
        ∑ P : IdealPrimesAbove K p, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
      apply Finset.sum_congr rfl
      intro P _hP
      rw [idealPrime_ramification_eq_one K hp hnot, one_mul]
      rfl
    _ = Module.finrank ℤ (𝓞 K) :=
      Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
    _ = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K

theorem idealPrimeWeights_sum_eq_of_unramified {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ idealRamifiedPrimes K) :
    (∑ i, idealPrimeWeights K p i) = Module.finrank ℚ K := by
  calc
    (∑ i, idealPrimeWeights K p i) =
        ∑ P : IdealPrimesAbove K p, idealPrimeWeight K p P :=
      (idealPrimeEnumeration K p).sum_comp (idealPrimeWeight K p)
    _ = Module.finrank ℚ K := idealPrimeWeight_sum_eq_of_unramified K hp hnot

theorem idealPrimeWeight_eq_of_galois [IsGalois ℚ K] (p : ℕ)
    (P Q : IdealPrimesAbove K p) : idealPrimeWeight K p P = idealPrimeWeight K p Q := by
  letI : MulSemiringAction Gal(K/ℚ) (𝓞 K) :=
    IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  letI : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  exact Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) P.1 Q.1 Gal(K/ℚ)

theorem idealPrimeWeights_galois_constant [IsGalois ℚ K] {p : ℕ} (hp : p.Prime) :
    ∃ f : ℕ, 0 < f ∧ ∀ i, idealPrimeWeights K p i = f := by
  let i : Fin (idealPrimeNumber K p) := ⟨0, idealPrimeNumber_pos K hp⟩
  refine ⟨idealPrimeWeights K p i, idealPrimeWeights_pos K p i, ?_⟩
  intro j
  exact idealPrimeWeight_eq_of_galois K p _ _

theorem idealPrimeWeights_galois_unramified [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ idealRamifiedPrimes K) :
    ∃ f : ℕ, 0 < f ∧ (∀ i, idealPrimeWeights K p i = f) ∧
      idealPrimeNumber K p * f = Module.finrank ℚ K := by
  obtain ⟨f, hf, heq⟩ := idealPrimeWeights_galois_constant K hp
  refine ⟨f, hf, heq, ?_⟩
  have hh := idealPrimeWeights_sum_eq_of_unramified K hp hnot
  simpa only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id] using hh

#print axioms idealPrimeNorm_eq
#print axioms idealPrime_ne_bot
#print axioms idealPrimeWeights_pos
#print axioms idealPrimeWeights_sum_le
#print axioms idealPrime_ramification_eq_one
#print axioms idealPrimeWeights_sum_eq_of_unramified
#print axioms idealPrimeWeight_eq_of_galois
#print axioms idealPrimeWeights_galois_unramified

end LambertDigits.Applications.Classical
