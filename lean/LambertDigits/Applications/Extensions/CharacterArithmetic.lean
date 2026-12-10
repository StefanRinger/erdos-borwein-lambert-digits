

import LambertDigits.Additive.Model.Definitions
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Data.Complex.Basic

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: rem:res-partial-scope (Remark G.5), the true character has
period four on the original integer arguments.
-/
theorem modFourCharacterPeriod (n : ℕ) :
    ZMod.χ₄ ((n + 4 : ℕ) : ZMod 4) = ZMod.χ₄ (n : ZMod 4) := by
  have hfour : (4 : ZMod 4) = 0 := by decide
  simp only [Nat.cast_add, Nat.cast_ofNat, hfour, add_zero]

/-- Paper: rem:res-partial-scope (Remark G.5), the exact four-step
correlation of the nonprincipal character, on every original source.
-/
theorem modFourCharacterCorrelation (n : ℕ) :
    ZMod.χ₄ (n : ZMod 4) * ZMod.χ₄ ((n + 4 : ℕ) : ZMod 4) =
      if n % 2 = 1 then (1 : ℤ) else 0 := by
  rw [modFourCharacterPeriod, ZMod.χ₄_nat_eq_if_mod_four]
  by_cases he : n % 2 = 0
  · have ho : n % 2 ≠ 1 := by omega
    simp [he, ho]
  · have ho : n % 2 = 1 := by omega
    by_cases h4 : n % 4 = 1 <;> simp [he, ho, h4]

/-- Paper: rem:res-partial-scope (Remark G.5), the same exact
correlation in the complex codomain of the AS hypotheses.
-/
theorem modFourComplexCharacterCorrelation (n : ℕ) :
    (ZMod.χ₄ (n : ZMod 4) : ℂ) * (ZMod.χ₄ ((n + 4 : ℕ) : ZMod 4) : ℂ) =
      if n % 2 = 1 then (1 : ℂ) else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) (modFourCharacterCorrelation n)
  simpa only [Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero] using h

/-- Paper: rem:res-partial-scope (Remark G.5), Ω on primes congruent
to three modulo four, with multiplicities; this is not the active ω proxy.
-/
def modFourOmega (n : ℕ) : ℕ :=
  n.factorization.sum fun p v => if p % 4 = 3 then v else 0

/-- Paper: rem:res-partial-scope (Remark G.5), coprime additivity of
the actual multiplicity count.
-/
theorem modFourOmegaAdditive : LambertDigits.Additive.Model.additive modFourOmega := by
  intro m n _ _ hmn
  unfold modFourOmega
  rw [Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.sum_add_index_of_disjoint
    (show Disjoint m.factorization.support n.factorization.support from
      hmn.disjoint_primeFactors) _

/-- Paper: rem:res-partial-scope (Remark G.5), exact local multiplicities.
-/
theorem modFourOmegaPrimePower {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    modFourOmega (p ^ v) = if p % 4 = 3 then v else 0 := by
  simp only [modFourOmega, Finsupp.sum, Nat.support_factorization,
    Nat.primeFactors_prime_pow (by omega : v ≠ 0) hp,
    sum_singleton, Nat.factorization_pow_self hp]

/-- Paper: rem:res-partial-scope (Remark G.5), the multiplicity-sensitive
factorization identity in Z/4Z for every odd original source.
-/
theorem modFourOddFactorization (n : ℕ) (hn : n % 2 = 1) :
    (n : ZMod 4) = (-1 : ZMod 4) ^ modFourOmega n := by
  have hnzero : n ≠ 0 := by omega
  have hprod :
      (∏ p ∈ n.factorization.support, (p : ZMod 4) ^ n.factorization p) = (n : ZMod 4) := by
    have h := congrArg (fun m : ℕ => (m : ZMod 4))
      (Nat.prod_factorization_pow_eq_self hnzero)
    simpa only [Finsupp.prod, Nat.cast_prod, Nat.cast_pow] using h
  calc
    (n : ZMod 4) = ∏ p ∈ n.factorization.support,
        (p : ZMod 4) ^ n.factorization p := hprod.symm
    _ = ∏ p ∈ n.factorization.support,
        (-1 : ZMod 4) ^ (if p % 4 = 3 then n.factorization p else 0) := by
      apply prod_congr rfl
      intro p hp
      have hpf : p ∈ n.primeFactors := by
        simpa only [Nat.support_factorization] using hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
      have hpodd : p % 2 = 1 := by
        by_contra heven
        have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := dvd_trans h2p hpn
        have hzero := Nat.mod_eq_zero_of_dvd h2n
        omega
      have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hcases with h1 | h3
      · have hpcast : (p : ZMod 4) = 1 := by
          calc
            (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
            _ = 1 := by rw [h1]; norm_num
        simp [h1, hpcast]
      · have hpcast : (p : ZMod 4) = -1 := by
          calc
            (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
            _ = -1 := by rw [h3]; decide
        simp [h3, hpcast]
    _ = (-1 : ZMod 4) ^ modFourOmega n := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl

/-- Paper: rem:res-partial-scope (Remark G.5), powers of -1 retain
the full exponent parity in the ring Z/4Z.
-/
theorem modFourNegOnePower (k : ℕ) :
    (-1 : ZMod 4) ^ k = 1 + 2 * (k : ZMod 4) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      (1 + 2 * (k : ZMod 4)) * (-1) =
          (1 + 2 * ((k : ZMod 4) + 1)) - 4 * ((k : ZMod 4) + 1) := by ring
      _ = 1 + 2 * ((k : ZMod 4) + 1) := by
        rw [show (4 : ZMod 4) = 0 from by decide, zero_mul, sub_zero]

/-- Paper: rem:res-partial-scope (Remark G.5), the literal congruence
n = 1 + 2 Ω_{p=3 mod 4}(n) modulo four for odd n, with multiplicities.
-/
theorem modFourOmegaOddCongruence (n : ℕ) (hn : n % 2 = 1) :
    (n : ℤ) % 4 = (1 + 2 * (modFourOmega n : ℤ)) % 4 := by
  have hz : ((n : ℤ) : ZMod 4) =
      ((1 + 2 * (modFourOmega n : ℤ) : ℤ) : ZMod 4) := by
    push_cast
    rw [modFourOddFactorization n hn, modFourNegOnePower]
  exact (ZMod.intCast_eq_intCast_iff' (n : ℤ) (1 + 2 * (modFourOmega n : ℤ)) 4).1 hz

/-- Paper: rem:res-partial-scope (Remark G.5), the actual integer height.
Natural truncated subtraction would change the original source fibers.
-/
def modFourHeight (n : ℕ) : ℤ := (n : ℤ) - 2 * (modFourOmega n : ℤ)

/-- Paper: rem:res-partial-scope (Remark G.5), arithmetic adapter from
the original factorization congruence to the missing class. The next theorem
discharges this generic adapter with the proved factorization identity.
-/
theorem modFourHeightMissingClassOfCongruence
    (hcongruence : ∀ n : ℕ, n % 2 = 1 →
      (n : ℤ) % 4 = (1 + 2 * (modFourOmega n : ℤ)) % 4) :
    ∀ n : ℕ, modFourHeight n % 4 ≠ 3 := by
  intro n
  unfold modFourHeight
  by_cases hn : n % 2 = 0
  · have hnZ : (n : ℤ) % 2 = 0 := by exact_mod_cast hn
    omega
  · have hc := hcongruence n (by omega)
    omega

/-- Paper: rem:res-partial-scope (Remark G.5), the actual height of
every original source misses the class three modulo four.
-/
theorem modFourHeightMissingClass (n : ℕ) : modFourHeight n % 4 ≠ 3 :=
  modFourHeightMissingClassOfCongruence modFourOmegaOddCongruence n

/-- Paper: rem:res-partial-scope (Remark G.5), every consecutive
four-window contains an actual height congruent to three modulo four.
-/
theorem fourConsecutiveContainThree (m : ℤ) :
    ∃ j : Fin 4, (m + (j.val : ℤ) + 1) % 4 = 3 := by
  have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · refine ⟨⟨2, by decide⟩, ?_⟩
    change (m + 2 + 1) % 4 = 3
    omega
  · refine ⟨⟨1, by decide⟩, ?_⟩
    change (m + 1 + 1) % 4 = 3
    omega
  · refine ⟨⟨0, by decide⟩, ?_⟩
    change (m + 0 + 1) % 4 = 3
    omega
  · refine ⟨⟨3, by decide⟩, ?_⟩
    change (m + 3 + 1) % 4 = 3
    omega

/-- Full positive-source multiplicity of an integer height. -/
def fullHeightMultiplicity (height : ℕ → ℤ) (m : ℤ) : ℕ :=
  Nat.card {n : ℕ // 0 < n ∧ height n = m}

/-- Paper: rem:res-partial-scope (Remark G.5), a missing residue forces
an identically empty cell in every four-window, before any limiting argument.
-/
theorem noFourFullFibersOfMissingResidue (height : ℕ → ℤ)
    (hmissing : ∀ n : ℕ, 0 < n → height n % 4 ≠ 3) (m : ℤ) :
    ∃ j : Fin 4, fullHeightMultiplicity height (m + (j.val : ℤ) + 1) = 0 := by
  obtain ⟨j, hj⟩ := fourConsecutiveContainThree m
  refine ⟨j, ?_⟩
  have hempty : IsEmpty {n : ℕ // 0 < n ∧ height n = m + (j.val : ℤ) + 1} := by
    constructor
    intro x
    exact hmissing x.val x.property.1 (x.property.2.symm ▸ hj)
  exact @Nat.card_of_isEmpty _ hempty

/-- Paper: rem:res-partial-scope (Remark G.5), an unconditional
four-window obstruction for the literal original multiplicities.
-/
theorem modFourNoFourFullFibers (m : ℤ) :
    ∃ j : Fin 4, fullHeightMultiplicity modFourHeight (m + (j.val : ℤ) + 1) = 0 :=
  noFourFullFibersOfMissingResidue modFourHeight (fun n _ => modFourHeightMissingClass n) m

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.modFourCharacterPeriod
#print axioms LambertDigits.Applications.Extensions.modFourCharacterCorrelation
#print axioms LambertDigits.Applications.Extensions.modFourComplexCharacterCorrelation
#print axioms LambertDigits.Applications.Extensions.modFourOmegaAdditive
#print axioms LambertDigits.Applications.Extensions.modFourOmegaPrimePower
#print axioms LambertDigits.Applications.Extensions.modFourOddFactorization
#print axioms LambertDigits.Applications.Extensions.modFourNegOnePower
#print axioms LambertDigits.Applications.Extensions.modFourOmegaOddCongruence
#print axioms LambertDigits.Applications.Extensions.modFourHeightMissingClassOfCongruence
#print axioms LambertDigits.Applications.Extensions.modFourHeightMissingClass
#print axioms LambertDigits.Applications.Extensions.fourConsecutiveContainThree
#print axioms LambertDigits.Applications.Extensions.noFourFullFibersOfMissingResidue
#print axioms LambertDigits.Applications.Extensions.modFourNoFourFullFibers
