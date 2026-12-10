import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.LocalAtoms
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Profile

/-!
# Counting the actual product-truncated exact patterns

Prime factorization makes the product map injective on square-free cores.
Thus a product cutoff D allows at most floor(D) cores, rather than an
unspecified pattern-count input.  The multipoint remainder is then bounded
by the literal shift and cutoff sizes.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem primeProduct_pos {P d : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hd : d ⊆ P) :
    0 < primeProduct d := by
  apply prod_pos
  intro p hp
  exact (hP p (hd hp)).pos

theorem primeProduct_inj_on_subsets {P d e : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hd : d ⊆ P) (he : e ⊆ P)
    (hprod : primeProduct d = primeProduct e) : d = e := by
  have hdpf : (primeProduct d).primeFactors = d :=
    Nat.primeFactors_prod (fun p hp => hP p (hd hp))
  have hepf : (primeProduct e).primeFactors = e :=
    Nat.primeFactors_prod (fun p hp => hP p (he hp))
  rw [← hdpf, ← hepf, hprod]

theorem family_card_le_product_cutoff (P : Finset ℕ) (F : Finset (Finset ℕ)) (D : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hF : ∀ d ∈ F, d ⊆ P)
    (hcut : ∀ d ∈ F, primeProduct d ≤ D) : F.card ≤ D := by
  have hc : F.card ≤ (Ioc 0 D).card := card_le_card_of_injOn primeProduct
    (by
      intro d hd
      exact mem_Ioc.mpr ⟨primeProduct_pos hP (hF d hd), hcut d hd⟩)
    (by
      intro d hd e he heq
      exact primeProduct_inj_on_subsets hP (hF d hd) (hF e he) heq)
  simpa only [Nat.card_Ioc, Nat.sub_zero] using hc

theorem truncatedCardFamily_card_le_floor (P : Finset ℕ) (k : ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    (truncatedCardFamily P k D).card ≤ ⌊D⌋₊ := by
  apply family_card_le_product_cutoff P _ _ hP
  · intro d hd
    exact (mem_truncatedCardFamily.mp hd).1
  · intro d hd
    exact Nat.le_floor (mem_truncatedCardFamily.mp hd).2.2

theorem piFamily_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Finset (Finset ℕ)) (D : ℕ) (hF : ∀ i, (F i).card ≤ D) :
    (Fintype.piFinset F).card ≤ D ^ Fintype.card ι := by
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : ι, D := prod_le_prod₀ (fun i hi => Nat.zero_le _) (fun i hi => hF i)
    _ = _ := by simp

namespace ArithmeticSieveData

theorem patternCount_le (S : ArithmeticSieveData) (r D : ℕ)
    (hcut : ∀ j ∈ S.shifts, (S.family j).card ≤ D) :
    S.patternCount r ≤ S.shifts.card.choose r * D ^ r := by
  unfold patternCount admissiblePatternCount
  calc
    _ ≤ ∑ _u ∈ S.shifts.powersetCard r, D ^ r := by
      apply sum_le_sum
      intro u hu
      have hsub := (mem_powersetCard.mp hu).1
      have hc := (mem_powersetCard.mp hu).2
      have hp := piFamily_card_le (fun (j : u) => S.family j) D
        (fun j => hcut j (hsub j.property))
      have hcard : Fintype.card u = r := by simpa only [Fintype.card_coe] using hc
      rw [hcard] at hp
      exact (card_filter_le _ _).trans hp
    _ = _ := by simp only [sum_const, smul_eq_mul, card_powersetCard]

theorem patternCount_le_pow (S : ArithmeticSieveData) (r D : ℕ)
    (hcut : ∀ j ∈ S.shifts, (S.family j).card ≤ D) :
    S.patternCount r ≤ (S.shifts.card * D) ^ r := by
  calc
    _ ≤ S.shifts.card.choose r * D ^ r := S.patternCount_le r D hcut
    _ ≤ S.shifts.card ^ r * D ^ r := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    _ = _ := (mul_pow _ _ _).symm

theorem patternCount_le_product_cutoff (S : ArithmeticSieveData) (r D : ℕ)
    (hcut : ∀ j ∈ S.shifts, ∀ d ∈ S.family j, primeProduct d ≤ D) :
    S.patternCount r ≤ (S.shifts.card * D) ^ r := by
  apply S.patternCount_le_pow r D
  intro j hj
  exact family_card_le_product_cutoff S.primes (S.family j) D S.prime_mem
    (S.family_subset j hj) (hcut j hj)

end ArithmeticSieveData

end LambertDigits.Digits.Foundation.Resonant
