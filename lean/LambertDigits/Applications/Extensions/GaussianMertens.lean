

import LambertDigits.Applications.Extensions.Assumptions
import LambertDigits.Applications.Extensions.GaussianPrimeAlgebra
import LambertDigits.Applications.Extensions.PrimeAbelReverse
import LambertDigits.Applications.Classical.IdealsMertens

noncomputable section
open Finset Filter LambertDigits.Applications.Classical
open scoped BigOperators Classical Topology NumberField
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Applications.Extensions

/-- Paper: prime:modfour (Equation (the corresponding statement)), the existing Gaussian Euler
product/pole theorem gives the exact prime Abel coefficient one half.
-/
theorem modFourOnePrimeAbelBound :
    LambertDigits.Applications.Classical.PrimeAbelBound {p : ℕ | p.Prime ∧ p % 4 = 1} (1 / 2) := by
  have h := idealCompletelySplitPrimes_primeAbelBound GaussianNumberField
  simpa only [gaussianCompletelySplitPrimes, gaussianNumberField_finrank, Nat.cast_ofNat] using h

/-- Paper: prime:modfour (Equation (the corresponding statement)), the exact prime-series
partition, with the single omitted rational prime two kept explicitly.
-/
theorem modFourPrimeSeriesPartition {s : ℝ} (hs : 1 < s) :
    LambertDigits.Applications.Classical.selectedPrimeDirichletSum {p : ℕ | p.Prime} s =
      LambertDigits.Applications.Classical.selectedPrimeDirichletSum {p : ℕ | p.Prime ∧ p % 4 = 1} s +
      LambertDigits.Applications.Classical.selectedPrimeDirichletSum modFourActivePrimes s + (2 : ℝ) ^ (-s) := by
  let f₂ : ℕ → ℝ := fun n => if n = 2 then (2 : ℝ) ^ (-s) else 0
  have hAll := LambertDigits.Applications.Classical.summable_selectedPrimeDirichletTerm {p : ℕ | p.Prime} hs
  have hOne := LambertDigits.Applications.Classical.summable_selectedPrimeDirichletTerm
    {p : ℕ | p.Prime ∧ p % 4 = 1} hs
  have hThree := LambertDigits.Applications.Classical.summable_selectedPrimeDirichletTerm modFourActivePrimes hs
  have hTwo : Summable f₂ := hAll.of_nonneg_of_le
    (fun n => by dsimp [f₂]; split_ifs <;> positivity) (by
      intro n
      by_cases hn : n = 2
      · subst n
        simp [f₂, LambertDigits.Applications.Classical.selectedPrimeDirichletTerm, Nat.prime_two]
      · simpa only [f₂, if_neg hn] using
          LambertDigits.Applications.Classical.selectedPrimeDirichletTerm_nonneg {p : ℕ | p.Prime} s n)
  have heq : LambertDigits.Applications.Classical.selectedPrimeDirichletTerm {p : ℕ | p.Prime} s =
      fun n => LambertDigits.Applications.Classical.selectedPrimeDirichletTerm
          {p : ℕ | p.Prime ∧ p % 4 = 1} s n +
        LambertDigits.Applications.Classical.selectedPrimeDirichletTerm modFourActivePrimes s n + f₂ n := by
    funext n
    by_cases hp : n.Prime
    · rcases hp.eq_two_or_odd with rfl | hodd
      · simp [LambertDigits.Applications.Classical.selectedPrimeDirichletTerm, modFourActivePrimes, f₂,
          Nat.prime_two]
      · have hcases : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases hcases with h1 | h3
        · simp [LambertDigits.Applications.Classical.selectedPrimeDirichletTerm, modFourActivePrimes,
            f₂, hp, h1, show n % 4 ≠ 3 by omega, show n ≠ 2 by omega]
        · simp [LambertDigits.Applications.Classical.selectedPrimeDirichletTerm, modFourActivePrimes,
            f₂, hp, h3, show n % 4 ≠ 1 by omega, show n ≠ 2 by omega]
    · have hn2 : n ≠ 2 := by intro hh; subst n; exact hp Nat.prime_two
      simp [LambertDigits.Applications.Classical.selectedPrimeDirichletTerm, modFourActivePrimes, f₂, hp, hn2]
  have ht : (∑' n : ℕ, f₂ n) = (2 : ℝ) ^ (-s) := by simp [f₂]
  simp only [LambertDigits.Applications.Classical.selectedPrimeDirichletSum_eq_tsum]
  rw [heq, (hOne.add hThree).tsum_add hTwo, hOne.tsum_add hThree, ht]

/-- Paper: prime:modfour (Equation (the corresponding statement)), the exact named input
is discharged by the paper's Gaussian Euler-product route, including the
finite correction at two. The bounded error retains the finite correction at two.
-/
theorem modFourPrimeAbelBoundClosed : ModFourPrimeAbelBound := by
  obtain ⟨C₀, hC₀, hAll⟩ := allPrimesAbelBound
  obtain ⟨C₁, hC₁, hOne⟩ := modFourOnePrimeAbelBound
  refine ⟨C₀ + C₁ + 1, by positivity, ?_⟩
  filter_upwards [hAll, hOne, self_mem_nhdsWithin] with s ha h1 hs
  change 1 < s at hs
  have hsplit := modFourPrimeSeriesPartition hs
  have h2nonneg : 0 ≤ (2 : ℝ) ^ (-s) := Real.rpow_nonneg (by norm_num) _
  have h2le : (2 : ℝ) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hiden : LambertDigits.Applications.Classical.selectedPrimeDirichletSum modFourActivePrimes s -
      (1 / 2) * Real.log (1 / (s - 1)) =
      (LambertDigits.Applications.Classical.selectedPrimeDirichletSum {p : ℕ | p.Prime} s -
        Real.log (1 / (s - 1))) -
      (LambertDigits.Applications.Classical.selectedPrimeDirichletSum {p : ℕ | p.Prime ∧ p % 4 = 1} s -
        (1 / 2) * Real.log (1 / (s - 1))) - (2 : ℝ) ^ (-s) := by
    linarith
  rw [hiden]
  have hab := abs_sub
    (LambertDigits.Applications.Classical.selectedPrimeDirichletSum {p : ℕ | p.Prime} s - Real.log (1 / (s - 1)))
    (LambertDigits.Applications.Classical.selectedPrimeDirichletSum {p : ℕ | p.Prime ∧ p % 4 = 1} s -
      (1 / 2) * Real.log (1 / (s - 1)))
  have hc := abs_sub
    ((LambertDigits.Applications.Classical.selectedPrimeDirichletSum {p : ℕ | p.Prime} s - Real.log (1 / (s - 1))) -
      (LambertDigits.Applications.Classical.selectedPrimeDirichletSum {p : ℕ | p.Prime ∧ p % 4 = 1} s -
        (1 / 2) * Real.log (1 / (s - 1)))) ((2 : ℝ) ^ (-s))
  rw [abs_of_nonneg h2nonneg] at hc
  simp only [one_mul] at ha
  linarith

/-- Paper: prime:modfour (Equation (the corresponding statement)), both actual reciprocal-prime
prefixes have coefficient one half and bounded error on all real cutoffs.
-/
theorem modFourMertensBothClasses :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens {p : ℕ | p.Prime ∧ p % 4 = 1} (1 / 2) ∧
      LambertDigits.Resonance.ZeroBlocks.ActiveMertens modFourActivePrimes (1 / 2) :=
  ⟨LambertDigits.Applications.Classical.activeMertens_of_primeAbelBound _ _ modFourOnePrimeAbelBound,
    LambertDigits.Applications.Classical.activeMertens_of_primeAbelBound _ _ modFourPrimeAbelBoundClosed⟩

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.modFourOnePrimeAbelBound
#print axioms LambertDigits.Applications.Extensions.modFourPrimeSeriesPartition
#print axioms LambertDigits.Applications.Extensions.modFourPrimeAbelBoundClosed
#print axioms LambertDigits.Applications.Extensions.modFourMertensBothClasses
