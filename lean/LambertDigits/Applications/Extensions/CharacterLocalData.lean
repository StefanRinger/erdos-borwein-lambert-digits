
import LambertDigits.Applications.Extensions.Assumptions
import LambertDigits.Applications.Extensions.CharacterArithmetic
import LambertDigits.Pairs.Arithmetic.OriginalCellCounts
import LambertDigits.Pairs.Arithmetic.PairConditions
import LambertDigits.Resonance.ZeroBlocks.SupportDensityLimit
import LambertDigits.Applications.Classical.AbelMertens

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: rem:res-partial-scope (Remark G.5), the existing unconditional
Abel-to-cutoff adapter preserves the exact active set and density one half.
-/
theorem modFourActiveMertens (hAbel : ModFourPrimeAbelBound) :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens modFourActivePrimes (1 / 2) :=
  LambertDigits.Applications.Classical.activeMertens_of_primeAbelBound _ _ hAbel

/-- Paper: rem:res-partial-scope (Remark G.5), the literal local factors
for g(n)=4^Ω(n), with empty exceptional set and half activity.
-/
def modFourLocalFactors (hAbel : ModFourPrimeAbelBound) :
    LambertDigits.NumberFields.Galois.PartiallyActiveFactors (2 ^ 2) where
  two_le_a := by norm_num
  S₀ := ∅
  S₀_prime := by simp
  P₀ := modFourActivePrimes
  P₀_prime := fun _ hp => hp.1
  P₀_disjoint := by simp
  G := fun p v => if p % 4 = 3 then (4 : ℤ) ^ v else 1
  H := fun _ _ => 1
  G_zero := by intro p hp hS; simp
  G_one_active := by intro p hp; simp [hp.2]
  G_one_inactive := by
    intro p hp hS hP
    have h3 : p % 4 ≠ 3 := fun hh => hP ⟨hp, hh⟩
    simp [h3]
  H_zero := by simp
  K := 4
  two_le_K := by norm_num
  C := fun _ => 1
  one_le_C := by simp
  G_growth := by
    intro p hp hS v
    by_cases h3 : p % 4 = 3
    · simp [h3]
    · simpa [h3] using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) :
        (1 : ℝ) ≤ 4 ^ v)
  H_growth := by simp
  κ₀ := 1 / 2
  κ₀_pos := by norm_num
  active_mertens := modFourActiveMertens hAbel

/-- Paper: rem:res-partial-scope (Remark G.5), the actual partially
active data with c=t=2. The unit is identically one at every valuation.
-/
def modFourPureData (hAbel : ModFourPrimeAbelBound) :
    LambertDigits.NumberFields.Galois.PartiallyActiveData 2 2 where
  two_le_c := by norm_num
  one_le_t := by norm_num
  factors := modFourLocalFactors hAbel
  e := fun p v => if p % 4 = 3 then 2 * v else 0
  u := fun _ _ => 1
  factor := by
    intro p hp v
    by_cases h3 : p % 4 = 3
    · simp only [LambertDigits.NumberFields.Galois.PartiallyActiveFactors.localFactor, modFourLocalFactors,
        Finset.notMem_empty, if_false, h3, if_true, mul_one]
      rw [pow_mul]
      norm_num
    · simp [LambertDigits.NumberFields.Galois.PartiallyActiveFactors.localFactor, modFourLocalFactors, h3]
  zero := by
    intro p hp v hz
    by_cases h3 : p % 4 = 3 <;>
      simp [LambertDigits.NumberFields.Galois.PartiallyActiveFactors.localFactor, modFourLocalFactors, h3] at hz
  unit := by intro p hp v hz; simp
  ordinary_zero := by intro p hp hS; simp
  ordinary_one_active := by intro p hp; simp [hp.2]
  ordinary_one_inactive := by
    intro p hp hS hP
    have h3 : p % 4 ≠ 3 := fun hh => hP ⟨hp, hh⟩
    simp [h3]
  C := 2
  one_le_C := by norm_num
  exponent_ordinary := by
    intro p hp hS v
    by_cases h3 : p % 4 = 3 <;> simp [h3]
  exponent_exceptional := by simp [modFourLocalFactors]
  unit_growth := by
    intro p hp v
    norm_num only [Int.cast_one, abs_one]
    have hpow : (1 : ℝ) ≤ (1 + (v : ℝ)) ^ (2 : ℝ) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) v]) (by norm_num)
    nlinarith

/-- Paper: rem:res-partial-scope (Remark G.5), exact exponent of the
original coefficients, including all prime multiplicities.
-/
theorem modFourPureExponent (hAbel : ModFourPrimeAbelBound) (n : ℕ) :
    (modFourPureData hAbel).exponent n = 2 * modFourOmega n := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.exponent, modFourPureData, modFourLocalFactors,
    sum_empty, sdiff_empty, zero_add, modFourOmega, Finsupp.sum, mul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases h3 : p % 4 = 3 <;> simp [h3]

/-- Paper: rem:res-partial-scope (Remark G.5), the constructed
original coefficients are literally 4^Ω(n), not merely prime-value data.
-/
theorem modFourPureCoefficient (hAbel : ModFourPrimeAbelBound) (n : ℕ) :
    (modFourPureData hAbel).factors.coeff n = (4 : ℤ) ^ modFourOmega n := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveFactors.coeff, modFourPureData, modFourLocalFactors,
    prod_empty, sdiff_empty, one_mul]
  calc
    (∏ p ∈ n.factorization.support,
      if p % 4 = 3 then (4 : ℤ) ^ n.factorization p else 1) =
        ∏ p ∈ n.factorization.support,
          (4 : ℤ) ^ (if p % 4 = 3 then n.factorization p else 0) := by
      apply prod_congr rfl
      intro p hp
      by_cases h3 : p % 4 = 3 <;> simp [h3]
    _ = (4 : ℤ) ^ modFourOmega n := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl

/-- Paper: rem:res-partial-scope (Remark G.5), δ is exactly one for
the actual original coefficient sequence.
-/
theorem modFourPureSupportDensity (hAbel : ModFourPrimeAbelBound) :
    (modFourPureData hAbel).supportDensity = 1 := by
  apply LambertDigits.Resonance.ZeroBlocks.supportDensity_eq_one_of_nonzero
  intro n hn
  rw [modFourPureCoefficient]
  exact pow_ne_zero _ (by norm_num)

/-- Paper: rem:res-partial-scope (Remark G.5), every original source
has the actual mark one.
-/
theorem modFourPureUnit (hAbel : ModFourPrimeAbelBound) (n : ℕ) :
    (modFourPureData hAbel).unitMark n = 1 := by
  simp [LambertDigits.NumberFields.Galois.PartiallyActiveData.unitMark, modFourPureData, modFourLocalFactors]

/-- Paper: rem:res-partial-scope (Remark G.5), the precise original
integer height, with no truncation of subtraction at zero.
-/
theorem modFourPureHeight (hAbel : ModFourPrimeAbelBound) (n : ℕ) :
    (modFourPureData hAbel).height 1 n = modFourHeight n := by
  simp [LambertDigits.NumberFields.Galois.PartiallyActiveData.height, modFourPureExponent, modFourHeight]

/-- Paper: rem:res-partial-scope (Remark G.5), the original subcell
is zero at scale r=1.
-/
theorem modFourPureSubcell (hAbel : ModFourPrimeAbelBound) (n : ℕ) :
    (modFourPureData hAbel).subcell 1 n = 0 := by
  exact Nat.mod_one _

/-- The literal unit residue class at every positive window depth. -/
def modFourUnitClass (R : ℕ) (hR : 0 < R) : Fin ((2 ^ 1) ^ R) :=
  ⟨1, by
    have hh : (2 : ℕ) ^ 1 ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) hR
    norm_num only [pow_one] at hh ⊢
    omega⟩

/-- Paper: rem:res-partial-scope (Remark G.5), the original mark one
is represented by the same integer at every positive window depth.
-/
theorem modFourOneResidue (R : ℕ) (hR : 0 < R) :
    (1 : ℤ) % (((2 ^ 1) ^ R : ℕ) : ℤ) = 1 := by
  apply Int.emod_eq_of_lt (by norm_num)
  exact_mod_cast (modFourUnitClass R hR).isLt

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.modFourActiveMertens
#print axioms LambertDigits.Applications.Extensions.modFourPureExponent
#print axioms LambertDigits.Applications.Extensions.modFourPureCoefficient
#print axioms LambertDigits.Applications.Extensions.modFourPureSupportDensity
#print axioms LambertDigits.Applications.Extensions.modFourPureUnit
#print axioms LambertDigits.Applications.Extensions.modFourPureHeight
#print axioms LambertDigits.Applications.Extensions.modFourPureSubcell
#print axioms LambertDigits.Applications.Extensions.modFourOneResidue
