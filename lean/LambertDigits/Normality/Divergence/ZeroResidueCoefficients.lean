import LambertDigits.Normality.Divergence.ZeroCoefficientFactorization
import LambertDigits.Normality.Divergence.ZeroSupportArithmetic
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.ResidueClassesCollection

/-! # Actual residue data for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
def residueGamma {a : ℕ} (d : MStarDataDiv a) (w b : ℕ) : ℕ :=
  ((w.primesLE).filter (fun p => p ∈ d.P₀ ∧
    cappedValuation p (supportExponent w p) b = 1)).card

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
def residueUnit {a : ℕ} (d : MStarDataDiv a) (w b : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (cappedValuation p (supportExponent w p) b)) *
    ∏ p ∈ (w.primesLE \ d.S₀).filter
      (fun p => 2 ≤ cappedValuation p (supportExponent w p) b),
      (d.G p (cappedValuation p (supportExponent w p) b) : ℤ)

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
def residueHeight {a : ℕ} (d : MStarDataDiv a) (c w b : ℕ) : ℕ :=
  if d.residueUnit w b ≠ 0 then
    ⌈Real.log |(d.residueUnit w b : ℝ)| / Real.log (c : ℝ)⌉₊ else 0

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem residueGamma_eq_of_modEq {a : ℕ} (d : MStarDataDiv a) {w b b' : ℕ}
    (hmod : Nat.ModEq (supportModulus w) b b') :
    d.residueGamma w b = d.residueGamma w b' := by
  unfold residueGamma
  congr 1
  apply filter_congr
  intro p hp
  rw [cappedValuation_eq_of_modEq (supportExponent_power_dvd hp) hmod]

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem residueUnit_eq_of_modEq {a : ℕ} (d : MStarDataDiv a) {w b b' : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) (hmod : Nat.ModEq (supportModulus w) b b') :
    d.residueUnit w b = d.residueUnit w b' := by
  unfold residueUnit
  rw [prod_filter, prod_filter]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have hpw : p ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hS p hp, d.S₀_prime p hp⟩
    rw [cappedValuation_eq_of_modEq (supportExponent_power_dvd hpw) hmod]
  · apply prod_congr rfl
    intro p hp
    rw [cappedValuation_eq_of_modEq (supportExponent_power_dvd (mem_sdiff.mp hp).1) hmod]

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem residueHeight_eq_of_modEq {a : ℕ} (d : MStarDataDiv a) {w b b' : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) (hmod : Nat.ModEq (supportModulus w) b b') (c : ℕ) :
    d.residueHeight c w b = d.residueHeight c w b' := by
  simp only [residueHeight, d.residueUnit_eq_of_modEq hS hmod]

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem residueUnit_ne_zero_iff_truncatedSupport {a : ℕ} (d : MStarDataDiv a)
    {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w) (b : ℕ) :
    d.residueUnit w b ≠ 0 ↔ truncatedSupport d w b := by
  unfold residueUnit truncatedSupport
  rw [mul_ne_zero_iff]
  constructor
  · rintro ⟨hH, hG⟩ p hp
    by_cases hpS : p ∈ d.S₀
    · simpa only [localFactor, if_pos hpS] using prod_ne_zero_iff.mp hH p hpS
    · by_cases hv : 2 ≤ cappedValuation p (supportExponent w p) b
      · simpa only [localFactor, if_neg hpS] using
          prod_ne_zero_iff.mp hG p (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp, hpS⟩, hv⟩)
      · have hv01 : cappedValuation p (supportExponent w p) b = 0 ∨
            cappedValuation p (supportExponent w p) b = 1 := by omega
        obtain hv0 | hv1 := hv01
        · rw [hv0]
          exact d.localFactor_zero_ne_zero (Nat.prime_of_mem_primesLE hp)
        · rw [hv1]
          exact d.localFactor_one_ne_zero (Nat.prime_of_mem_primesLE hp) hpS
  · intro h
    constructor
    · apply prod_ne_zero_iff.mpr
      intro p hp
      have hpw : p ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hS p hp, d.S₀_prime p hp⟩
      simpa only [localFactor, if_pos hp] using h p hpw
    · apply prod_ne_zero_iff.mpr
      intro p hp
      have hp' := mem_sdiff.mp (mem_filter.mp hp).1
      simpa only [localFactor, if_neg hp'.2] using h p hp'.1

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem residueUnit_eq_coefficientUnit {a : ℕ} (d : MStarDataDiv a) {w m : ℕ}
    (hm : 0 < m) (hS : ∀ p ∈ d.S₀, p ≤ w) (hreg : regularSite w m) :
    d.residueUnit w m = d.coefficientUnit m := by
  have hval : ∀ p ∈ w.primesLE,
      cappedValuation p (supportExponent w p) m = m.factorization p :=
    fun p hp => regularSite_cappedValuation hm hreg hp
  have hprod : (∏ p ∈ (w.primesLE \ d.S₀).filter
      (fun p => 2 ≤ cappedValuation p (supportExponent w p) m),
        (d.G p (cappedValuation p (supportExponent w p) m) : ℤ)) =
      ∏ p ∈ (w.primesLE \ d.S₀).filter (fun p => 2 ≤ m.factorization p),
        (d.G p (m.factorization p) : ℤ) := by
    rw [prod_filter, prod_filter]
    apply prod_congr rfl
    intro p hp
    rw [hval p (mem_sdiff.mp hp).1]
  have hset : (w.primesLE \ d.S₀).filter (fun p => 2 ≤ m.factorization p) =
      (m.factorization.support \ d.S₀).filter (fun p => 2 ≤ m.factorization p) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpbase, hv⟩ := mem_filter.mp hp
      obtain ⟨hpw, hpS⟩ := mem_sdiff.mp hpbase
      exact mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨Finsupp.mem_support_iff.mpr (by omega), hpS⟩, hv⟩
    · intro hp
      obtain ⟨hpbase, hv⟩ := mem_filter.mp hp
      obtain ⟨hpsupp, hpS⟩ := mem_sdiff.mp hpbase
      have hprime : p.Prime := by
        apply Nat.prime_of_mem_primeFactors
        simpa only [Nat.support_factorization] using hpsupp
      have hpw : p ≤ w := regularSite_repeatedPrime_le hm hreg hprime hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hpw, hprime⟩, hpS⟩, hv⟩
  unfold residueUnit coefficientUnit
  rw [hprod, hset]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [hval p (Nat.mem_primesLE.mpr ⟨hS p hp, d.S₀_prime p hp⟩)]

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem mem_simpleActivePrimes {a : ℕ} (d : MStarDataDiv a) {m p : ℕ} :
    p ∈ d.simpleActivePrimes m ↔
      p ∈ m.factorization.support ∧ p ∈ d.P₀ ∧ m.factorization p = 1 := by
  change p ∈ (m.factorization.support \ d.S₀).filter
    (fun p => p ∈ d.P₀ ∧ m.factorization p = 1) ↔ _
  constructor
  · intro hp
    obtain ⟨hs, hP, hv⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_sdiff.mp hs).1, hP, hv⟩
  · rintro ⟨hs, hP, hv⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hs, d.P₀_disjoint p hP⟩, hP, hv⟩

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem residueGamma_eq_smallActive {a : ℕ} (d : MStarDataDiv a) {w m : ℕ}
    (hm : 0 < m) (hreg : regularSite w m) :
    d.residueGamma w m = ((d.simpleActivePrimes m).filter (fun p => p ≤ w)).card := by
  unfold residueGamma
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨hpw, hP, hv⟩ := mem_filter.mp hp
    rw [regularSite_cappedValuation hm hreg hpw] at hv
    apply mem_filter.mpr
    refine ⟨d.mem_simpleActivePrimes.mpr ⟨?_, hP, hv⟩, (Nat.mem_primesLE.mp hpw).1⟩
    exact Finsupp.mem_support_iff.mpr (by omega)
  · intro hp
    obtain ⟨hsimple, hpw⟩ := mem_filter.mp hp
    obtain ⟨hsupp, hP, hv⟩ := d.mem_simpleActivePrimes.mp hsimple
    have hpP : p ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hpw, d.P₀_prime p hP⟩
    exact mem_filter.mpr ⟨hpP, hP, (regularSite_cappedValuation hm hreg hpP).trans hv⟩

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem coeff_ne_zero_iff_residueUnit {a : ℕ} (d : MStarDataDiv a) {w m : ℕ}
    (hm : 0 < m) (hS : ∀ p ∈ d.S₀, p ≤ w) (hreg : regularSite w m) :
    d.coeff m ≠ 0 ↔ d.residueUnit w m ≠ 0 := by
  rw [d.residueUnit_eq_coefficientUnit hm hS hreg]
  exact d.coeff_ne_zero_iff_unit m

#check @residueGamma
#print axioms residueGamma
#check @residueUnit
#print axioms residueUnit
#check @residueHeight
#print axioms residueHeight
#check @residueGamma_eq_of_modEq
#print axioms residueGamma_eq_of_modEq
#check @residueUnit_eq_of_modEq
#print axioms residueUnit_eq_of_modEq
#check @residueHeight_eq_of_modEq
#print axioms residueHeight_eq_of_modEq
#check @residueUnit_ne_zero_iff_truncatedSupport
#print axioms residueUnit_ne_zero_iff_truncatedSupport
#check @residueUnit_eq_coefficientUnit
#print axioms residueUnit_eq_coefficientUnit
#check @mem_simpleActivePrimes
#print axioms mem_simpleActivePrimes
#check @residueGamma_eq_smallActive
#print axioms residueGamma_eq_smallActive
#check @coeff_ne_zero_iff_residueUnit
#print axioms coeff_ne_zero_iff_residueUnit

end MStarDataDiv
end LambertDigits.Normality.Divergence
