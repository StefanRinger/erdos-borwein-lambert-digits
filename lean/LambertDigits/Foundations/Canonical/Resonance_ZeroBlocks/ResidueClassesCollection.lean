import LambertDigits.Resonance.ZeroBlocks.Regularity
import LambertDigits.Resonance.ZeroBlocks.CoefficientsDecomposition
import LambertDigits.Arithmetic.Model.Foundations
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import LambertDigits.Resonance.ZeroBlocks.Growth
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightMean
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupportDensityLocal
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightMaximal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LambertDigits.Resonance.ZeroBlocks.ResidueClassesProbability
import LambertDigits.Resonance.ZeroBlocks.SupportNaturalDensity

/-! # Residue-class and height estimates -/

/-! # The literal periodic coefficient data, Step 1

The functions gamma, upsilon and height use capped valuations, including
the zero residue. On a regular positive integer the capped values are the
actual valuations and upsilon equals the actual signed coefficient unit.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Resonance.ZeroBlocks

theorem regularSite_cappedValuation {w m : ℕ} (hm : 0 < m)
    (hreg : regularSite w m) {p : ℕ} (hp : p ∈ w.primesLE) :
    cappedValuation p (supportExponent w p) m = m.factorization p := by
  apply cappedValuation_eq_factorization (Nat.prime_of_mem_primesLE hp)
    (Nat.ne_of_gt hm) (supportExponent_pos w p)
  exact ((regularSite_iff_primePowers hm).mp hreg).1 p hp

theorem regularSite_large_valuation_le_one {w m p : ℕ} (hm : 0 < m)
    (hreg : regularSite w m) (hp : p.Prime) (hpw : w < p) :
    m.factorization p ≤ 1 := by
  have hnot := hreg.2 p hp hpw
  rw [hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)] at hnot
  omega

theorem regularSite_repeatedPrime_le {w m p : ℕ} (hm : 0 < m)
    (hreg : regularSite w m) (hp : p.Prime) (hv : 2 ≤ m.factorization p) : p ≤ w := by
  by_contra h
  have hsmall := regularSite_large_valuation_le_one hm hreg hp (Nat.lt_of_not_ge h)
  omega

namespace MStarData

/-- The number gamma of active small primes whose capped valuation is one. -/
def residueGamma {a : ℕ} (d : MStarData a) (w b : ℕ) : ℕ :=
  ((w.primesLE).filter (fun p => p ∈ d.P₀ ∧
    cappedValuation p (supportExponent w p) b = 1)).card

/-- The signed multiplier upsilon of the small-prime residue.
Every exceptional factor is retained, even at valuation zero. -/
def residueUnit {a : ℕ} (d : MStarData a) (w b : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (cappedValuation p (supportExponent w p) b)) *
    ∏ p ∈ (w.primesLE \ d.S₀).filter
      (fun p => 2 ≤ cappedValuation p (supportExponent w p) b),
      (d.G p (cappedValuation p (supportExponent w p) b) : ℤ)

/-- The nonnegative integral height from Step 1; it is zero off the support. -/
def residueHeight {a : ℕ} (d : MStarData a) (c w b : ℕ) : ℕ :=
  if d.residueUnit w b ≠ 0 then
    ⌈Real.log |(d.residueUnit w b : ℝ)| / Real.log (c : ℝ)⌉₊ else 0

theorem residueGamma_eq_of_modEq {a : ℕ} (d : MStarData a) {w b b' : ℕ}
    (hmod : Nat.ModEq (supportModulus w) b b') :
    d.residueGamma w b = d.residueGamma w b' := by
  unfold residueGamma
  congr 1
  apply filter_congr
  intro p hp
  rw [cappedValuation_eq_of_modEq (supportExponent_power_dvd hp) hmod]

theorem residueUnit_eq_of_modEq {a : ℕ} (d : MStarData a) {w b b' : ℕ}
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

theorem residueHeight_eq_of_modEq {a : ℕ} (d : MStarData a) {w b b' : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) (hmod : Nat.ModEq (supportModulus w) b b') (c : ℕ) :
    d.residueHeight c w b = d.residueHeight c w b' := by
  simp only [residueHeight, d.residueUnit_eq_of_modEq hS hmod]

/-- The residue multiplier has exactly the capped support predicate.
This holds at every residue, not only at regular positive integers. -/
theorem residueUnit_ne_zero_iff_truncatedSupport {a : ℕ} (d : MStarData a)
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

/-- On a regular positive site, the periodic multiplier is the actual one. -/
theorem residueUnit_eq_coefficientUnit {a : ℕ} (d : MStarData a) {w m : ℕ}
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

theorem mem_simpleActivePrimes {a : ℕ} (d : MStarData a) {m p : ℕ} :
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

/-- Gamma is exactly the small-prime part of the actual active exponent. -/
theorem residueGamma_eq_smallActive {a : ℕ} (d : MStarData a) {w m : ℕ}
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

/-- The coefficient's support at a regular positive site is literally the
nonvanishing of its periodic multiplier. -/
theorem coeff_ne_zero_iff_residueUnit {a : ℕ} (d : MStarData a) {w m : ℕ}
    (hm : 0 < m) (hS : ∀ p ∈ d.S₀, p ≤ w) (hreg : regularSite w m) :
    d.coeff m ≠ 0 ↔ d.residueUnit w m ≠ 0 := by
  rw [d.residueUnit_eq_coefficientUnit hm hS hreg]
  exact d.coeff_ne_zero_iff_unit m

end MStarData

#print axioms MStarData.residueUnit_eq_of_modEq
#print axioms MStarData.residueUnit_ne_zero_iff_truncatedSupport
#print axioms MStarData.residueUnit_eq_coefficientUnit
#print axioms MStarData.residueGamma_eq_smallActive

end LambertDigits.Resonance.ZeroBlocks

end 

/-!
# The actual active core and the exact regular-site factorization

The active exponent is partitioned into the periodic small-prime count,
the distinct-prime count of the literal core, and the count above `z`.
Large valuations are one because the site is regular.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Resonance.ZeroBlocks

/-- Every sieve prime above the cutoff is coprime to the actual CRT modulus. -/
theorem prime_coprime_supportModulus {p w : ℕ} (hp : p.Prime) (hpw : w < p) :
    Nat.Coprime p (supportModulus w) := by
  unfold supportModulus
  apply Nat.Coprime.prod_right
  intro q hq
  have hq' := Nat.mem_primesLE.mp hq
  exact ((Nat.coprime_primes hp hq'.2).mpr (by omega)).pow_right _

namespace MStarData

def activeCorePrimes {a : ℕ} (d : MStarData a) (w z m : ℕ) : Finset ℕ :=
  m.factorization.support.filter (fun p => p ∈ d.P₀ ∧ w < p ∧ p ≤ z)

def activeCore {a : ℕ} (d : MStarData a) (w z m : ℕ) : ℕ :=
  ∏ p ∈ d.activeCorePrimes w z m, p

def activeCoreCount {a : ℕ} (d : MStarData a) (w z m : ℕ) : ℕ :=
  (d.activeCorePrimes w z m).card

def upperActivePrimes {a : ℕ} (d : MStarData a) (z m : ℕ) : Finset ℕ :=
  m.factorization.support.filter (fun p => p ∈ d.P₀ ∧ z < p)

def upperActiveCount {a : ℕ} (d : MStarData a) (z m : ℕ) : ℕ :=
  (d.upperActivePrimes z m).card

theorem prime_of_mem_activeCorePrimes {a : ℕ} (d : MStarData a) {w z m p : ℕ}
    (hp : p ∈ d.activeCorePrimes w z m) : p.Prime :=
  d.P₀_prime p (mem_filter.mp hp).2.1

/-- The core is the product over the paper's actual active prime window. -/
theorem activeCorePrimes_eq_window_filter {a : ℕ} (d : MStarData a)
    {w z m : ℕ} (hm : 0 < m) :
    d.activeCorePrimes w z m =
      (z.primesLE.filter (fun p => p ∈ d.P₀ ∧ w < p)).filter (fun p => p ∣ m) := by
  ext p
  simp only [activeCorePrimes, mem_filter, Nat.mem_primesLE, Nat.support_factorization,
    Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hdiv⟩, hP, hpw, hpz⟩
    exact ⟨⟨⟨hpz, hp⟩, hP, hpw⟩, hdiv.1⟩
  · rintro ⟨⟨⟨hpz, hp⟩, hP, hpw⟩, hdiv⟩
    exact ⟨⟨hp, hdiv, Nat.ne_of_gt hm⟩, hP, hpw, hpz⟩

theorem activeCore_primeFactors {a : ℕ} (d : MStarData a) (w z m : ℕ) :
    (d.activeCore w z m).primeFactors = d.activeCorePrimes w z m := by
  apply Nat.primeFactors_prod
  exact fun p hp => d.prime_of_mem_activeCorePrimes hp

theorem activeCore_pos {a : ℕ} (d : MStarData a) (w z m : ℕ) :
    0 < d.activeCore w z m := by
  apply prod_pos
  exact fun p hp => (d.prime_of_mem_activeCorePrimes hp).pos

theorem activeCore_squarefree {a : ℕ} (d : MStarData a) (w z m : ℕ) :
    Squarefree (d.activeCore w z m) := by
  unfold activeCore
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (d.prime_of_mem_activeCorePrimes hp).squarefree)
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (d.prime_of_mem_activeCorePrimes hp)
    (d.prime_of_mem_activeCorePrimes hq)).mpr hpq

theorem activeCore_dvd {a : ℕ} (d : MStarData a) (w z m : ℕ) :
    d.activeCore w z m ∣ m := by
  have hsub : d.activeCorePrimes w z m ⊆ m.primeFactors := by
    intro p hp
    simpa only [Nat.support_factorization] using (mem_filter.mp hp).1
  exact (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans m.prod_primeFactors_dvd

theorem activeCore_coprime_supportModulus {a : ℕ} (d : MStarData a) (w z m : ℕ) :
    Nat.Coprime (d.activeCore w z m) (supportModulus w) := by
  apply Nat.Coprime.prod_left
  intro p hp
  exact prime_coprime_supportModulus (d.prime_of_mem_activeCorePrimes hp)
    (mem_filter.mp hp).2.2.1

/-- Distinct shifts below `w` cannot share a prime in their actual cores.
Thus the pairwise core-coprimality required by the relative sieve is proved
from the literal shift geometry. -/
theorem activeCore_coprime_of_shifts {a : ℕ} (d : MStarData a)
    {w z n j k : ℕ} (hj : j ≤ w) (hk : k ≤ w) (hjk : j ≠ k) :
    Nat.Coprime (d.activeCore w z (n + j)) (d.activeCore w z (n + k)) := by
  apply Nat.coprime_of_dvd
  intro p hp hpj hpk
  have hpCore : p ∈ d.activeCorePrimes w z (n + j) := by
    rw [← d.activeCore_primeFactors]
    exact hp.mem_primeFactors hpj (d.activeCore_pos w z (n + j)).ne'
  have hpw : w < p := (mem_filter.mp hpCore).2.2.1
  have hdivj : p ∣ n + j := hpj.trans (d.activeCore_dvd w z (n + j))
  have hdivk : p ∣ n + k := hpk.trans (d.activeCore_dvd w z (n + k))
  have hmod : Nat.ModEq p (n + j) (n + k) := by
    show (n + j) % p = (n + k) % p
    rw [Nat.mod_eq_zero_of_dvd hdivj, Nat.mod_eq_zero_of_dvd hdivk]
  have hshift : Nat.ModEq p j k := Nat.ModEq.add_left_cancel' n hmod
  exact hjk (hshift.eq_of_lt_of_lt (hj.trans_lt hpw) (hk.trans_lt hpw))

/-- The model's `K` is literally omega of the squarefree core. -/
theorem activeCoreCount_eq_omega {a : ℕ} (d : MStarData a) (w z m : ℕ) :
    d.activeCoreCount w z m = LambertDigits.Arithmetic.Model.omega (d.activeCore w z m) := by
  have hω (n : ℕ) : LambertDigits.Arithmetic.Model.omega n = n.primeFactors.card := by
    simp only [LambertDigits.Arithmetic.Model.omega, ArithmeticFunction.cardDistinctFactors_apply,
      Nat.primeFactors, List.card_toFinset]
  rw [hω, d.activeCore_primeFactors]
  rfl

private theorem simpleActive_of_large {a : ℕ} (d : MStarData a)
    {w m p : ℕ} (hm : 0 < m) (hreg : regularSite w m)
    (hsupp : p ∈ m.factorization.support) (hP : p ∈ d.P₀) (hpw : w < p) :
    p ∈ d.simpleActivePrimes m := by
  have hvpos : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
  have hvle := regularSite_large_valuation_le_one hm hreg (d.P₀_prime p hP) hpw
  exact d.mem_simpleActivePrimes.mpr ⟨hsupp, hP, by omega⟩

/-- Exact splitting of the actual active exponent into gamma, K and omega-plus. -/
theorem activeExponent_eq_gamma_core_upper {a : ℕ} (d : MStarData a)
    {w z m : ℕ} (hm : 0 < m) (hwz : w ≤ z) (hreg : regularSite w m) :
    d.activeExponent m =
      d.residueGamma w m + d.activeCoreCount w z m + d.upperActiveCount z m := by
  let T := (d.simpleActivePrimes m).filter (fun p => ¬p ≤ w)
  have hcore : T.filter (fun p => p ≤ z) = d.activeCorePrimes w z m := by
    ext p
    simp only [T, activeCorePrimes, mem_filter]
    constructor
    · rintro ⟨⟨hsimple, hpw⟩, hpz⟩
      obtain ⟨hsupp, hP, hv⟩ := d.mem_simpleActivePrimes.mp hsimple
      exact ⟨hsupp, hP, by omega, hpz⟩
    · rintro ⟨hsupp, hP, hpw, hpz⟩
      exact ⟨⟨simpleActive_of_large d hm hreg hsupp hP hpw, by omega⟩, hpz⟩
  have hupper : T.filter (fun p => ¬p ≤ z) = d.upperActivePrimes z m := by
    ext p
    simp only [T, upperActivePrimes, mem_filter]
    constructor
    · rintro ⟨⟨hsimple, hpw⟩, hpz⟩
      obtain ⟨hsupp, hP, hv⟩ := d.mem_simpleActivePrimes.mp hsimple
      exact ⟨hsupp, hP, by omega⟩
    · rintro ⟨hsupp, hP, hpz⟩
      have hpw : w < p := lt_of_le_of_lt hwz hpz
      exact ⟨⟨simpleActive_of_large d hm hreg hsupp hP hpw, by omega⟩, by omega⟩
  have hsplit₁ := card_filter_add_card_filter_not (s := d.simpleActivePrimes m) (fun p => p ≤ w)
  have hsplit₂ := card_filter_add_card_filter_not (s := T) (fun p => p ≤ z)
  calc
    _ = ((d.simpleActivePrimes m).filter (fun p => p ≤ w)).card + T.card := hsplit₁.symm
    _ = d.residueGamma w m +
        ((d.activeCorePrimes w z m).card + (d.upperActivePrimes z m).card) := by
      rw [← hsplit₂, hcore, hupper, ← d.residueGamma_eq_smallActive hm hreg]
    _ = _ := by unfold activeCoreCount upperActiveCount; omega

theorem coeff_eq_residueUnit_mul_pow {a : ℕ} (d : MStarData a)
    {w z m : ℕ} (hm : 0 < m) (hwz : w ≤ z)
    (hS : ∀ p ∈ d.S₀, p ≤ w) (hreg : regularSite w m) :
    d.coeff m = d.residueUnit w m * (a : ℤ) ^
      (d.residueGamma w m + d.activeCoreCount w z m + d.upperActiveCount z m) := by
  rw [d.coeff_eq_unit_mul_pow, d.residueUnit_eq_coefficientUnit hm hS hreg,
    d.activeExponent_eq_gamma_core_upper hm hwz hreg]

/-- The small-prime factors can be evaluated at the fixed residue `b`.
The core and the upper active-prime count remain the actual ones at `m`. -/
theorem coeff_eq_residueUnit_mul_pow_of_modEq {a : ℕ} (d : MStarData a)
    {w z m b : ℕ} (hm : 0 < m) (hwz : w ≤ z)
    (hS : ∀ p ∈ d.S₀, p ≤ w) (hreg : regularSite w m)
    (hmod : Nat.ModEq (supportModulus w) m b) :
    d.coeff m = d.residueUnit w b * (a : ℤ) ^
      (d.residueGamma w b + d.activeCoreCount w z m + d.upperActiveCount z m) := by
  rw [d.coeff_eq_residueUnit_mul_pow hm hwz hS hreg,
    d.residueUnit_eq_of_modEq hS hmod, d.residueGamma_eq_of_modEq hmod]

theorem coeff_resonant_real_regular {c r : ℕ} (d : MStarData (c ^ r))
    {w z m b : ℕ} (hm : 0 < m) (hwz : w ≤ z)
    (hS : ∀ p ∈ d.S₀, p ≤ w) (hreg : regularSite w m)
    (hmod : Nat.ModEq (supportModulus w) m b) :
    (d.coeff m : ℝ) = (d.residueUnit w b : ℝ) * (c : ℝ) ^
      (r * (d.residueGamma w b + d.activeCoreCount w z m + d.upperActiveCount z m)) := by
  rw [d.coeff_eq_residueUnit_mul_pow_of_modEq hm hwz hS hreg hmod]
  push_cast
  rw [pow_mul]

end MStarData

#print axioms MStarData.activeCoreCount_eq_omega
#print axioms prime_coprime_supportModulus
#print axioms MStarData.activeCore_coprime_of_shifts
#print axioms MStarData.activeExponent_eq_gamma_core_upper
#print axioms MStarData.coeff_eq_residueUnit_mul_pow_of_modEq
#print axioms MStarData.coeff_resonant_real_regular

end LambertDigits.Resonance.ZeroBlocks

end 

/-!
# The genuine remainder height, excluding ordinary simple primes

The exponent contains exceptional valuations and ordinary valuations at
least two. It is the sharp linear valuation statistic suitable for an
exponential moment; the full Omega statistic is not used here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
namespace MStarData

theorem one_le_C₀ {a : ℕ} (d : MStarData a) : 1 ≤ d.C₀ := by
  exact Finset.one_le_prod₀ (fun p hp => d.one_le_C p hp)

def restExponent {a : ℕ} (d : MStarData a) (m : ℕ) : ℕ :=
  (∑ p ∈ d.S₀, m.factorization p) +
    ∑ p ∈ (m.factorization.support \ d.S₀).filter
      (fun p => 2 ≤ m.factorization p), m.factorization p

def cappedRestExponent {a : ℕ} (d : MStarData a) (w b : ℕ) : ℕ :=
  (∑ p ∈ d.S₀, cappedValuation p (supportExponent w p) b) +
    ∑ p ∈ (w.primesLE \ d.S₀).filter
      (fun p => 2 ≤ cappedValuation p (supportExponent w p) b),
        cappedValuation p (supportExponent w p) b

private theorem localProduct_growth {a : ℕ} (d : MStarData a) (v : ℕ → ℕ)
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ p ∉ d.S₀) :
    |(((∏ p ∈ d.S₀, d.H p (v p)) * ∏ p ∈ F, (d.G p (v p) : ℤ) : ℤ) : ℝ)| ≤
      d.C₀ * d.K ^ ((∑ p ∈ d.S₀, v p) + ∑ p ∈ F, v p) := by
  have hK : 0 ≤ d.K := (by norm_num : (0 : ℝ) ≤ 2).trans d.two_le_K
  have hH : (∏ p ∈ d.S₀, |(d.H p (v p) : ℝ)|) ≤
      d.C₀ * d.K ^ (∑ p ∈ d.S₀, v p) := by
    calc
      _ ≤ ∏ p ∈ d.S₀, d.C p * d.K ^ v p := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro p hp
        exact d.H_growth p hp _
      _ = _ := by simp only [C₀, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hG : (∏ p ∈ F, (d.G p (v p) : ℝ)) ≤ d.K ^ (∑ p ∈ F, v p) := by
    calc
      _ ≤ ∏ p ∈ F, d.K ^ v p := by
        apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro p hp
        exact d.G_growth p (hF p hp).1 (hF p hp).2 _
      _ = _ := prod_pow_eq_pow_sum _ _ _
  have heq :
      |(((∏ p ∈ d.S₀, d.H p (v p)) * ∏ p ∈ F, (d.G p (v p) : ℤ) : ℤ) : ℝ)| =
        (∏ p ∈ d.S₀, |(d.H p (v p) : ℝ)|) * ∏ p ∈ F, (d.G p (v p) : ℝ) := by
    simp [abs_mul, Finset.abs_prod]
  rw [heq]
  calc
    _ ≤ (d.C₀ * d.K ^ (∑ p ∈ d.S₀, v p)) * d.K ^ (∑ p ∈ F, v p) :=
      mul_le_mul hH hG (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
        (mul_nonneg d.C₀_pos.le (pow_nonneg hK _))
    _ = _ := by rw [mul_assoc, ← pow_add]

theorem coefficientUnit_growth {a : ℕ} (d : MStarData a) (m : ℕ) :
    |(d.coefficientUnit m : ℝ)| ≤ d.C₀ * d.K ^ d.restExponent m := by
  apply localProduct_growth d (m.factorization) _
  intro p hp
  have hp' := mem_sdiff.mp (mem_filter.mp hp).1
  refine ⟨?_, hp'.2⟩
  apply Nat.prime_of_mem_primeFactors
  simpa only [Nat.support_factorization] using hp'.1

theorem residueUnit_growth {a : ℕ} (d : MStarData a) (w b : ℕ) :
    |(d.residueUnit w b : ℝ)| ≤ d.C₀ * d.K ^ d.cappedRestExponent w b := by
  apply localProduct_growth d (fun p => cappedValuation p (supportExponent w p) b) _
  intro p hp
  have hp' := mem_sdiff.mp (mem_filter.mp hp).1
  exact ⟨Nat.prime_of_mem_primesLE hp'.1, hp'.2⟩

/-- The integral height bounds the actual signed multiplier in absolute value. -/
theorem residueHeight_abs_bound {a c : ℕ} (d : MStarData a) (hc : 2 ≤ c)
    (w b : ℕ) : |(d.residueUnit w b : ℝ)| ≤ (c : ℝ) ^ d.residueHeight c w b := by
  have hcr : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hc0 : (0 : ℝ) < c := by linarith
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos hcr
  by_cases hu : d.residueUnit w b = 0
  · simp only [hu, Int.cast_zero, abs_zero]
    positivity
  have huReal : (d.residueUnit w b : ℝ) ≠ 0 := by exact_mod_cast hu
  have habs : 0 < |(d.residueUnit w b : ℝ)| := abs_pos.mpr huReal
  have hceil : Real.log |(d.residueUnit w b : ℝ)| / Real.log (c : ℝ) ≤
      (d.residueHeight c w b : ℝ) := by
    simp only [residueHeight, ne_eq, hu, not_false_eq_true, if_true]
    exact Nat.le_ceil _
  have hlog := (div_le_iff₀ hlogc).mp hceil
  calc
    _ = Real.exp (Real.log |(d.residueUnit w b : ℝ)|) := (Real.exp_log habs).symm
    _ ≤ Real.exp ((d.residueHeight c w b : ℝ) * Real.log (c : ℝ)) :=
      Real.exp_le_exp.mpr hlog
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hc0]
      congr 1
      ring

/-- The paper's logarithmic majorant, with the explicit extra one coming
from the integral ceiling. Ordinary valuation-one primes are absent. -/
theorem residueHeight_le_log_bound {a c : ℕ} (d : MStarData a) (hc : 2 ≤ c)
    (w b : ℕ) :
    (d.residueHeight c w b : ℝ) ≤
      1 + Real.log d.C₀ / Real.log (c : ℝ) +
        (Real.log d.K / Real.log (c : ℝ)) * d.cappedRestExponent w b := by
  have hcr : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos hcr
  have hC : 0 ≤ Real.log d.C₀ := Real.log_nonneg d.one_le_C₀
  have hK1 : 1 ≤ d.K := (by norm_num : (1 : ℝ) ≤ 2).trans d.two_le_K
  have hK : 0 ≤ Real.log d.K := Real.log_nonneg hK1
  have hmajorant : 0 ≤ Real.log d.C₀ / Real.log (c : ℝ) +
      (Real.log d.K / Real.log (c : ℝ)) * d.cappedRestExponent w b := by positivity
  by_cases hu : d.residueUnit w b = 0
  · simp only [residueHeight, hu, ne_eq, not_true_eq_false, if_false, Nat.cast_zero]
    linarith
  have huReal : (d.residueUnit w b : ℝ) ≠ 0 := by exact_mod_cast hu
  have habs : 0 < |(d.residueUnit w b : ℝ)| := abs_pos.mpr huReal
  have hpow : (0 : ℝ) < d.K ^ d.cappedRestExponent w b :=
    pow_pos (lt_of_lt_of_le zero_lt_one hK1) _
  have hlog := Real.log_le_log habs (d.residueUnit_growth w b)
  rw [Real.log_mul d.C₀_pos.ne' hpow.ne', Real.log_pow] at hlog
  have hquot : Real.log |(d.residueUnit w b : ℝ)| / Real.log (c : ℝ) ≤
      Real.log d.C₀ / Real.log (c : ℝ) +
        (Real.log d.K / Real.log (c : ℝ)) * d.cappedRestExponent w b := by
    calc
      _ ≤ (Real.log d.C₀ + (d.cappedRestExponent w b : ℝ) * Real.log d.K) /
          Real.log (c : ℝ) := div_le_div_of_nonneg_right hlog hlogc.le
      _ = _ := by ring
  have hceil := Nat.ceil_mono hquot
  have hceilReal : (⌈Real.log |(d.residueUnit w b : ℝ)| / Real.log (c : ℝ)⌉₊ : ℝ) ≤
      (⌈Real.log d.C₀ / Real.log (c : ℝ) +
        (Real.log d.K / Real.log (c : ℝ)) * d.cappedRestExponent w b⌉₊ : ℝ) :=
    Nat.cast_le.mpr hceil
  simp only [residueHeight, ne_eq, hu, not_false_eq_true, if_true]
  exact hceilReal.trans ((Nat.ceil_lt_add_one hmajorant).le.trans_eq (by ring))

end MStarData

#print axioms MStarData.coefficientUnit_growth
#print axioms MStarData.residueUnit_growth
#print axioms MStarData.residueHeight_abs_bound
#print axioms MStarData.residueHeight_le_log_bound

end LambertDigits.Resonance.ZeroBlocks

end 

/-!
# A uniform mean bound for the actual periodic remainder height

The exceptional valuations contribute the finite sum 1/(p-1); ordinary
repeated valuations have total mean at most three. Every expectation is
a literal average over the support CRT modulus, including residue zero.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Resonance.ZeroBlocks

theorem cappedValuation_eq_alt (p e b : ℕ) :
    cappedValuation p e b = LambertDigits.Digits.Foundation.Resonant.cappedValuation p e b := by
  unfold cappedValuation LambertDigits.Digits.Foundation.Resonant.cappedValuation
  congr

theorem smallPrimeWindow_eq_primesLE (w : ℕ) :
    LambertDigits.Digits.Foundation.Resonant.smallPrimeWindow w = w.primesLE := by
  ext p
  rw [LambertDigits.Digits.Foundation.Resonant.mem_smallPrimeWindow, Nat.mem_primesLE]
  exact and_comm

theorem supportModulus_smallPrimeModulus (w : ℕ) :
    LambertDigits.Digits.Foundation.Resonant.SmallPrimeModulus w (supportExponent w) (supportModulus w) := by
  intro p hp
  rw [smallPrimeWindow_eq_primesLE] at hp
  exact ⟨supportExponent_pos w p, supportExponent_power_dvd hp⟩

/-- Mean of one capped valuation, valid also when the cap is small. -/
theorem mean_cappedValuation_le {p e Q : ℕ} (hp : p.Prime)
    (hQ : 0 < Q) (hpQ : p ^ e ∣ Q) :
    (1 / (Q : ℝ)) * (∑ b ∈ range Q, (cappedValuation p e b : ℝ)) ≤
      1 / ((p : ℝ) - 1) := by
  have heq (b : ℕ) : (cappedValuation p e b : ℝ) =
      ∑ v ∈ Icc 1 (e - 1), if p ^ v ∣ b then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp only [cappedValuation, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [heq]
  rw [sum_comm, mul_sum]
  have hmean : (∑ v ∈ Icc 1 (e - 1),
      (1 / (Q : ℝ)) * (∑ b ∈ range Q, if p ^ v ∣ b then (1 : ℝ) else 0)) =
      ∑ v ∈ Icc 1 (e - 1), 1 / (p : ℝ) ^ v := by
    apply sum_congr rfl
    intro v hv
    have hvQ : p ^ v ∣ Q :=
      (pow_dvd_pow p ((mem_Icc.mp hv).2.trans (Nat.sub_le e 1))).trans hpQ
    simpa only [Nat.cast_pow] using
      LambertDigits.Digits.Foundation.Resonant.mean_range_dvd_indicator hQ (pow_pos hp.pos v) hvQ
  rw [hmean]
  have hset : Icc 1 (e - 1) = Ico 1 e := by
    ext v
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hset]
  simp_rw [one_div, ← inv_pow]
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := e)
    (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hpr)
  apply hg.trans_eq
  have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

namespace MStarData

theorem ordinary_cappedRestExponent_le {a : ℕ} (d : MStarData a)
    (w b : ℕ) :
    (∑ p ∈ (w.primesLE \ d.S₀).filter
      (fun p => 2 ≤ cappedValuation p (supportExponent w p) b),
        cappedValuation p (supportExponent w p) b) ≤
      LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b := by
  rw [LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight_eq_sum]
  unfold LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeated
  rw [smallPrimeWindow_eq_primesLE]
  simp only [← cappedValuation_eq_alt]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpbase, hv⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp hpbase).1, hv⟩
  · intro p hp hnot
    exact Nat.zero_le _

/-- The explicit first-moment bound for the sharp remainder exponent. -/
theorem mean_cappedRestExponent_le {a : ℕ} (d : MStarData a) {w : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) :
    (1 / (supportModulus w : ℝ)) *
        (∑ b ∈ range (supportModulus w), (d.cappedRestExponent w b : ℝ)) ≤
      (∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1)) + 3 := by
  have hpoint (b : ℕ) : (d.cappedRestExponent w b : ℝ) ≤
      (∑ p ∈ d.S₀, (cappedValuation p (supportExponent w p) b : ℝ)) +
        (LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b : ℝ) := by
    unfold cappedRestExponent
    push_cast
    exact add_le_add le_rfl (by exact_mod_cast ordinary_cappedRestExponent_le d w b)
  have hsmall : (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w),
        (LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b : ℝ)) ≤ 3 := by
    apply (LambertDigits.Digits.Foundation.Resonant.mean_cappedSmallRepeatedWeight_le
      (supportModulus_pos w) (supportModulus_smallPrimeModulus w)).trans
    have hs := LambertDigits.Digits.Foundation.Resonant.sum_smallPrime_inv_sq_le_three_quarters w
    nlinarith
  calc
    _ ≤ (1 / (supportModulus w : ℝ)) *
        (∑ b ∈ range (supportModulus w),
          ((∑ p ∈ d.S₀, (cappedValuation p (supportExponent w p) b : ℝ)) +
            (LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b : ℝ))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun b hb => hpoint b)) (by positivity)
    _ = (∑ p ∈ d.S₀, (1 / (supportModulus w : ℝ)) *
          (∑ b ∈ range (supportModulus w), (cappedValuation p (supportExponent w p) b : ℝ))) +
        (1 / (supportModulus w : ℝ)) *
          (∑ b ∈ range (supportModulus w),
            (LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b : ℝ)) := by
      rw [sum_add_distrib, mul_add, sum_comm, mul_sum]
    _ ≤ _ := by
      apply add_le_add _ hsmall
      apply sum_le_sum
      intro p hp
      exact mean_cappedValuation_le (d.S₀_prime p hp) (supportModulus_pos w)
        (supportExponent_power_dvd (Nat.mem_primesLE.mpr ⟨hS p hp, d.S₀_prime p hp⟩))

/-- This is `1+H` from the proof, with its displayed exceptional-prime sum. -/
def residueHeightMeanBound {a : ℕ} (d : MStarData a) (c : ℕ) : ℝ :=
  1 + Real.log d.C₀ / Real.log (c : ℝ) +
    (Real.log d.K / Real.log (c : ℝ)) * (3 + ∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1))

theorem mean_residueHeight_le {a c : ℕ} (d : MStarData a) (hc : 2 ≤ c) {w : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), (d.residueHeight c w b : ℝ)) ≤
        d.residueHeightMeanBound c := by
  let C := 1 + Real.log d.C₀ / Real.log (c : ℝ)
  let k := Real.log d.K / Real.log (c : ℝ)
  have hk : 0 ≤ k := div_nonneg
    (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans d.two_le_K))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega)))
  have hQ : (supportModulus w : ℝ) ≠ 0 := by exact_mod_cast (supportModulus_pos w).ne'
  calc
    _ ≤ (1 / (supportModulus w : ℝ)) *
        (∑ b ∈ range (supportModulus w), (C + k * (d.cappedRestExponent w b : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum (fun b hb => d.residueHeight_le_log_bound hc w b)) (by positivity)
    _ = C + k * ((1 / (supportModulus w : ℝ)) *
        (∑ b ∈ range (supportModulus w), (d.cappedRestExponent w b : ℝ))) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      field_simp
      <;> ring
    _ ≤ C + k * ((∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1)) + 3) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (d.mean_cappedRestExponent_le hS) hk)
    _ = d.residueHeightMeanBound c := by unfold residueHeightMeanBound; dsimp [C, k]; ring

theorem mean_residueHeight_shift_le {a c : ℕ} (d : MStarData a) (hc : 2 ≤ c)
    {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w) (j : ℕ) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), (d.residueHeight c w (b + j) : ℝ)) ≤
        d.residueHeightMeanBound c := by
  rw [LambertDigits.Digits.Foundation.Resonant.sum_periodic_block (supportModulus w)
    (fun b => (d.residueHeight c w b : ℝ))
    (fun b => congrArg Nat.cast (d.residueHeight_eq_of_modEq hS
      (by simp [Nat.ModEq] : Nat.ModEq (supportModulus w) (b + supportModulus w) b) c)) j]
  exact d.mean_residueHeight_le hc hS

end MStarData

#print axioms mean_cappedValuation_le
#print axioms MStarData.mean_cappedRestExponent_le
#print axioms MStarData.mean_residueHeight_shift_le

end LambertDigits.Resonance.ZeroBlocks

end 

/-!
# A uniform exponential moment for the actual extended-class residue height

The sharp repeated-valuation statistic is retained. Ordinary simple prime
factors contribute zero. The finitely many exceptional valuations are
combined with the ordinary repeated part by a finite maximum inequality,
so no unproved independence among these components is used.

The resulting fixed positive exponent may be smaller than the paper's
displayed exponent. This changes only auxiliary constants and still gives
the maximal-height estimate needed in Step 5(c).
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Resonance.ZeroBlocks

/-- One local capped valuation has a uniform exponential moment. The
modulus divisibility and the positive cap are explicit hypotheses. -/
theorem mean_exp_cappedValuation_le {p e Q : ℕ} (hp : p.Prime)
    (he : 0 < e) (hQ : 0 < Q) (hpQ : p ^ e ∣ Q)
    {s : ℝ} (hsmall : Real.exp s ≤ 3 / 2) :
    (1 / (Q : ℝ)) * (∑ b ∈ range Q, Real.exp (s * cappedValuation p e b)) ≤ 4 := by
  have hpoint (b : ℕ) : Real.exp (s * cappedValuation p e b) ≤
      ∑ v ∈ range e, if p ^ v ∣ b then Real.exp (s * v) else 0 := by
    have hv := cappedValuation_le p e b
    have hdiv : p ^ cappedValuation p e b ∣ b :=
      (cappedValuation_ge_iff_dvd hp hv).mp le_rfl
    calc
      _ = if p ^ cappedValuation p e b ∣ b then
          Real.exp (s * cappedValuation p e b) else 0 := (if_pos hdiv).symm
      _ ≤ _ := single_le_sum (s := range e)
        (f := fun v : ℕ => if p ^ v ∣ b then Real.exp (s * v) else 0)
        (a := cappedValuation p e b) (fun v hv => by split_ifs <;> positivity)
        (mem_range.mpr (by omega : cappedValuation p e b < e))
  have hmean : (1 / (Q : ℝ)) *
      (∑ b ∈ range Q, ∑ v ∈ range e, if p ^ v ∣ b then Real.exp (s * v) else 0) =
      ∑ v ∈ range e, (Real.exp s / (p : ℝ)) ^ v := by
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro v hv
    have hvQ : p ^ v ∣ Q :=
      (pow_dvd_pow p (Nat.le_of_lt (mem_range.mp hv))).trans hpQ
    have hfactor : (∑ b ∈ range Q, if p ^ v ∣ b then Real.exp (s * v) else 0) =
        Real.exp (s * v) * (∑ b ∈ range Q, if p ^ v ∣ b then (1 : ℝ) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      by_cases hdiv : p ^ v ∣ b <;> simp [hdiv]
    rw [hfactor]
    calc
      _ = Real.exp (s * v) * ((1 / (Q : ℝ)) *
          (∑ b ∈ range Q, if p ^ v ∣ b then (1 : ℝ) else 0)) := by ring
      _ = Real.exp (s * v) * (1 / ((p ^ v : ℕ) : ℝ)) := by
        rw [LambertDigits.Digits.Foundation.Resonant.mean_range_dvd_indicator hQ (pow_pos hp.pos v) hvQ]
      _ = _ := by
        rw [mul_comm s (v : ℝ), Real.exp_nat_mul, Nat.cast_pow, div_pow]
        ring
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx0 : 0 ≤ Real.exp s / (p : ℝ) := div_nonneg (Real.exp_pos s).le hp0.le
  have hx : Real.exp s / (p : ℝ) ≤ 3 / 4 := by
    apply (div_le_iff₀ hp0).mpr
    nlinarith
  have hx1 : Real.exp s / (p : ℝ) < 1 := by linarith
  calc
    _ ≤ (1 / (Q : ℝ)) *
        (∑ b ∈ range Q, ∑ v ∈ range e, if p ^ v ∣ b then Real.exp (s * v) else 0) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun b hb => hpoint b)) (by positivity)
    _ = ∑ v ∈ range e, (Real.exp s / (p : ℝ)) ^ v := hmean
    _ ≤ 1 / (1 - Real.exp s / (p : ℝ)) := by
      simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := e) hx0 hx1
    _ ≤ 4 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - Real.exp s / (p : ℝ))).mpr
      nlinarith

/-- The original height for the exact profile `2^v` is precisely its capped
repeated-valuation statistic; this is an equality of literal definitions. -/
theorem cappedSmallHeight_two_pow_eq_repeatedWeight (w : ℕ) (e : ℕ → ℕ) (b : ℕ) :
    LambertDigits.Digits.Foundation.Resonant.cappedSmallHeight (fun v => 2 ^ v) 2 w e b =
      LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w e b := by
  unfold LambertDigits.Digits.Foundation.Resonant.cappedSmallHeight LambertDigits.Digits.Foundation.Resonant.cappedSmallRemainder
  rw [prod_pow_eq_pow_sum, ← LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight_eq_sum]
  rw [max_eq_right (Nat.one_le_pow _ _ (by decide : 1 ≤ 2))]
  exact Nat.clog_pow 2 _ (by decide)

theorem mean_exp_cappedRepeatedWeight_le {s : ℝ} (hs : 0 ≤ s)
    (hsmall : Real.exp s ≤ 3 / 2) (w : ℕ) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), Real.exp
        (s * LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b)) ≤
      Real.exp 9 := by
  have h := LambertDigits.Digits.Foundation.Resonant.mean_exp_cappedSmallHeight_le
    (fun v => 2 ^ v) 2 1 (by decide : 1 ≤ 2)
    (by intro v hv; simp only [one_mul, le_refl]) hs
    (by simpa only [Nat.cast_one, mul_one] using hsmall)
    (supportModulus_pos w) (supportModulus_smallPrimeModulus w) 0
  simpa only [Nat.add_zero, cappedSmallHeight_two_pow_eq_repeatedWeight] using h

/-- A finite maximum bounds a joint exponential by a sum of individual
exponentials, without any independence hypothesis. -/
theorem exp_sum_le_sum_exp_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (s * ∑ i, f i) ≤
      ∑ i, Real.exp (s * (Fintype.card ι : ℝ) * f i) := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image (univ : Finset ι) f univ_nonempty
  have hsum : (∑ j, f j) ≤ (Fintype.card ι : ℝ) * f i := by
    calc
      _ ≤ ∑ _j : ι, f i := sum_le_sum (fun j hj => hmax j hj)
      _ = _ := by simp
  calc
    _ ≤ Real.exp (s * ((Fintype.card ι : ℝ) * f i)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum hs)
    _ = Real.exp (s * (Fintype.card ι : ℝ) * f i) := by congr 1; ring
    _ ≤ _ := single_le_sum (s := univ)
      (f := fun j : ι => Real.exp (s * (Fintype.card ι : ℝ) * f j))
      (a := i) (fun j hj => (Real.exp_pos _).le) (mem_univ i)

namespace MStarData

/-- One ordinary repeated component and one component for each exceptional prime. -/
def heightComponent {a : ℕ} (d : MStarData a) (w b : ℕ) : Option ↥d.S₀ → ℕ
  | none => LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b
  | some p => cappedValuation p (supportExponent w p) b

theorem cappedRestExponent_le_components {a : ℕ} (d : MStarData a) (w b : ℕ) :
    d.cappedRestExponent w b ≤ ∑ i : Option ↥d.S₀, d.heightComponent w b i := by
  rw [Fintype.sum_option]
  simp only [heightComponent]
  have h := d.ordinary_cappedRestExponent_le w b
  calc
    _ ≤ LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b +
        ∑ p ∈ d.S₀, cappedValuation p (supportExponent w p) b := by
      unfold cappedRestExponent
      omega
    _ = _ := by
      congr 1
      exact (Finset.sum_coe_sort d.S₀
        (fun p : ℕ => cappedValuation p (supportExponent w p) b)).symm

theorem mean_exp_heightComponent_le {a : ℕ} (d : MStarData a) {w : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) {s : ℝ} (hs : 0 ≤ s)
    (hsmall : Real.exp s ≤ 3 / 2) (i : Option ↥d.S₀) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), Real.exp (s * d.heightComponent w b i)) ≤
        Real.exp 9 + 4 := by
  cases i with
  | none =>
    exact (mean_exp_cappedRepeatedWeight_le hs hsmall w).trans (by linarith)
  | some p =>
    have hp := d.S₀_prime p p.property
    have hpw : p.val ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hS p p.property, hp⟩
    exact (mean_exp_cappedValuation_le hp (supportExponent_pos w p)
      (supportModulus_pos w) (supportExponent_power_dvd hpw) hsmall).trans
        (by linarith [Real.exp_pos (9 : ℝ)])

/-- An actual uniform exponential moment for the signed extended-class height.
The exponent and constant depend only on the fixed class data and `c`. -/
theorem exists_residueHeight_exponentialMoment {a c : ℕ} (d : MStarData a) (hc : 2 ≤ c) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ w : ℕ,
      (∀ p ∈ d.S₀, p ≤ w) → ∀ j : ℕ,
      (1 / (supportModulus w : ℝ)) *
        (∑ b ∈ range (supportModulus w), Real.exp (θ * d.residueHeight c w (b + j))) ≤ C := by
  let M : ℝ := Fintype.card (Option ↥d.S₀)
  let k : ℝ := Real.log d.K / Real.log (c : ℝ)
  let A : ℝ := 1 + Real.log d.C₀ / Real.log (c : ℝ)
  let s : ℝ := Real.log (3 / 2 : ℝ)
  let θ : ℝ := s / (k * M)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Option ↥d.S₀))
  have hk : 0 < k := div_pos
    (Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) d.two_le_K))
    (Real.log_pos (by exact_mod_cast (show 1 < c by omega)))
  have hs : 0 < s := Real.log_pos (by norm_num)
  have hθ : 0 < θ := div_pos hs (mul_pos hk hM)
  have hscale : θ * k * M = s := by dsimp [θ]; field_simp
  have hsmall : Real.exp s ≤ 3 / 2 := (Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)).le
  let C := Real.exp (θ * A) * M * (Real.exp 9 + 4)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨θ, C, hθ, hC, ?_⟩
  intro w hS j
  have hpoint (b : ℕ) : Real.exp (θ * d.residueHeight c w b) ≤
      Real.exp (θ * A) *
        ∑ i : Option ↥d.S₀, Real.exp (s * d.heightComponent w b i) := by
    have hrest : (d.cappedRestExponent w b : ℝ) ≤
        ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ) := by
      exact_mod_cast d.cappedRestExponent_le_components w b
    have hh : (d.residueHeight c w b : ℝ) ≤
        A + k * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ) :=
      (d.residueHeight_le_log_bound hc w b).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrest hk.le))
    have he : Real.exp ((θ * k) * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ)) ≤
        ∑ i : Option ↥d.S₀, Real.exp (s * d.heightComponent w b i) := by
      have hex := exp_sum_le_sum_exp_card
        (fun i : Option ↥d.S₀ => (d.heightComponent w b i : ℝ)) (mul_nonneg hθ.le hk.le)
      change Real.exp ((θ * k) * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ)) ≤
        ∑ i : Option ↥d.S₀, Real.exp ((θ * k) * M * d.heightComponent w b i) at hex
      simpa only [hscale] using hex
    calc
      _ ≤ Real.exp (θ * (A + k * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hθ.le)
      _ = Real.exp (θ * A) *
          Real.exp ((θ * k) * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ)) := by
        rw [show θ * (A + k * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ)) =
          θ * A + (θ * k) * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ) by ring,
          Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
  have hmean : (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), Real.exp (θ * d.residueHeight c w b)) ≤ C := by
    calc
      _ ≤ (1 / (supportModulus w : ℝ)) *
          (∑ b ∈ range (supportModulus w), Real.exp (θ * A) *
            ∑ i : Option ↥d.S₀, Real.exp (s * d.heightComponent w b i)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun b hb => hpoint b)) (by positivity)
      _ = Real.exp (θ * A) * ((1 / (supportModulus w : ℝ)) *
          ∑ b ∈ range (supportModulus w),
            ∑ i : Option ↥d.S₀, Real.exp (s * d.heightComponent w b i)) := by
        rw [← mul_sum]
        ring
      _ = Real.exp (θ * A) *
          ∑ i : Option ↥d.S₀, (1 / (supportModulus w : ℝ)) *
            ∑ b ∈ range (supportModulus w), Real.exp (s * d.heightComponent w b i) := by
        rw [sum_comm, mul_sum]
      _ ≤ Real.exp (θ * A) * ∑ _i : Option ↥d.S₀, (Real.exp 9 + 4) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum (fun i hi => d.mean_exp_heightComponent_le hS hs.le hsmall i))
          (Real.exp_pos _).le
      _ = C := by simp only [sum_const, card_univ, nsmul_eq_mul]; dsimp [C, M]; ring
  have hperiod (b : ℕ) :
      Real.exp (θ * d.residueHeight c w (b + supportModulus w)) =
        Real.exp (θ * d.residueHeight c w b) := by
    rw [d.residueHeight_eq_of_modEq hS
      (by simp [Nat.ModEq] : Nat.ModEq (supportModulus w) (b + supportModulus w) b) c]
  rw [LambertDigits.Digits.Foundation.Resonant.sum_periodic_block (supportModulus w)
    (fun b => Real.exp (θ * d.residueHeight c w b)) hperiod j]
  exact hmean

/-- Exponential Markov followed by a literal finite union over all shifts. -/
theorem exists_residueHeight_maximal_bound {a c : ℕ} (d : MStarData a) (hc : 2 ≤ c) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ w : ℕ,
      (∀ p ∈ d.S₀, p ≤ w) → ∀ J : Finset ℕ, ∀ H : ℝ,
      (1 / (supportModulus w : ℝ)) *
        (((range (supportModulus w)).filter
          (fun b => ∃ j ∈ J, H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) ≤
        (J.card : ℝ) * C * Real.exp (-θ * H) := by
  obtain ⟨θ, C, hθ, hC, hmoment⟩ := d.exists_residueHeight_exponentialMoment hc
  refine ⟨θ, C, hθ, hC, ?_⟩
  intro w hS J H
  have hsingle (j : ℕ) : (1 / (supportModulus w : ℝ)) *
      (((range (supportModulus w)).filter
        (fun b => H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) ≤
        C * Real.exp (-θ * H) := by
    let f := fun b : ℕ => Real.exp (θ * d.residueHeight c w (b + j))
    have hm := LambertDigits.Digits.Foundation.Resonant.residue_bad_mass_le_mean
      (supportModulus_pos w) f (fun b hb => (Real.exp_pos _).le)
      (Real.exp_pos (θ * H)) (hmoment w hS j)
    have heq : (range (supportModulus w)).filter
        (fun b => H < (d.residueHeight c w (b + j) : ℝ)) =
        (range (supportModulus w)).filter (fun b => Real.exp (θ * H) < f b) := by
      apply filter_congr
      intro b hb
      dsimp [f]
      rw [Real.exp_lt_exp]
      constructor
      · intro h
        exact mul_lt_mul_of_pos_left h hθ
      · intro h
        exact (mul_lt_mul_iff_of_pos_left hθ).mp h
    rw [heq]
    calc
      _ ≤ C / Real.exp (θ * H) := by
        convert hm using 1 <;> congr
      _ = _ := by rw [neg_mul, Real.exp_neg]; ring
  have hu := LambertDigits.Digits.Foundation.Resonant.height_union_card_le (range (supportModulus w)) J
    (fun b j => H < (d.residueHeight c w (b + j) : ℝ))
  have hur : (((range (supportModulus w)).filter
      (fun b => ∃ j ∈ J, H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) ≤
      ∑ j ∈ J, (((range (supportModulus w)).filter
        (fun b => H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) := by exact_mod_cast hu
  calc
    _ ≤ (1 / (supportModulus w : ℝ)) *
        ∑ j ∈ J, (((range (supportModulus w)).filter
          (fun b => H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) :=
      mul_le_mul_of_nonneg_left hur (by positivity)
    _ = ∑ j ∈ J, (1 / (supportModulus w : ℝ)) *
        (((range (supportModulus w)).filter
          (fun b => H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) := by rw [mul_sum]
    _ ≤ ∑ _j ∈ J, C * Real.exp (-θ * H) := sum_le_sum (fun j hj => hsingle j)
    _ = _ := by simp; ring

end MStarData

#print axioms mean_exp_cappedValuation_le
#print axioms cappedSmallHeight_two_pow_eq_repeatedWeight
#print axioms MStarData.exists_residueHeight_exponentialMoment
#print axioms MStarData.exists_residueHeight_maximal_bound

end LambertDigits.Resonance.ZeroBlocks

end 

/-!
# The actual maximal-height exception in Step 5(c)

A polynomial number of shifts is allowed. The statement applies in
particular to `S = O(log log N)` and the threshold `(log log N)^(1/4)`.
All small-prime residue moduli may vary with `N`.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

theorem polynomial_exp_quarter_decay (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-θ * x ^ (1 / 4 : ℝ)))
      atTop (𝓝 0) := by
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 * (k : ℝ)) θ hθ
  have hquarter := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  apply (hbase.comp hquarter).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hp : (x ^ (1 / 4 : ℝ)) ^ (4 * (k : ℝ)) = x ^ k := by
    rw [← Real.rpow_mul hx, show (1 / 4 : ℝ) * (4 * (k : ℝ)) = (k : ℝ) by ring,
      Real.rpow_natCast]
  simp only [Function.comp_apply, hp]

namespace MStarData

/-- The genuine residue-height maximum exceeds the quarter-power cutoff
on a vanishing fraction of residues. The support cutoff is arbitrary,
provided it eventually includes every exceptional prime. -/
theorem residueHeight_maximal_mass_tendsto_zero {a c : ℕ} (d : MStarData a)
    (hc : 2 ≤ c) (w : ℕ → ℕ) (J : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop)
    (hS : ∀ᶠ N : ℕ in atTop, ∀ p ∈ d.S₀, p ≤ w N)
    (A : ℝ) (k : ℕ)
    (hsize : ∀ᶠ N : ℕ in atTop, ((J N).card : ℝ) ≤ A * (lam N) ^ k) :
    Tendsto (fun N : ℕ =>
      (1 / (supportModulus (w N) : ℝ)) *
        (((range (supportModulus (w N))).filter (fun b => ∃ j ∈ J N,
          (lam N) ^ (1 / 4 : ℝ) < (d.residueHeight c (w N) (b + j) : ℝ))).card : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨θ, C, hθ, hC, hbound⟩ := d.exists_residueHeight_maximal_bound hc
  have hlim := ((polynomial_exp_quarter_decay k hθ).comp hlam).const_mul (A * C)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hlim
  filter_upwards [hS, hsize] with N hSN hsizeN
  calc
    _ ≤ ((J N).card : ℝ) * C * Real.exp (-θ * (lam N) ^ (1 / 4 : ℝ)) :=
      hbound (w N) hSN (J N) ((lam N) ^ (1 / 4 : ℝ))
    _ ≤ (A * (lam N) ^ k) * C * Real.exp (-θ * (lam N) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsizeN hC.le) (Real.exp_pos _).le
    _ = _ := by simp only [Function.comp_apply]; ring

theorem residueHeight_linear_maximal_mass_tendsto_zero {a c : ℕ} (d : MStarData a)
    (hc : 2 ≤ c) (w S : ℕ → ℕ) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop)
    (hS₀ : ∀ᶠ N : ℕ in atTop, ∀ p ∈ d.S₀, p ≤ w N)
    (A : ℝ) (hS : ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ A * lam N) :
    Tendsto (fun N : ℕ =>
      (1 / (supportModulus (w N) : ℝ)) *
        (((range (supportModulus (w N))).filter (fun b => ∃ j ∈ Ioc 0 (S N),
          (lam N) ^ (1 / 4 : ℝ) < (d.residueHeight c (w N) (b + j) : ℝ))).card : ℝ))
      atTop (𝓝 0) := by
  have h := d.residueHeight_maximal_mass_tendsto_zero hc w (fun N => Ioc 0 (S N))
    lam hlam hS₀ A 1 (by simpa only [Nat.card_Ioc, Nat.sub_zero, pow_one] using hS)
  convert h using 1
  funext N
  congr

/-- The logarithmic scale in the manuscript tends to infinity. -/
theorem loglog_nat_tendsto_atTop :
    Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem residueHeight_loglog_maximal_mass_tendsto_zero {a c : ℕ} (d : MStarData a)
    (hc : 2 ≤ c) (w S : ℕ → ℕ)
    (hS₀ : ∀ᶠ N : ℕ in atTop, ∀ p ∈ d.S₀, p ≤ w N)
    (A : ℝ)
    (hS : ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ A * Real.log (Real.log (N : ℝ))) :
    Tendsto (fun N : ℕ =>
      (1 / (supportModulus (w N) : ℝ)) *
        (((range (supportModulus (w N))).filter (fun b => ∃ j ∈ Ioc 0 (S N),
          (Real.log (Real.log (N : ℝ))) ^ (1 / 4 : ℝ) <
            (d.residueHeight c (w N) (b + j) : ℝ))).card : ℝ)) atTop (𝓝 0) := by
  exact d.residueHeight_linear_maximal_mass_tendsto_zero hc w S _
    loglog_nat_tendsto_atTop hS₀ A hS

end MStarData

#print axioms polynomial_exp_quarter_decay
#print axioms MStarData.residueHeight_maximal_mass_tendsto_zero
#print axioms MStarData.residueHeight_loglog_maximal_mass_tendsto_zero

end LambertDigits.Resonance.ZeroBlocks

end 

/-!
# Actual coefficient data in the finite residue-model estimates

The alive predicate is the literal nonvanishing of upsilon, the small
c-exponent is `r * gamma`, and the height is the actual periodic height.
The support factor in the leading hit term is exactly the already proved
finite support density, without any support-height independence claim.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Resonance.ZeroBlocks
namespace MStarData

theorem supportResidueProportion_residueUnit_eq {a : ℕ} (d : MStarData a)
    {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w) :
    supportResidueProportion (supportModulus w) (fun b => d.residueUnit w b ≠ 0) =
      truncatedSupportDensity d w := by
  have heq : (range (supportModulus w)).filter (fun b => d.residueUnit w b ≠ 0) =
      (range (supportModulus w)).filter (truncatedSupport d w) := by
    apply filter_congr
    intro b hb
    exact d.residueUnit_ne_zero_iff_truncatedSupport hS b
  unfold supportResidueProportion truncatedSupportDensity predicateResidueDensity
  convert congrArg (fun F : Finset ℕ => (F.card : ℝ) / (supportModulus w : ℝ)) heq using 1 <;> congr

theorem residueUnit_periodic {a : ℕ} (d : MStarData a) {w : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) (b : ℕ) :
    d.residueUnit w (b + supportModulus w) = d.residueUnit w b :=
  d.residueUnit_eq_of_modEq hS (by simp [Nat.ModEq])

theorem residueGamma_periodic {a : ℕ} (d : MStarData a) (w b : ℕ) :
    d.residueGamma w (b + supportModulus w) = d.residueGamma w b :=
  d.residueGamma_eq_of_modEq (by simp [Nat.ModEq])

theorem residueHeight_periodic {a : ℕ} (d : MStarData a) {w : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) (c b : ℕ) :
    d.residueHeight c w (b + supportModulus w) = d.residueHeight c w b :=
  d.residueHeight_eq_of_modEq hS (by simp [Nat.ModEq]) c

/-- Step 5(a) with the actual support, exponent and height of the coefficients.
The finite law may in particular be the full independent Bernoulli count law. -/
theorem mean_residueHitKernel_le {a c : ℕ} (d : MStarData a) (hc : 2 ≤ c)
    {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w)
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (t r L' Δ : ℕ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1) (ht : 0 < t) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), ∑ j ∈ J,
        supportedFiniteHitKernel K ρ t r (t * L') Δ
          (fun b => d.residueUnit w b ≠ 0)
          (fun b => r * d.residueGamma w b) (d.residueHeight c w) j (b + j)) ≤
      truncatedSupportDensity d w * ((L' : ℝ) + ((r : ℝ) / t) * Δ) +
        d.residueHeightMeanBound c / t + 1 := by
  have h := mean_supportedFiniteHitKernel_le_of_height_mean
    K J ρ (supportModulus w) t r (t * L') Δ
    (fun b => d.residueUnit w b ≠ 0)
    (fun b => r * d.residueGamma w b) (d.residueHeight c w)
    (d.residueHeightMeanBound c) hρ hmass (supportModulus_pos w) ht
    (fun b => by rw [d.residueUnit_periodic hS b])
    (fun b => by rw [d.residueGamma_periodic w b])
    (d.residueHeight_periodic hS c) (d.mean_residueHeight_le hc hS)
  rw [d.supportResidueProportion_residueUnit_eq hS] at h
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  convert h using 1 <;> push_cast <;> field_simp <;> ring

/-- Step 5(b) for the actual periodic coefficients. -/
theorem mean_residueTailKernel_le_one {a c : ℕ} (d : MStarData a) (hc : 2 ≤ c)
    {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w)
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (t r L' Δ : ℕ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1) (ht : 0 < t) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), ∑ j ∈ J,
        supportedFiniteTailKernel K ρ (c : ℝ) t r (t * L') Δ
          (fun b => d.residueUnit w b ≠ 0)
          (fun b => r * d.residueGamma w b) (d.residueHeight c w) j (b + j)) ≤ 1 := by
  exact mean_supportedFiniteTailKernel_le_one
    K J ρ (supportModulus w) t r (t * L') Δ (c : ℝ)
    (fun b => d.residueUnit w b ≠ 0)
    (fun b => r * d.residueGamma w b) (d.residueHeight c w)
    hρ hmass (supportModulus_pos w) (by exact_mod_cast hc) ht
    (fun b => by rw [d.residueUnit_periodic hS b])
    (fun b => by rw [d.residueGamma_periodic w b])
    (d.residueHeight_periodic hS c)

/-- The explicit `O(1/w)` support error in the mean hit bound. -/
theorem mean_residueHitKernel_le_supportDensity {a c : ℕ} (d : MStarData a)
    (hc : 2 ≤ c) {w : ℕ} (hw : 0 < w) (hS : ∀ p ∈ d.S₀, p ≤ w)
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (t r L' Δ : ℕ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1) (ht : 0 < t) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), ∑ j ∈ J,
        supportedFiniteHitKernel K ρ t r (t * L') Δ
          (fun b => d.residueUnit w b ≠ 0)
          (fun b => r * d.residueGamma w b) (d.residueHeight c w) j (b + j)) ≤
      (supportDensity d.coeff + 2 / (w : ℝ)) * ((L' : ℝ) + ((r : ℝ) / t) * Δ) +
        d.residueHeightMeanBound c / t + 1 := by
  have he := supportDensity_truncated_error d hw hS
  have hD : truncatedSupportDensity d w ≤ supportDensity d.coeff + 2 / (w : ℝ) := by
    have h := (abs_le.mp he).1
    linarith
  apply (d.mean_residueHitKernel_le hc hS K J ρ t r L' Δ hρ hmass ht).trans
  have hmain := mul_le_mul_of_nonneg_right hD
    (show (0 : ℝ) ≤ (L' : ℝ) + ((r : ℝ) / t) * Δ by positivity)
  linarith

end MStarData

#print axioms MStarData.supportResidueProportion_residueUnit_eq
#print axioms MStarData.mean_residueHitKernel_le
#print axioms MStarData.mean_residueTailKernel_le_one
#print axioms MStarData.mean_residueHitKernel_le_supportDensity

end LambertDigits.Resonance.ZeroBlocks

end 

#check @LambertDigits.Resonance.ZeroBlocks.MStarData.residueUnit_ne_zero_iff_truncatedSupport
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.coeff_resonant_real_regular
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.mean_residueHeight_le
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.exists_residueHeight_exponentialMoment
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.exists_residueHeight_maximal_bound
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.residueHeight_loglog_maximal_mass_tendsto_zero
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.mean_residueHitKernel_le_supportDensity
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.mean_residueTailKernel_le_one
