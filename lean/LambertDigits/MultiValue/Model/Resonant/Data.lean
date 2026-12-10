import LambertDigits.MultiValue.Model.CoefficientFactorization
import LambertDigits.MultiValue.Model.Support
import LambertDigits.MultiValue.Model.Growth
import LambertDigits.Normality.Divergence.ZeroResidueFactorization
import LambertDigits.Normality.Divergence.ZeroHeightMaximum
import LambertDigits.Normality.Divergence.ZeroResidueModel

/-! # Actual weighted data for the resonant multi-value theorem

The weights are the exponents of the common integer
base. The signed residual factor and all residue heights are unchanged
by replacing the ordinary first local values by two; this gives an exact
adapter to the existing support and residue-height theorems.
-/

noncomputable section

open Finset Filter LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.MultiValue.Model.Resonant

/-- actual coefficient data with positive, bounded
exponents of the common integer base.
-/
structure Data (c R : ℕ) where
  rank : ℕ
  values : Fin rank → ℕ
  source : MultiValueData values
  weight : Fin rank → ℕ
  base_ge_two : 2 ≤ c
  weight_pos : ∀ b, 0 < weight b
  weight_le : ∀ b, weight b ≤ R
  value_eq : ∀ b, values b = c ^ weight b

namespace Data

variable {c R : ℕ} (d : Data c R)

/-- the exact coefficient sequence.
-/
abbrev coeff : ℕ → ℤ := d.source.coeff

/-- the existing model with the same residual factors.
-/
abbrev model : LambertDigits.Normality.Divergence.MStarDataDiv 2 := d.source.supportModel

/-- the active prime set.
-/
abbrev P₀ : Set ℕ := d.source.P₀

/-- the exceptional prime set.
-/
abbrev S₀ : Finset ℕ := d.source.S₀

/-- the local growth constant.
-/
abbrev K : ℝ := d.source.K

/-- the ordinary and exceptional residual factor.
-/
abbrev coefficientUnit (n : ℕ) : ℤ := d.model.coefficientUnit n

/-- the actual periodic signed residue factor.
-/
abbrev residueUnit (w b : ℕ) : ℤ := d.model.residueUnit w b

/-- the actual residue height.
-/
abbrev residueHeight (w b : ℕ) : ℕ := d.model.residueHeight c w b

/-- the established mean bound for these heights.
-/
abbrev residueHeightMeanBound : ℝ := d.model.residueHeightMeanBound c

/-- the actual active prime core.
-/
abbrev activeCorePrimes (w z m : ℕ) : Finset ℕ := d.model.activeCorePrimes w z m

/-- the actual squarefree core integer.
-/
abbrev activeCore (w z m : ℕ) : ℕ := d.model.activeCore w z m

/-- the actual active primes above the model window.
-/
abbrev upperActivePrimes (z m : ℕ) : Finset ℕ := d.model.upperActivePrimes z m

/-- the unweighted upper-prime count, used in the
factorial tail estimate and the buffer cutoff.
-/
abbrev upperActiveCount (z m : ℕ) : ℕ := d.model.upperActiveCount z m

/-- the common upper weight is positive.
-/
theorem maxWeight_pos (d : Data c R) : 0 < R := by
  let b : Fin d.rank := ⟨0, d.source.rank_pos⟩
  exact (d.weight_pos b).trans_le (d.weight_le b)

/-- each active prime has its unique class weight.
-/
def primeWeight (p : ℕ) : ℕ :=
  if h : p ∈ d.P₀ then d.weight (Classical.choose h) else 0

/-- the prime weight is exactly the exponent of its class.
-/
theorem primeWeight_eq {p : ℕ} {b : Fin d.rank} (hp : p ∈ d.source.P b) :
    d.primeWeight p = d.weight b := by
  have h : p ∈ d.P₀ := ⟨b, hp⟩
  rw [primeWeight, dif_pos h]
  congr 1
  exact d.source.class_unique (Classical.choose_spec h) hp

/-- active prime weights are positive.
-/
theorem primeWeight_pos {p : ℕ} (hp : p ∈ d.P₀) : 0 < d.primeWeight p := by
  obtain ⟨b, hb⟩ := hp
  rw [d.primeWeight_eq hb]
  exact d.weight_pos b

/-- every prime weight is bounded by the common maximum.
-/
theorem primeWeight_le (p : ℕ) : d.primeWeight p ≤ R := by
  unfold primeWeight
  split_ifs with h
  · exact d.weight_le _
  · omega

/-- the weighted exponent of a finite prime set.
-/
def primeSum (P : Finset ℕ) : ℕ := ∑ p ∈ P, d.primeWeight p

/-- one maximum weight controls the entire set.
-/
theorem primeSum_le (P : Finset ℕ) : d.primeSum P ≤ R * P.card := by
  calc
    _ ≤ ∑ _p ∈ P, R := sum_le_sum (fun p _ => d.primeWeight_le p)
    _ = _ := by simp [Nat.mul_comm]

/-- the full weighted valuation-one exponent.
-/
def activeExponent (n : ℕ) : ℕ := d.primeSum (d.model.simpleActivePrimes n)

/-- the weighted periodic small-prime exponent.
-/
def residueGamma (w b : ℕ) : ℕ :=
  d.primeSum ((w.primesLE).filter (fun p => p ∈ d.P₀ ∧
    cappedValuation p (supportExponent w p) b = 1))

/-- the weighted exponent inside the model core.
-/
def activeCoreCount (w z m : ℕ) : ℕ := d.primeSum (d.activeCorePrimes w z m)

/-- the actual weighted exponent above the core.
-/
def upperActiveExponent (z m : ℕ) : ℕ := d.primeSum (d.upperActivePrimes z m)

/-- The upper exponent is bounded by the maximum-weight buffer. -/
theorem upperActiveExponent_le (z m : ℕ) :
    d.upperActiveExponent z m ≤ R * d.upperActiveCount z m :=
  d.primeSum_le _

/-- the ordinary first factors do not enter the
signed residual multiplier.
-/
theorem coefficientUnit_eq_source (n : ℕ) :
    d.coefficientUnit n = d.source.coefficientUnit n := by
  unfold coefficientUnit LambertDigits.Normality.Divergence.MStarDataDiv.coefficientUnit
    MultiValueData.coefficientUnit
  change _ * (∏ p ∈ (n.factorization.support \ d.source.S₀).filter
    (fun p => 2 ≤ n.factorization p), (d.source.supportG p (n.factorization p) : ℤ)) = _
  congr 1
  apply prod_congr rfl
  intro p hp
  have hv := (mem_filter.mp hp).2
  simp [MultiValueData.supportG, show ¬n.factorization p = 1 by omega]

/-- disjoint classes turn the prime-weight sum
into the exact sum of class exponents.
-/
theorem activeExponent_eq_classes (n : ℕ) :
    d.activeExponent n = weightedCount univ d.weight
      (fun b => d.source.classExponent b n) := by
  let T := n.factorization.support \ d.source.S₀
  have hpweight (p : ℕ) :
      (if p ∈ d.P₀ ∧ n.factorization p = 1 then d.primeWeight p else 0) =
        ∑ b : Fin d.rank,
          if p ∈ d.source.P b ∧ n.factorization p = 1 then d.weight b else 0 := by
    by_cases hv : n.factorization p = 1
    · simp only [hv, and_true]
      by_cases hp : p ∈ d.P₀
      · obtain ⟨b, hb⟩ := hp
        rw [if_pos (show p ∈ d.P₀ from ⟨b, hb⟩), d.primeWeight_eq hb,
          sum_eq_single b]
        · rw [if_pos hb]
        · intro k _ hkb
          exact if_neg (fun hk => hkb (d.source.class_unique hk hb))
        · intro hnot
          exact (hnot (mem_univ b)).elim
      · have hn (b : Fin d.rank) : p ∉ d.source.P b := fun hb => hp ⟨b, hb⟩
        simp [hp, hn]
    · simp [hv]
  unfold activeExponent primeSum LambertDigits.Normality.Divergence.MStarDataDiv.simpleActivePrimes
  change (∑ p ∈ T.filter (fun p => p ∈ d.P₀ ∧ n.factorization p = 1),
    d.primeWeight p) = _
  rw [sum_filter]
  simp_rw [hpweight]
  rw [sum_comm]
  unfold weightedCount
  apply sum_congr rfl
  intro b _
  rw [← sum_filter, sum_const]
  change ((d.source.simpleClassPrimes b n).card • d.weight b) = _
  simp [MultiValueData.classExponent, Nat.mul_comm]

/-- the actual coefficient is a signed integer
unit times the common base to its exact weighted exponent.
-/
theorem coeff_resonant (n : ℕ) :
    d.coeff n = d.coefficientUnit n * (c : ℤ) ^ d.activeExponent n := by
  rw [d.activeExponent_eq_classes, d.coefficientUnit_eq_source]
  exact d.source.coeff_resonant d.weight d.value_eq n

/-- replacing the first local values preserves
the exact support density.
-/
theorem supportDensity_eq_model :
    LambertDigits.Resonance.ZeroBlocks.supportDensity d.coeff = LambertDigits.Resonance.ZeroBlocks.supportDensity d.model.coeff :=
  supportDensity_congr_nonzero (fun n _ => (d.source.supportModel_coeff_ne_zero_iff n).symm)

/-- weighted small-prime exponents are periodic
modulo the existing support modulus.
-/
theorem residueGamma_eq_of_modEq {w b b' : ℕ}
    (hmod : Nat.ModEq (supportModulus w) b b') :
    d.residueGamma w b = d.residueGamma w b' := by
  unfold residueGamma primeSum
  congr 1
  apply filter_congr
  intro p hp
  rw [cappedValuation_eq_of_modEq (supportExponent_power_dvd hp) hmod]

/-- the literal small-prime weighted set at a
regular positive integer agrees with the valuation-one set.
-/
theorem residueGamma_eq_smallActive {w m : ℕ} (hm : 0 < m)
    (hreg : regularSite w m) :
    d.residueGamma w m =
      d.primeSum ((d.model.simpleActivePrimes m).filter (fun p => p ≤ w)) := by
  unfold residueGamma
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨hpw, hP, hv⟩ := mem_filter.mp hp
    have hval := regularSite_cappedValuation hm hreg hpw
    have hv' : m.factorization p = 1 := hval.symm.trans hv
    exact mem_filter.mpr ⟨d.model.mem_simpleActivePrimes.mpr
      ⟨Finsupp.mem_support_iff.mpr (by omega), hP, hv'⟩,
      (Nat.mem_primesLE.mp hpw).1⟩
  · intro hp
    obtain ⟨hpsimple, hpw⟩ := mem_filter.mp hp
    obtain ⟨hsupp, hP, hv⟩ := d.model.mem_simpleActivePrimes.mp hpsimple
    have hpprime : p.Prime := d.source.P₀_prime p hP
    have hpmem := Nat.mem_primesLE.mpr ⟨hpw, hpprime⟩
    exact mem_filter.mpr ⟨hpmem, hP,
      (regularSite_cappedValuation hm hreg hpmem).trans hv⟩

/-- the exact exponent splits into its periodic
part, the modeled core, and the upper-prime remainder.
-/
theorem activeExponent_eq_gamma_core_upper {w z m : ℕ}
    (hm : 0 < m) (hwz : w ≤ z) (hreg : regularSite w m) :
    d.activeExponent m =
      d.residueGamma w m + d.activeCoreCount w z m + d.upperActiveExponent z m := by
  let T := (d.model.simpleActivePrimes m).filter (fun p => ¬p ≤ w)
  have hcore : T.filter (fun p => p ≤ z) = d.activeCorePrimes w z m := by
    ext p
    simp only [T, activeCorePrimes, LambertDigits.Normality.Divergence.MStarDataDiv.activeCorePrimes,
      mem_filter]
    constructor
    · rintro ⟨⟨hsimple, hpw⟩, hpz⟩
      obtain ⟨hsupp, hP, _⟩ := d.model.mem_simpleActivePrimes.mp hsimple
      exact ⟨hsupp, hP, by omega, hpz⟩
    · rintro ⟨hsupp, hP, hpw, hpz⟩
      exact ⟨⟨d.model.simpleActive_of_large hm hreg hsupp hP hpw, by omega⟩, hpz⟩
  have hupper : T.filter (fun p => ¬p ≤ z) = d.upperActivePrimes z m := by
    ext p
    simp only [T, upperActivePrimes, LambertDigits.Normality.Divergence.MStarDataDiv.upperActivePrimes,
      mem_filter]
    constructor
    · rintro ⟨⟨hsimple, hpw⟩, hpz⟩
      obtain ⟨hsupp, hP, _⟩ := d.model.mem_simpleActivePrimes.mp hsimple
      exact ⟨hsupp, hP, by omega⟩
    · rintro ⟨hsupp, hP, hpz⟩
      have hpw : w < p := lt_of_le_of_lt hwz hpz
      exact ⟨⟨d.model.simpleActive_of_large hm hreg hsupp hP hpw, by omega⟩, by omega⟩
  have hsplit₁ := sum_filter_add_sum_filter_not (d.model.simpleActivePrimes m)
    (fun p => p ≤ w) d.primeWeight
  have hsplit₂ := sum_filter_add_sum_filter_not T (fun p => p ≤ z) d.primeWeight
  have hgamma := d.residueGamma_eq_smallActive hm hreg
  unfold activeExponent activeCoreCount upperActiveExponent
  simp only [primeSum] at hgamma ⊢
  rw [← hsplit₁, ← hsplit₂, hcore, hupper, ← hgamma]
  omega

/-- regular shifted coefficients use the exact
periodic unit and weighted exponents at the actual integer.
-/
theorem coeff_resonant_real_regular {w z m b : ℕ}
    (hm : 0 < m) (hwz : w ≤ z) (hS : ∀ p ∈ d.S₀, p ≤ w)
    (hreg : regularSite w m) (hmod : Nat.ModEq (supportModulus w) m b) :
    (d.coeff m : ℝ) = (d.residueUnit w b : ℝ) * (c : ℝ) ^
      (d.residueGamma w b + d.activeCoreCount w z m + d.upperActiveExponent z m) := by
  have hunit := d.model.residueUnit_eq_coefficientUnit hm hS hreg
  change d.residueUnit w m = d.coefficientUnit m at hunit
  have hunitmod := d.model.residueUnit_eq_of_modEq hS hmod
  change d.residueUnit w m = d.residueUnit w b at hunitmod
  rw [d.coeff_resonant, ← hunit,
    d.activeExponent_eq_gamma_core_upper hm hwz hreg,
    hunitmod, d.residueGamma_eq_of_modEq hmod]
  push_cast
  rfl

end Data
end LambertDigits.MultiValue.Model.Resonant
