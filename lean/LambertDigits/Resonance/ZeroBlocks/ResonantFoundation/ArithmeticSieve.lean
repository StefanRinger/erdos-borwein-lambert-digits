import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Elementary

/-!
# The literal arithmetic sieve interface

Every pattern in `RawExactPatternEstimate` is defined from divisibility of
`n+j`, with all window-prime squares excluded by `exactCore`.  Its sole
analytic field is a per-pattern count estimate.  The disjointness of actual
cores, the hit moments, and the zero-hit consequences are proved separately.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem exactCore_disjoint_of_separated {P d e : Finset ℕ} {n i j : ℕ}
    (hi : exactCore P (n + i) = some d) (hj : exactCore P (n + j) = some e)
    (hne : i ≠ j)
    (hsep : ∀ p ∈ P, max i j - min i j < p) : Disjoint d e := by
  apply disjoint_left.mpr
  intro p hpd hpe
  have hpP : p ∈ P := exactCore_some_subset hi hpd
  have hdi : p ∣ n + i := exactCore_some_dvd hi hpd
  have hdj : p ∣ n + j := exactCore_some_dvd hj hpe
  by_cases hij : i ≤ j
  · have hd : p ∣ j - i := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hdj hdi
    have hlt : j - i < p := by simpa [max_eq_right hij, min_eq_left hij] using hsep p hpP
    have hz := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega
  · have hji : j ≤ i := by omega
    have hd : p ∣ i - j := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hdi hdj
    have hlt : i - j < p := by simpa [max_eq_left hji, min_eq_right hji] using hsep p hpP
    have hz := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega

structure ArithmeticSieveData where
  sample : Finset ℕ
  weight : ℕ → ℝ
  shifts : Finset ℕ
  primes : Finset ℕ
  family : ℕ → Finset (Finset ℕ)
  weight_nonneg : ∀ n ∈ sample, 0 ≤ weight n
  weight_sum : (∑ n ∈ sample, weight n) = 1
  prime_mem : ∀ p ∈ primes, Nat.Prime p
  family_subset : ∀ j ∈ shifts, ∀ d ∈ family j, d ⊆ primes
  separated : ∀ p ∈ primes, ∀ i ∈ shifts, ∀ j ∈ shifts, max i j - min i j < p

namespace ArithmeticSieveData

def core (D : ArithmeticSieveData) (n j : ℕ) : Option (Finset ℕ) :=
  exactCore D.primes (n + j)

def DisjointPattern (u : Finset ℕ) (d : u → Finset ℕ) : Prop :=
  Pairwise (fun i j => Disjoint (d i) (d j))

noncomputable def intensity (D : ArithmeticSieveData) (j : ℕ) : ℝ :=
  ∑ d ∈ D.family j, coreWeight D.primes d

noncomputable def totalIntensity (D : ArithmeticSieveData) : ℝ :=
  ∑ j ∈ D.shifts, D.intensity j

noncomputable def hitNumber (D : ArithmeticSieveData) (n : ℕ) : ℕ :=
  hitCount D.shifts D.family (D.core n)

def RawExactPatternEstimate (D : ArithmeticSieveData) (r : ℕ) (ε remainder : ℝ) : Prop :=
  ∀ u ∈ D.shifts.powersetCard r,
    ∀ d ∈ Fintype.piFinset (fun (j : u) => D.family j), DisjointPattern u d →
      |patternMass D.sample D.weight (fun n (j : u) => D.core n j) d -
          ∏ j : u, coreWeight D.primes (d j)| ≤
        ε * (∏ j : u, coreWeight D.primes (d j)) + remainder

theorem coreWeight_nonneg (D : ArithmeticSieveData) (d : Finset ℕ) :
    0 ≤ coreWeight D.primes d :=
  Resonant.coreWeight_nonneg fun p hp => (D.prime_mem p hp).one_lt.le

theorem intensity_nonneg (D : ArithmeticSieveData) (j : ℕ) : 0 ≤ D.intensity j :=
  sum_nonneg fun d _ => D.coreWeight_nonneg d

theorem totalIntensity_nonneg (D : ArithmeticSieveData) : 0 ≤ D.totalIntensity :=
  sum_nonneg fun j _ => D.intensity_nonneg j

theorem actual_pattern_disjoint (D : ArithmeticSieveData) {u : Finset ℕ}
    (hu : u ⊆ D.shifts) (d : u → Finset ℕ) (n : ℕ)
    (h : ∀ j : u, D.core n j = some (d j)) : DisjointPattern u d := by
  intro i j hij
  apply exactCore_disjoint_of_separated (h i) (h j)
  · exact fun he => hij (Subtype.ext he)
  · intro p hp
    exact D.separated p hp i (hu i.property) j (hu j.property)

theorem factorial_moment_bounds (D : ArithmeticSieveData) (r : ℕ) (ε remainder : ℝ)
    (hraw : D.RawExactPatternEstimate r ε remainder) :
    let E := elementarySum D.shifts D.intensity r
    let C := collisionMoment D.shifts D.family (fun _ d => coreWeight D.primes d)
      DisjointPattern r
    let Q : ℝ := admissiblePatternCount D.shifts D.family DisjointPattern r
    (1 - ε) * (E - C) - Q * remainder ≤
      (∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose r : ℝ)) ∧
    (∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose r : ℝ)) ≤
      (1 + ε) * (E - C) + Q * remainder := by
  apply sieve_factorial_moment_bounds
  · intro u hu d hd n hn hcore
    exact D.actual_pattern_disjoint (mem_powersetCard.mp hu).1 d n hcore
  · intro u hu d hd hg
    exact hraw u hu d (Fintype.mem_piFinset.mpr (Fintype.mem_piFinset.mp hd)) hg

theorem rawExactPatternEstimate_zero (D : ArithmeticSieveData) :
    D.RawExactPatternEstimate 0 0 0 := by
  intro u hu d hd hg
  have hu0 : u = ∅ := card_eq_zero.mp (mem_powersetCard.mp hu).2
  subst u
  simp [patternMass, D.weight_sum]

noncomputable def collisionWeight (D : ArithmeticSieveData) (r : ℕ) : ℝ :=
  collisionMoment D.shifts D.family (fun _ d => coreWeight D.primes d) DisjointPattern r

noncomputable def patternCount (D : ArithmeticSieveData) (r : ℕ) : ℕ :=
  admissiblePatternCount D.shifts D.family DisjointPattern r

theorem collisionWeight_nonneg (D : ArithmeticSieveData) (r : ℕ) : 0 ≤ D.collisionWeight r := by
  apply sum_nonneg
  intro u hu
  apply sum_nonneg
  intro d hd
  exact prod_nonneg fun i hi => D.coreWeight_nonneg (d i)

theorem factorial_moment_error (D : ArithmeticSieveData) (r : ℕ) (ε remainder : ℝ)
    (hε : 0 ≤ ε) (hraw : D.RawExactPatternEstimate r ε remainder) :
    |(∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose r : ℝ)) -
        elementarySum D.shifts D.intensity r| ≤
      ε * elementarySum D.shifts D.intensity r + D.collisionWeight r +
        (D.patternCount r : ℝ) * remainder := by
  have hb := D.factorial_moment_bounds r ε remainder hraw
  dsimp only at hb
  change (1 - ε) * (elementarySum D.shifts D.intensity r - D.collisionWeight r) -
      (D.patternCount r : ℝ) * remainder ≤ _ ∧ _ ≤
      (1 + ε) * (elementarySum D.shifts D.intensity r - D.collisionWeight r) +
        (D.patternCount r : ℝ) * remainder at hb
  have hC := D.collisionWeight_nonneg r
  have hεC := mul_nonneg hε hC
  apply abs_le.mpr
  constructor <;> nlinarith [hb.1, hb.2]

theorem factorial_moment_poisson_error (D : ArithmeticSieveData) (r : ℕ)
    (ε remainder m C : ℝ) (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hatom : ∀ j ∈ D.shifts, D.intensity j ≤ m)
    (hcap : D.totalIntensity ≤ C)
    (hraw : D.RawExactPatternEstimate r ε remainder) :
    |(∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose r : ℝ)) -
        D.totalIntensity ^ r / (r.factorial : ℝ)| ≤
      ε * (D.totalIntensity ^ r / (r.factorial : ℝ)) + D.collisionWeight r +
        (D.patternCount r : ℝ) * remainder +
          (r : ℝ) ^ 2 * m * C ^ (r - 1) / (r.factorial : ℝ) := by
  have hrawerr := D.factorial_moment_error r ε remainder hε hraw
  have hmodel := elementarySum_poisson_error_capped D.shifts D.intensity
    (fun j _ => D.intensity_nonneg j) m C hm hatom hcap r
  have hu := mul_le_mul_of_nonneg_left (elementarySum_le_pow_div_factorial
    D.shifts D.intensity (fun j _ => D.intensity_nonneg j) r) hε
  have ht := abs_sub_le
    (∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose r : ℝ))
    (elementarySum D.shifts D.intensity r) (D.totalIntensity ^ r / (r.factorial : ℝ))
  change |elementarySum D.shifts D.intensity r - D.totalIntensity ^ r / (r.factorial : ℝ)| ≤
    (r : ℝ) ^ 2 * m * C ^ (r - 1) / (r.factorial : ℝ) at hmodel
  change ε * elementarySum D.shifts D.intensity r ≤
    ε * (D.totalIntensity ^ r / (r.factorial : ℝ)) at hu
  linarith

end ArithmeticSieveData

end LambertDigits.Digits.Foundation.Resonant
