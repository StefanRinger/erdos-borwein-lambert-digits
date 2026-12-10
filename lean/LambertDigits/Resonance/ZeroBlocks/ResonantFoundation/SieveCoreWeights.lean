import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveRemainderLevel
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveEulerComparison
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveTupleGeometry

/-!
# From actual fundamental-lemma weights to the independent core-count main term

The only supplied object is a pair of finite sieve weights with their
universal Möbius, level and Euler-main-sum properties. All arithmetic and
the selected-prime Euler correction are proved by the imported chain.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant.PrimePatternGeometry

variable (G : PrimePatternGeometry)

theorem prod_assignedCore_inverse :
    (∏ j : G.shifts, ∏ p ∈ G.assignedCore j, (p : ℝ)⁻¹) =
      ∏ p ∈ G.selected, (p : ℝ)⁻¹ := by
  have hf := prod_fiberwise_of_maps_to (s := G.selected) (t := G.shifts)
    (g := G.owner) (fun p hp => G.owner_mem p hp) (fun p : ℕ => (p : ℝ)⁻¹)
  convert! hf using 1
  exact prod_attach G.shifts (fun j => ∏ p ∈ G.assignedCore j, (p : ℝ)⁻¹)

theorem prod_coreWeight_assigned :
    (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)) =
      G.independentEulerProduct / (∏ p ∈ G.selected, p : ℕ) := by
  simp only [coreWeight, prod_mul_distrib, prod_const, card_univ, Fintype.card_coe]
  rw [G.prod_assignedCore_inverse]
  unfold independentEulerProduct
  simp only [prod_inv_distrib, div_eq_mul_inv, Nat.cast_prod]

theorem sieveBaseMass_mul_independentEuler (N : ℕ) :
    G.sieveBaseMass N * G.independentEulerProduct =
      ((N : ℝ) / G.modulus) * ∏ j : G.shifts, coreWeight G.primes (G.assignedCore j) := by
  rw [G.prod_coreWeight_assigned]
  unfold sieveBaseMass
  ring

/-- Classical fundamental-lemma data, stated solely in terms of weights on
finite prime subsets. There is no arithmetic sample, count or probability
inside this certificate. -/
def HasFundamentalWeights (ε Z : ℝ) : Prop :=
  ∃ lo hi : Finset ℕ → ℝ,
    IsLowerFiniteSieve G.primes lo ∧ IsUpperFiniteSieve G.primes hi ∧
    (∀ S ⊆ G.primes, |lo S| ≤ 1) ∧ (∀ S ⊆ G.primes, |hi S| ≤ 1) ∧
    (∀ S ⊆ G.primes, Z < (∏ p ∈ S, p : ℕ) → lo S = 0) ∧
    (∀ S ⊆ G.primes, Z < (∏ p ∈ S, p : ℕ) → hi S = 0) ∧
    (1 - ε) * G.sieveEulerProduct ≤ G.sieveMainSum lo ∧
    G.sieveMainSum hi ≤ (1 + ε) * G.sieveEulerProduct

theorem exactPatternCount_error_euler_of_weights (N : ℕ) {ε Z : ℝ}
    (hZ : 0 ≤ Z) (hr : 1 ≤ G.shifts.card) (H : G.HasFundamentalWeights ε Z) :
    |(exactPatternCount N G.modulus G.residue G.primes G.shifts
      (fun j => G.assignedCore j) : ℝ) - G.sieveBaseMass N * G.sieveEulerProduct| ≤
      G.sieveBaseMass N * ε * G.sieveEulerProduct +
        Z * Real.exp ((G.shifts.card : ℝ) * ∑ p ∈ G.primes, (p : ℝ)⁻¹) := by
  obtain ⟨lo, hi, hlo, hhi, hloB, hhiB, hloS, hhiS, hloM, hhiM⟩ := H
  have hρ : ∀ p ∈ G.primes, (G.localMultiplicity p : ℝ) ≤ G.shifts.card := by
    intro p _hp
    exact_mod_cast G.localMultiplicity_le_card hr p
  exact G.exactPatternCount_error_of_sieve_weights N lo hi hlo hhi G.sieveEulerProduct ε _
    hloM hhiM (G.sieveRemainderSum_le_exp lo hZ hloB hloS hρ)
    (G.sieveRemainderSum_le_exp hi hZ hhiB hhiS hρ)

/-- The independent main term is the actual product of coreWeight masses.
The relative Euler correction is displayed and proved, not suppressed. -/
theorem exactPatternCount_error_core_of_weights (N : ℕ) {ε Z : ℝ}
    (hε : 0 ≤ ε) (hZ : 0 ≤ Z) (hr : 1 ≤ G.shifts.card)
    (hlarge : ∀ p ∈ G.primes, 2 * G.shifts.card ≤ p)
    (H : G.HasFundamentalWeights ε Z) :
    |(exactPatternCount N G.modulus G.residue G.primes G.shifts
      (fun j => G.assignedCore j) : ℝ) -
      ((N : ℝ) / G.modulus) * (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j))| ≤
      ((N : ℝ) / G.modulus) * (ε + (ε + 1) * (Real.exp G.eulerLogError - 1)) *
        (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)) +
      Z * Real.exp ((G.shifts.card : ℝ) * ∑ p ∈ G.primes, (p : ℝ)⁻¹) := by
  have hc := G.exactPatternCount_error_euler_of_weights N hZ hr H
  have he := G.sieveEulerProduct_relative_error hr hlarge
  have hX := G.sieveBaseMass_nonneg N
  have htri := abs_sub_le
    (exactPatternCount N G.modulus G.residue G.primes G.shifts (fun j => G.assignedCore j) : ℝ)
    (G.sieveBaseMass N * G.sieveEulerProduct) (G.sieveBaseMass N * G.independentEulerProduct)
  have hm : |G.sieveBaseMass N * G.sieveEulerProduct -
      G.sieveBaseMass N * G.independentEulerProduct| ≤
        G.sieveBaseMass N * ((Real.exp G.eulerLogError - 1) * G.independentEulerProduct) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hX]
    exact mul_le_mul_of_nonneg_left he hX
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp he).2 (mul_nonneg hX hε)
  rw [G.sieveBaseMass_mul_independentEuler N] at htri
  rw [G.sieveBaseMass_mul_independentEuler N] at hm
  have heq : ((N : ℝ) / G.modulus) * (ε + (ε + 1) * (Real.exp G.eulerLogError - 1)) *
      (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)) =
      G.sieveBaseMass N * (ε + (ε + 1) * (Real.exp G.eulerLogError - 1)) *
        G.independentEulerProduct := by
    rw [show G.sieveBaseMass N * (ε + (ε + 1) * (Real.exp G.eulerLogError - 1)) *
      G.independentEulerProduct = (ε + (ε + 1) * (Real.exp G.eulerLogError - 1)) *
      (G.sieveBaseMass N * G.independentEulerProduct) by ring,
      G.sieveBaseMass_mul_independentEuler N]
    ring
  rw [heq]
  nlinarith

end LambertDigits.Digits.Foundation.Resonant.PrimePatternGeometry
