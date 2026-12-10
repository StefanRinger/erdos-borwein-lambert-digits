import LambertDigits.MultiValue.Model.Resonant.Data
import LambertDigits.MultiValue.Model.ResonantPrimeAtoms
import LambertDigits.Foundations.Canonical.Resonance_Geometry.ModelTests

/-! # The true finite weighted Bernoulli exponent law

the law is the image of the full independent prime
model by the actual positive class-weight sum. Its normalization and its
arithmetic-subset expectation are exact equalities.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution
open LambertDigits.Arithmetic.Model.ModelBandMoments LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Resonant.Data
variable {c R : ℕ} (d : Data c R)

/-- the genuine weighted exponent of a finite model subset.
-/
def subsetWeight (P : Finset ℕ) (D : Finset ↥P) : ℕ := ∑ p ∈ D, d.primeWeight p

/-- the atom of the literal full Bernoulli subset law.
-/
def weightedAtom (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ D ∈ P.powerset with d.primeSum D = k, LambertDigits.Digits.Foundation.Resonant.bernoulliWeight P D

/-- the full weighted exponent distribution.
-/
def weightedBernoulliLaw (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    DiscreteDistribution ℕ :=
  (product (fun p : P => (p.val : ℝ)⁻¹)
    (fun p => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun p => by
      have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast (hP p p.property).one_lt.le
      simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp)).image
      (fun z => d.primeSum (boolPrimeSubset P z))

/-- the full prime-subset model has exactly the
weighted exponent law, before any core cutoff or residue conditioning.
-/
theorem primeSubsetLaw_weighted_image (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (primeSubsetLaw P (fun p => (hP p p.property).pos)).image (d.subsetWeight P) =
      d.weightedBernoulliLaw P hP := by
  unfold primeSubsetLaw weightedBernoulliLaw
  rw [natBernoulliProduct_eq_bool_image, image_composition, image_composition]
  simp only [one_div]
  congr 1
  funext z
  unfold subsetWeight primeSum boolPrimeSubset
  rw [sum_map]
  apply sum_congr
  · ext p
    cases hp : z p <;> simp [hitsSet, hp]
  · intro p _
    rfl

/-- the countable image mass is the literal finite
sum of Bernoulli subset products.
-/
theorem weightedBernoulliLaw_mass (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ) :
    (d.weightedBernoulliLaw P hP).mass k = d.weightedAtom P k := by
  unfold weightedBernoulliLaw weightedAtom
  rw [image_mass, tsum_fintype, sum_filter]
  apply sum_bij (fun z _ => boolPrimeSubset P z)
  · intro z _
    exact mem_powerset.mpr (boolPrimeSubset_subset P z)
  · intro z _ z' _ h
    exact boolPrimeSubset_injective P h
  · intro D hD
    obtain ⟨z, hz⟩ := boolPrimeSubset_surjective P D (mem_powerset.mp hD)
    exact ⟨z, mem_univ _, hz⟩
  · intro z _
    rw [bool_prime_product_mass (fun p : ℕ => (p : ℝ)⁻¹) P]
    simp only [LambertDigits.Digits.Foundation.Resonant.bernoulliWeight,
      LambertDigits.Digits.Foundation.Resonant.bernoulliLawWeight, one_div]

/-- every weighted atom is nonnegative.
-/
theorem weightedAtom_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ) :
    0 ≤ d.weightedAtom P k := by
  rw [← d.weightedBernoulliLaw_mass P hP k]
  exact (d.weightedBernoulliLaw P hP).nonneg k

/-- the exact finite support is bounded by the maximum weight.
-/
theorem subsetWeight_le (P : Finset ℕ) (D : Finset ↥P) :
    d.subsetWeight P D ≤ R * P.card := by
  calc
    _ ≤ ∑ _p ∈ D, R := sum_le_sum (fun p _ => d.primeWeight_le p)
    _ = R * D.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left R (by simpa only [Fintype.card_coe] using card_le_univ D)

/-- every full-subset expectation is exactly the
finite expectation under the weighted exponent atoms.
-/
theorem primeSubsetLaw_weighted_expectation (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (G : ℕ → ℝ) :
    (∑ D : Finset ↥P, (primeSubsetLaw P (fun p => (hP p p.property).pos)).mass D *
      G (d.subsetWeight P D)) =
    ∑ k ∈ range (R * P.card + 1), d.weightedAtom P k * G k := by
  have hm (k : ℕ) : d.weightedAtom P k =
      ∑ D : Finset ↥P, if d.subsetWeight P D = k then
        (primeSubsetLaw P (fun p => (hP p p.property).pos)).mass D else 0 := by
    rw [← d.weightedBernoulliLaw_mass P hP, ← d.primeSubsetLaw_weighted_image P hP,
      image_mass, tsum_fintype]
    apply sum_congr rfl
    intro D _
    split_ifs <;> rfl
  simp_rw [hm, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  have hcard : d.subsetWeight P D < R * P.card + 1 := Nat.lt_succ_of_le (d.subsetWeight_le P D)
  simp [ite_mul, mem_range, hcard, eq_comm]

/-- the actual finite weighted law has total mass one.
-/
theorem weightedAtom_sum_range (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ k ∈ range (R * P.card + 1), d.weightedAtom P k = 1 := by
  have hh := d.primeSubsetLaw_weighted_expectation P hP (fun _ => 1)
  simp only [mul_one] at hh
  rw [← hh]
  exact (hasSum_fintype _).unique (primeSubsetLaw P (fun p => (hP p p.property).pos)).sum

end LambertDigits.MultiValue.Model.Resonant.Data
