import LambertDigits.Arithmetic.Model.Deletion
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exact local residue counts for the correction-support sieve -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology

namespace LambertDigits.NumberFields.Quadratic

/-- The residues modulo p squared whose p-adic valuation is not one. -/
def primeAvoidOneResidues (p : ℕ) : Finset ℕ :=
  insert 0 ((range (p ^ 2)).filter (fun a => ¬ p ∣ a))

theorem primeAvoidOneResidues_subset {p : ℕ} (hp : 0 < p) :
    primeAvoidOneResidues p ⊆ range (p ^ 2) := by
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact mem_range.mpr (pow_pos hp _)
  · exact (mem_filter.mp ha).1

theorem primeAvoidOneResidues_card {p : ℕ} (hp : 0 < p) :
    (primeAvoidOneResidues p).card = p ^ 2 - p + 1 := by
  have hzero : 0 ∉ (range (p ^ 2)).filter (fun a => ¬ p ∣ a) := by simp
  rw [primeAvoidOneResidues, card_insert_of_notMem hzero]
  have hdiv : p ∣ p ^ 2 := ⟨p, by simp [pow_two]⟩
  have hcard : ((range (p ^ 2)).filter (fun a => p ∣ a)).card = p := by
    rw [LambertDigits.Arithmetic.Model.range_dvd_card_of_dvd hp hdiv]
    rw [pow_two, Nat.mul_div_right p hp]
  have hsum := card_filter_add_card_filter_not (s := range (p ^ 2))
    (fun a => p ∣ a)
  rw [hcard, card_range] at hsum
  omega

theorem mem_primeAvoidOneResidues_mod_iff {p : ℕ} (hp : 0 < p) (n : ℕ) :
    n % (p ^ 2) ∈ primeAvoidOneResidues p ↔ p ^ 2 ∣ n ∨ ¬ p ∣ n := by
  have hdiv : p ∣ p ^ 2 := ⟨p, by simp [pow_two]⟩
  have hmod : p ∣ n % (p ^ 2) ↔ p ∣ n := by
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd n hdiv]
  have hz : n % (p ^ 2) = 0 ↔ p ^ 2 ∣ n := Nat.dvd_iff_mod_eq_zero.symm
  simp only [primeAvoidOneResidues, mem_insert, mem_filter, mem_range,
    Nat.mod_lt n (pow_pos hp _), true_and, hz, hmod]

theorem primeAvoidOne_density_le_exp {p : ℕ} (hp : 2 ≤ p) :
    ((primeAvoidOneResidues p).card : ℝ) / (p : ℝ) ^ 2 ≤
      Real.exp (-((1 / 2 : ℝ) * (p : ℝ)⁻¹)) := by
  have hp0 : 0 < p := by omega
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hle : p ≤ p ^ 2 := by nlinarith
  rw [primeAvoidOneResidues_card hp0, Nat.cast_add, Nat.cast_sub hle,
    Nat.cast_pow, Nat.cast_one]
  have hmul : (p : ℝ) ^ 2 * (p : ℝ)⁻¹ = (p : ℝ) := by
    field_simp
  have hbound : ((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 2 ≤
      1 - (1 / 2 : ℝ) * (p : ℝ)⁻¹ := by
    apply (div_le_iff₀ (sq_pos_of_pos hpr)).mpr
    nlinarith
  have hexp := Real.add_one_le_exp (-((1 / 2 : ℝ) * (p : ℝ)⁻¹))
  linarith

theorem primeAvoidOne_product_le_exp (P : Finset ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, ((primeAvoidOneResidues p).card : ℝ) / (p : ℝ) ^ 2) ≤
      Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (p : ℝ)⁻¹) := by
  calc
    _ ≤ ∏ p ∈ P, Real.exp (-((1 / 2 : ℝ) * (p : ℝ)⁻¹)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        positivity
      · intro p hp
        exact primeAvoidOne_density_le_exp (hP p hp)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.primeAvoidOneResidues_card
#print axioms LambertDigits.NumberFields.Quadratic.primeAvoidOne_product_le_exp
