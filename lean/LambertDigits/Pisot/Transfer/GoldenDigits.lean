import LambertDigits.Pisot.Transfer.GoldenPisot
import LambertDigits.Pisot.Geometry.GreedyFoundations
import LambertDigits.Pisot.Geometry.ParryInteger

/-!
# Actual greedy golden-ratio digits

The assertions apply to the full digit sequence in the paper's normalization.
The strict upper endpoint of `[0,1)` is essential for the exclusion of `11`.
-/

noncomputable section
open scoped goldenRatio

namespace LambertDigits.Pisot.Transfer
open LambertDigits.Pisot.Geometry

theorem goldenRatio_inv_eq_sub_one : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

theorem golden_betaMap_mem_Ico (x : ℝ) : betaMap φ x ∈ Set.Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem golden_iterate_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    (betaMap φ)^[n] x ∈ Set.Ico 0 1 := by
  cases n with
  | zero => simpa using hx
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact golden_betaMap_mem_Ico _

theorem golden_greedyDigit_lt_two {x : ℝ} (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    greedyDigit φ x n < 2 := by
  have hy := golden_iterate_mem_Ico hx n
  change ⌊φ * ((betaMap φ)^[n] x)⌋₊ < 2
  apply (Nat.floor_lt (mul_nonneg Real.goldenRatio_pos.le hy.1)).mpr
  have hmul := mul_lt_mul_of_pos_left hy.2 Real.goldenRatio_pos
  norm_num only [Nat.cast_ofNat, mul_one] at hmul ⊢
  exact hmul.trans Real.goldenRatio_lt_two

theorem golden_greedyDigit_one_next_zero {x : ℝ} (hx : x ∈ Set.Ico 0 1)
    (n : ℕ) (hn : greedyDigit φ x n = 1) :
    greedyDigit φ x (n + 1) = 0 := by
  let y := (betaMap φ)^[n] x
  have hy : y ∈ Set.Ico 0 1 := golden_iterate_mem_Ico hx n
  have hny : ⌊φ * y⌋₊ = 1 := hn
  have hbounds := (Nat.floor_eq_iff (mul_nonneg Real.goldenRatio_pos.le hy.1)).mp hny
  have hfloor : ⌊φ * y⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    simpa using hbounds
  have hmap : betaMap φ y = φ * y - 1 := by
    simp only [betaMap, Int.fract, hfloor, Int.cast_one]
  have hmul : φ * y < φ := by
    simpa using mul_lt_mul_of_pos_left hy.2 Real.goldenRatio_pos
  have hnext : φ * betaMap φ y < 1 := by
    rw [hmap]
    have hh := mul_lt_mul_of_pos_left hmul Real.goldenRatio_pos
    nlinarith [Real.goldenRatio_sq]
  unfold greedyDigit
  rw [Function.iterate_succ_apply']
  exact Nat.floor_eq_zero.mpr hnext

/-- Every digit of the paper's full golden expansion is zero or one. -/
theorem golden_fullGreedyDigits_binary (t : ℝ) (n : ℕ) :
    fullGreedyDigits φ t n = 0 ∨ fullGreedyDigits φ t n = 1 := by
  have h := golden_greedyDigit_lt_two
    (normalizedValue_mem_Ico Real.one_lt_goldenRatio t) n
  change fullGreedyDigits φ t n < 2 at h
  omega

/-- The full greedy golden expansion has no adjacent pair `11`. -/
theorem golden_fullGreedyDigits_no11 (t : ℝ) (n : ℕ) :
    ¬ (fullGreedyDigits φ t n = 1 ∧ fullGreedyDigits φ t (n + 1) = 1) := by
  rintro ⟨hn, hn1⟩
  have hz := golden_greedyDigit_one_next_zero
    (normalizedValue_mem_Ico Real.one_lt_goldenRatio t) n hn
  change fullGreedyDigits φ t (n + 1) = 0 at hz
  omega

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.golden_fullGreedyDigits_binary
#print axioms LambertDigits.Pisot.Transfer.golden_fullGreedyDigits_no11
