import LambertDigits.Foundations.Analytic.OriginalWeightedHeightTail

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-weighted-tail (Equation 3.13), averaged genuine
source-tail bound at every real scale and every integer cutoff. -/
theorem originalTailWindowBound {r : ℕ} (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q Y : ℝ), 0 ≤ q → q < 1 → 1 ≤ Y → ∀ R : ℕ,
      (1 / Y) * (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2*Y⌋₊,
        ∑' n : ℕ, if 0 < n ∧ (m : ℤ)+R < d.height r n then
          |originalSourceWeight d r n| * q ^ (d.height r n-m).toNat else 0) ≤
      A * ∑' j : ℕ, if R < j then q^j * (1+j/Y) else 0 := by
  obtain ⟨A,hA,hwindow⟩ := originalHeightWindowMassBound d hr
  refine ⟨A,hA,?_⟩
  intro q Y hq0 hq1 hY R
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  let M := Ioc ⌊Y⌋₊ ⌊2*Y⌋₊
  let f : ℕ → ℕ → ℝ := fun m j =>
    if R < j then q^j * originalHeightMass d r ((m : ℤ)+j) else 0
  have hsf (m : ℕ) : Summable (f m) := by
    have hs := (originalWeightedHeightMassSummable d hr hq0 hq1 m).indicator {j | R < j}
    apply hs.congr
    intro j
    dsimp only [f]
    by_cases hj : R < j
    · rw [Set.indicator_of_mem (s := {j : ℕ | R < j}) hj, if_pos hj]
    · rw [Set.indicator_of_notMem (s := {j : ℕ | R < j}) hj, if_neg hj]
  have hg := summable_geometric_of_norm_lt_one hnorm
  have hj := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hmaj : Summable (fun j : ℕ => A * q^j * (Y+j)) := by
    convert (hg.mul_left (A*Y)).add (hj.mul_left A) using 1
    ext j
    ring
  have hmajor : Summable (fun j : ℕ => if R < j then A*q^j*(Y+j) else 0) := by
    apply (hmaj.indicator {j | R < j}).congr
    intro j
    by_cases hj : R < j
    · rw [Set.indicator_of_mem (s := {j : ℕ | R < j}) hj, if_pos hj]
    · rw [Set.indicator_of_notMem (s := {j : ℕ | R < j}) hj, if_neg hj]
  have hsum : (∑ m ∈ M, ∑' j, f m j) ≤
      ∑' j : ℕ, if R < j then A*q^j*(Y+j) else 0 := by
    rw [← Summable.tsum_finsetSum (fun m hm => hsf m)]
    apply Summable.tsum_le_tsum
    · intro j
      by_cases hj : R < j
      · simp only [f,hj,if_true]
        rw [← mul_sum]
        have hb := mul_le_mul_of_nonneg_left (hwindow Y hY j) (pow_nonneg hq0 j)
        dsimp only [M]
        nlinarith [hb]
      · simp [f,hj]
    · exact summable_sum (fun m hm => hsf m)
    · exact hmajor
  have hnormsum : (1/Y) * (∑' j : ℕ, if R < j then A*q^j*(Y+j) else 0) =
      A * ∑' j : ℕ, if R < j then q^j*(1+j/Y) else 0 := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro j
    split_ifs
    · field_simp
    · simp
  calc
    _ = (1/Y) * (∑ m ∈ M, ∑' j, f m j) := by
      congr 1
      apply sum_congr rfl
      intro m hm
      exact originalWeightedTailByHeight d hr hq0 hq1 m R
    _ ≤ (1/Y) * (∑' j : ℕ, if R < j then A*q^j*(Y+j) else 0) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := hnormsum

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.originalTailWindowBound
