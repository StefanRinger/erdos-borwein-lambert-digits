import LambertDigits.Foundations.Analytic.OriginalWeightedHeightTail

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:res-weighted-tail (Equation 3.13), the explicit
geometric first-moment tail, uniformly for all real Y≥1. -/
theorem weightedGeometricTailBound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ R : ℕ,
      (∑' j : ℕ, if R < j then q^j*(1+j/Y) else 0) ≤
        C*q^R*(1+(R+1)/Y) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hg := summable_geometric_of_norm_lt_one hnorm
  have hj := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  let C := (1-q)⁻¹ + q/(1-q)^2
  have hC : 0 < C := add_pos_of_pos_of_nonneg (inv_pos.mpr (by linarith)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro Y hY R
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hYinv : 0 ≤ Y⁻¹ := inv_nonneg.mpr hY0.le
  have hYinv1 : Y⁻¹ ≤ 1 := by simpa using inv_le_one_of_one_le₀ hY
  have hbase : Summable (fun j : ℕ => q^j*(1+j/Y)) := by
    convert hg.add (hj.mul_right Y⁻¹) using 1
    ext j
    ring
  let f : ℕ → ℝ := fun j => if R < j then q^j*(1+j/Y) else 0
  have hf : Summable f := by
    apply (hbase.indicator {j : ℕ | R < j}).congr
    intro j
    dsimp only [f]
    by_cases hj : R < j
    · rw [Set.indicator_of_mem (s := {j : ℕ | R < j}) hj, if_pos hj]
    · rw [Set.indicator_of_notMem (s := {j : ℕ | R < j}) hj, if_neg hj]
  have hshift : (∑' j, f j) = ∑' k : ℕ, q^(k+(R+1))*(1+(k+(R+1):ℕ)/Y) := by
    have he := hf.sum_add_tsum_nat_add (R+1)
    have hz : (∑ j ∈ range (R+1), f j) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp only [mem_range] at hj
      exact if_neg (by omega)
    rw [hz, zero_add] at he
    rw [← he]
    apply tsum_congr
    intro k
    exact if_pos (by omega)
  have hlin : Summable (fun k : ℕ => q^k*((k:ℝ)+1)) := by
    convert hj.add hg using 1
    ext k
    ring
  have hvalue : (∑' k : ℕ, q^k*((k:ℝ)+1)) = C := by
    have he : (fun k : ℕ => q^k*((k:ℝ)+1)) = (fun k : ℕ => (k:ℝ)*q^k+q^k) := by
      funext k
      ring
    rw [he, hj.tsum_add hg, tsum_coe_mul_geometric_of_norm_lt_one hnorm,
      tsum_geometric_of_norm_lt_one hnorm]
    exact add_comm _ _
  have hK0 : 0 ≤ 1+(R+1:ℝ)/Y := by positivity
  have hmajor := hlin.mul_left (q^R*(1+(R+1:ℝ)/Y))
  have hb : (∑' k : ℕ, q^(k+(R+1))*(1+(k+(R+1):ℕ)/Y)) ≤
      ∑' k : ℕ, (q^R*(1+(R+1:ℝ)/Y))*(q^k*((k:ℝ)+1)) := by
    apply Summable.tsum_le_tsum
    · intro k
      have hfactor : 1+((k+(R+1):ℕ):ℝ)/Y ≤ (1+(R+1:ℝ)/Y)*((k:ℝ)+1) := by
        push_cast
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        simp only [div_eq_mul_inv]
        nlinarith [mul_nonneg (mul_nonneg hR hk) hYinv]
      have hpower : q^(k+(R+1)) ≤ q^R*q^k := by
        rw [pow_add, pow_succ]
        nlinarith [mul_nonneg (pow_nonneg hq0 k) (pow_nonneg hq0 R), hq1.le]
      have hn : 0 ≤ 1+((k+(R+1):ℕ):ℝ)/Y := by positivity
      calc
        _ ≤ (q^R*q^k)*((1+(R+1:ℝ)/Y)*((k:ℝ)+1)) :=
          mul_le_mul hpower hfactor hn (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hq0 _))
        _ = _ := by ring
    · have htail := (summable_nat_add_iff (R+1)).mpr hbase
      exact htail
    · exact hmajor
  change (∑' j, f j) ≤ _
  rw [hshift]
  calc
    _ ≤ _ := hb
    _ = _ := by rw [tsum_mul_left,hvalue]; ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.weightedGeometricTailBound
