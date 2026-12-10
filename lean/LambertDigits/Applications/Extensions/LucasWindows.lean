

import LambertDigits.Pisot.Transfer.ThinSupportMean

/-!
# Sparse positive coefficient windows tend to zero in natural density

The window is split into its future and finite past parts. The existing
bounded-response convolution theorem is applied to each summand clipped at
one. This proves convergence in density even when the untruncated windows
do not tend to zero in Cesaro mean.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Galois

def lucasForward (u : ℕ → ℤ) (q : ℝ) (m j : ℕ) : ℝ :=
  |(u (m + j + 1) : ℝ)| * q ^ (j + 1)

def lucasBackward (u : ℕ → ℤ) (q : ℝ) (m j : ℕ) : ℝ :=
  if j < m then |(u (m - j) : ℝ)| * q ^ j else 0

/-- The literal bilateral positive window, with coefficients at zero and
negative arguments omitted. -/
def lucasWindow (u : ℕ → ℤ) (q : ℝ) (m : ℕ) : ℝ :=
  (∑' j : ℕ, lucasForward u q m j) + ∑' j : ℕ, lucasBackward u q m j

theorem lucasBackward_summable (u : ℕ → ℤ) (q : ℝ) (m : ℕ) :
    Summable (lucasBackward u q m) := by
  apply summable_of_ne_finset_zero (s := range m)
  intro j hj
  simp only [mem_range] at hj
  simp only [lucasBackward, if_neg hj]

theorem lucasBackward_tsum (u : ℕ → ℤ) (q : ℝ) (m : ℕ) :
    (∑' j : ℕ, lucasBackward u q m j) =
      ∑ j ∈ range m, |(u (m - j) : ℝ)| * q ^ j := by
  rw [tsum_eq_sum (s := range m) (fun j hj => by
    have hj' : ¬ j < m := by simpa only [mem_range] using hj
    simp only [lucasBackward, if_neg hj'])]
  apply sum_congr rfl
  intro j hj
  simp only [lucasBackward, if_pos (mem_range.mp hj)]

theorem lucas_geometric_weighted_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 2) * q ^ (j + 1)) := by
  have hqn : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hg : Summable (fun j : ℕ => q ^ j) := summable_geometric_of_norm_lt_one hqn
  have hj : Summable (fun j : ℕ => (j : ℝ) * q ^ j) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hqn
  apply ((hj.add (hg.mul_left 2)).mul_right q).congr
  intro j
  rw [pow_succ]
  ring

theorem lucasForward_summable {u : ℕ → ℤ} {C q : ℝ}
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    Summable (lucasForward u q m) :=
  LambertDigits.Pisot.Geometry.summable_abs_forward_convolution hC hmean
    (fun j => pow_nonneg hq0 (j + 1))
    (lucas_geometric_weighted_summable hq0 hq1) m

theorem lucasWindow_nonneg (u : ℕ → ℤ) {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    0 ≤ lucasWindow u q m := by
  apply add_nonneg
  · exact tsum_nonneg (fun j => mul_nonneg (abs_nonneg _) (pow_nonneg hq _))
  · apply tsum_nonneg
    intro j
    dsimp only [lucasBackward]
    split_ifs <;> positivity

theorem min_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  by_cases ha1 : a ≤ 1
  · by_cases hb1 : b ≤ 1
    · rw [min_eq_right ha1, min_eq_right hb1]
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge hb1)]
      exact (min_le_left _ _).trans (by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) ha])
  · rw [min_eq_left (le_of_not_ge ha1)]
    exact (min_le_left _ _).trans (by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) hb])

theorem min_one_tsum_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hs : Summable a) : min 1 (∑' j : ℕ, a j) ≤ ∑' j : ℕ, min 1 (a j) := by
  have hc : Summable (fun j => min 1 (a j)) :=
    hs.of_nonneg_of_le (fun j => le_min (by norm_num) (ha j))
      (fun j => min_le_right _ _)
  by_cases hlarge : ∃ j, 1 ≤ a j
  · obtain ⟨j, hj⟩ := hlarge
    apply (min_le_left _ _).trans
    have hsingle := Summable.le_tsum hc j
      (fun i _ => le_min (by norm_num) (ha i))
    simpa only [min_eq_left hj] using hsingle
  · have heq : (fun j => min 1 (a j)) = a := by
      funext j
      exact min_eq_right (le_of_lt (lt_of_not_ge (fun h => hlarge ⟨j, h⟩)))
    rw [heq]
    exact min_le_right _ _

theorem clipped_forward_support (u : ℕ → ℤ) (q e : ℝ) (m j : ℕ) :
    min 1 (e * lucasForward u q m j) ≤
      LambertDigits.Pisot.Transfer.coefficientSupportIndicator u (m + j + 1) := by
  by_cases hu : u (m + j + 1) = 0
  · simp only [LambertDigits.Pisot.Transfer.coefficientSupportIndicator, hu, if_true,
      lucasForward, Int.cast_zero, abs_zero, zero_mul, mul_zero, min_self]
    norm_num
  · simpa only [LambertDigits.Pisot.Transfer.coefficientSupportIndicator, hu, if_false] using
      min_le_left (1 : ℝ) (e * lucasForward u q m j)

theorem clipped_backward_support (u : ℕ → ℤ) (q e : ℝ) (m j : ℕ) :
    min 1 (e * lucasBackward u q m j) ≤
      if j < m then LambertDigits.Pisot.Transfer.coefficientSupportIndicator u (m - j) else 0 := by
  by_cases hj : j < m
  · rw [if_pos hj]
    by_cases hu : u (m - j) = 0
    · simp [LambertDigits.Pisot.Transfer.coefficientSupportIndicator, lucasBackward, hj, hu]
    · simp only [LambertDigits.Pisot.Transfer.coefficientSupportIndicator, hu, if_false]
      exact min_le_left _ _
  · simp [lucasBackward, hj]

/-- Natural density zero of every fixed positive-level exceptional set. -/
theorem lucasWindow_bad_density_zero {u : ℕ → ℤ} {C q : ℝ}
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K)
    (hu : LambertDigits.Pisot.Transfer.SparseCoefficientSupport u)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ =>
      (((Icc 1 N).filter (fun m => ε ≤ lucasWindow u q m)).card : ℝ) / N)
      atTop (𝓝 0) := by
  classical
  let F (m j : ℕ) := min 1 (ε⁻¹ * lucasForward u q m j)
  let G (m j : ℕ) := min 1 (ε⁻¹ * lucasBackward u q m j)
  have hF0 (m j : ℕ) : 0 ≤ F m j :=
    le_min (by norm_num) (mul_nonneg (inv_nonneg.mpr hε.le)
      (mul_nonneg (abs_nonneg _) (pow_nonneg hq0 _)))
  have hG0 (m j : ℕ) : 0 ≤ G m j := by
    apply le_min (by norm_num)
    apply mul_nonneg (inv_nonneg.mpr hε.le)
    dsimp only [lucasBackward]
    split_ifs <;> positivity
  have hFmean : Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, ∑' j, F m j) / N)
      atTop (𝓝 0) := by
    apply LambertDigits.Pisot.Transfer.sparse_forward_response_mean_zero hC hmean hu
      (w := fun j => ε⁻¹ * q ^ (j + 1))
      (fun j => mul_nonneg (inv_nonneg.mpr hε.le) (pow_nonneg hq0 _))
      ?_ hF0 (fun m j => clipped_forward_support u q ε⁻¹ m j)
    · intro m j
      dsimp only [F, lucasForward]
      calc
        _ ≤ ε⁻¹ * (|(u (m + j + 1) : ℝ)| * q ^ (j + 1)) := min_le_right _ _
        _ = _ := by ring
    · apply ((lucas_geometric_weighted_summable hq0 hq1).mul_left ε⁻¹).congr
      intro j
      ring
  have hGmean : Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, ∑' j, G m j) / N)
      atTop (𝓝 0) := by
    apply LambertDigits.Pisot.Transfer.sparse_backward_response_mean_zero hC hmean hu
      (w := fun j => ε⁻¹ * q ^ j)
      (fun j => mul_nonneg (inv_nonneg.mpr hε.le) (pow_nonneg hq0 _))
      ((summable_geometric_of_abs_lt_one (by simpa only [abs_of_nonneg hq0]
        using hq1)).mul_left ε⁻¹)
      hG0 (fun m j => clipped_backward_support u q ε⁻¹ m j)
    intro m j
    by_cases hj : j < m
    · dsimp only [G, lucasBackward]
      rw [if_pos hj, if_pos hj]
      calc
        _ ≤ ε⁻¹ * (|(u (m - j) : ℝ)| * q ^ j) := min_le_right _ _
        _ = _ := by ring
    · simp [G, lucasBackward, hj]
  have hmajor (m : ℕ) :
      (if ε ≤ lucasWindow u q m then (1 : ℝ) else 0) ≤
        (∑' j, F m j) + ∑' j, G m j := by
    by_cases hm : ε ≤ lucasWindow u q m
    · rw [if_pos hm]
      have hscale : 1 ≤ ε⁻¹ * lucasWindow u q m := by
        have ht := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hε.le)
        simpa only [inv_mul_cancel₀ (ne_of_gt hε)] using ht
      have hforward := lucasForward_summable hC hmean hq0 hq1 m
      have hbackward := lucasBackward_summable u q m
      have hf0 (j : ℕ) : 0 ≤ ε⁻¹ * lucasForward u q m j :=
        mul_nonneg (inv_nonneg.mpr hε.le)
          (mul_nonneg (abs_nonneg _) (pow_nonneg hq0 _))
      have hg0 (j : ℕ) : 0 ≤ ε⁻¹ * lucasBackward u q m j := by
        apply mul_nonneg (inv_nonneg.mpr hε.le)
        dsimp only [lucasBackward]
        split_ifs <;> positivity
      calc
        (1 : ℝ) = min 1 (ε⁻¹ * lucasWindow u q m) := (min_eq_left hscale).symm
        _ = min 1 ((∑' j, ε⁻¹ * lucasForward u q m j) +
            ∑' j, ε⁻¹ * lucasBackward u q m j) := by
          rw [tsum_mul_left, tsum_mul_left, ← mul_add]
          rfl
        _ ≤ min 1 (∑' j, ε⁻¹ * lucasForward u q m j) +
            min 1 (∑' j, ε⁻¹ * lucasBackward u q m j) :=
          min_one_add_le (tsum_nonneg hf0) (tsum_nonneg hg0)
        _ ≤ (∑' j, F m j) + ∑' j, G m j :=
          add_le_add (min_one_tsum_le hf0 (hforward.mul_left ε⁻¹))
            (min_one_tsum_le hg0 (hbackward.mul_left ε⁻¹))
    · rw [if_neg hm]
      exact add_nonneg (tsum_nonneg (hF0 m)) (tsum_nonneg (hG0 m))
  have hlimit := hFmean.add hGmean
  simp only [zero_add] at hlimit
  apply squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun N => ?_) hlimit
  rw [← add_div, ← sum_add_distrib, Finset.natCast_card_filter]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun m _ => hmajor m))
    (Nat.cast_nonneg N)

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.lucasWindow_bad_density_zero
