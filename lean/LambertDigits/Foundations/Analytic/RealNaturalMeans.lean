import LambertDigits.Digits.Laws.ScalesSelection

/-! From every literal real dyadic scale to the natural mean of an
arbitrary bounded real sequence. The original source endpoints remain exact. -/
noncomputable section
open Filter Finset LambertDigits.Digits.Laws
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: cor:inc-logfrequency (Corollary B.7), the actual prefix
mean of every bounded real sequence follows from its means on all real
dyadic intervals. Both cutoffs are literal real cutoffs. -/
theorem realNaturalMeanOfDyadic (a : ℕ → ℝ) (b : ℝ) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n : ℕ, |a n| ≤ C)
    (h : Tendsto (realScaleMean a) atTop (𝓝 b)) :
    Tendsto (fun X : ℝ => (∑ n ∈ Icc 1 ⌊X⌋₊, a n) / X) atTop (𝓝 b) := by
  let f : ℝ → ℝ := fun X => scalePrefix a X / X - b
  have hb : ∀ᶠ X : ℝ in atTop, |f X| ≤ C + |b| := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hp : |scalePrefix a X / X| ≤ C := by
      rw [abs_div, abs_of_pos hX]
      exact (div_le_iff₀ hX).mpr (scalePrefix_bound a hC ha hX.le)
    exact (abs_sub _ _).trans (add_le_add hp le_rfl)
  have hs : Tendsto (fun X : ℝ => (1 / 2 : ℝ) * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hd0 := ((h.comp hs).sub_const b).const_mul (1 / 2 : ℝ)
  have hd : Tendsto (fun X : ℝ => f X - (1 / 2 : ℝ) * f ((1 / 2 : ℝ) * X))
      atTop (𝓝 0) := by
    have hd0' : Tendsto (fun X : ℝ => (1 / 2 : ℝ) *
        (realScaleMean a ((1 / 2 : ℝ) * X) - b)) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero, Function.comp_apply] using hd0
    apply hd0'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [realScaleMean_eq_prefix a (by positivity)]
    rw [show (2 : ℝ) * ((1 / 2 : ℝ) * X) = X by ring]
    dsimp only [f]
    field_simp [hX.ne']
    <;> ring
  have hz : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_geometric_difference f (C := C + |b|)
      (add_nonneg hC (abs_nonneg _)) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hb hd
  have hh := hz.add_const b
  simpa only [f, sub_add_cancel, zero_add, scalePrefix] using hh

/-- Paper: cor:inc-logfrequency (Corollary B.7), a fixed residue-class
indicator and any fixed normalization are included without a new
probability assumption. The predicate may in particular be a fixed
congruence class. -/
theorem realNaturalMaskedMeanOfDyadic (a : ℕ → ℝ) (P : ℕ → Prop)
    (K b : ℝ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n : ℕ, |a n| ≤ C)
    (h : Tendsto (realScaleMean (fun n => K * if P n then a n else 0))
      atTop (𝓝 b)) :
    Tendsto (fun X : ℝ =>
      K * (∑ n ∈ Icc 1 ⌊X⌋₊, if P n then a n else 0) / X) atTop (𝓝 b) := by
  have hh := realNaturalMeanOfDyadic (fun n => K * if P n then a n else 0) b
    (C := |K| * C) (mul_nonneg (abs_nonneg _) hC) (fun n => ?_) h
  · simpa only [← Finset.mul_sum] using hh
  · rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    split_ifs
    · exact ha n
    · simpa only [abs_zero] using hC

end LambertDigits.Foundations.Analytic
