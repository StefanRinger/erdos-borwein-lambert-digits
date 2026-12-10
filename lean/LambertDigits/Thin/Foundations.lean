import LambertDigits.Applications.Classical.Irrationality
import LambertDigits.Applications.Classical.ThinShift
import LambertDigits.Foundations.Canonical.Pisot_Geometry.ArithmeticAssembly

/-! # The basic bounds from (9.5)

The original notions `IsThin`, `lambertSeries`, `thinTailMass`, and
`fullDivisorSum` are used unchanged. The positive support excludes the
artificial index zero; its coefficient is unrestricted in the series definitions.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The paper's support consists of positive indices. -/
def positiveSupport (c : ℕ → ℤ) : Set ℕ := {a | 0 < a ∧ c a ≠ 0}

/-- The unweighted positive coefficient prefix sum. -/
def coefficientPrefix (c : ℕ → ℤ) (X : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 X, |(c a : ℝ)|

theorem positiveSupport_infinite {c : ℕ → ℤ}
    (h : Set.Infinite {a : ℕ | c a ≠ 0}) :
    (positiveSupport c).Infinite := by
  have hi := h.diff (Set.finite_singleton 0)
  convert hi using 1
  ext a
  simp only [positiveSupport, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]
  omega

/-- The first inequality in (9.5); `a=0` is not a paper index. -/
theorem abs_coefficient_le_mass_mul {c : ℕ → ℤ} (hc : IsThin c)
    {a : ℕ} (ha : 1 ≤ a) :
    |(c a : ℝ)| ≤ reciprocalCoeffMass c * a := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have h := hc.le_tsum a (fun _ _ => by positivity)
  exact (div_le_iff₀ har).mp h

theorem coefficientPrefix_nonneg (c : ℕ → ℤ) (X : ℕ) :
    0 ≤ coefficientPrefix c X := sum_nonneg (fun _ _ => abs_nonneg _)

/-- The third inequality in (9.5), including the coefficient at one. -/
theorem coefficientPrefix_le_mass_mul {c : ℕ → ℤ} (hc : IsThin c) (X : ℕ) :
    coefficientPrefix c X ≤ reciprocalCoeffMass c * X := by
  calc
    coefficientPrefix c X = ∑ a ∈ Icc 1 X, (|(c a : ℝ)| / a) * a := by
      apply sum_congr rfl
      intro a ha
      have hapos : (a : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp ha).1; omega : a ≠ 0)
      exact (div_mul_cancel₀ _ hapos).symm
    _ ≤ ∑ a ∈ Icc 1 X, (|(c a : ℝ)| / a) * X := by
      apply sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.mp ha).2) (by positivity)
    _ = (∑ a ∈ Icc 1 X, |(c a : ℝ)| / a) * X := (sum_mul _ _ _).symm
    _ ≤ reciprocalCoeffMass c * X :=
      mul_le_mul_of_nonneg_right (hc.sum_le_tsum _ (fun _ _ => by positivity)) (Nat.cast_nonneg _)

/-- The sum of the absolute values of all divisor coefficients, including 1. -/
theorem sum_abs_divisors_le_mass_mul {c : ℕ → ℤ} (hc : IsThin c) (n : ℕ) :
    (∑ a ∈ n.divisors, |(c a : ℝ)|) ≤ reciprocalCoeffMass c * n := by
  calc
    _ ≤ coefficientPrefix c n := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha, Nat.divisor_le ha⟩
      · intro a _ _
        exact abs_nonneg _
    _ ≤ _ := coefficientPrefix_le_mass_mul hc n

/-- The second inequality in (9.5). Both sides are zero at the additional index zero. -/
theorem abs_fullDivisorSum_le_mass_mul {c : ℕ → ℤ} (hc : IsThin c) (n : ℕ) :
    |(LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ)| ≤ reciprocalCoeffMass c * n := by
  calc
    _ = |∑ a ∈ n.divisors, (c a : ℝ)| := by simp [LambertDigits.Pisot.Geometry.fullDivisorSum]
    _ ≤ ∑ a ∈ n.divisors, |(c a : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_abs_divisors_le_mass_mul hc n

theorem thinTailMass_nonneg (c : ℕ → ℤ) (H : ℕ) : 0 ≤ thinTailMass c H := by
  rw [← coefficientTail_mass]
  exact tsum_nonneg (fun _ => by positivity)

/-- The last inequality in (9.5), directly from `gcd(a,n) ≤ n`. -/
theorem gcd_tail_mass_le {c : ℕ → ℤ} (hc : IsThin c) (H : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑' a : ℕ, if H < a then |(c a : ℝ)| * (Nat.gcd a n : ℝ) / a else 0) ≤
      (n : ℝ) * thinTailMass c H := by
  let f : ℕ → ℝ := fun a => if H < a then |(c a : ℝ)| * (Nat.gcd a n : ℝ) / a else 0
  let g : ℕ → ℝ := fun a => (n : ℝ) * (|(coefficientTail c H a : ℝ)| / a)
  have hf0 (a : ℕ) : 0 ≤ f a := by dsimp [f]; split_ifs <;> positivity
  have hfg (a : ℕ) : f a ≤ g a := by
    by_cases ha : H < a
    · dsimp [f, g]
      rw [if_pos ha, coefficientTail, if_pos ha]
      calc
        _ ≤ |(c a : ℝ)| * (n : ℝ) / a := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.gcd_le_right a hn) (abs_nonneg _)
        _ = _ := by ring
    · simp [f, g, coefficientTail, ha]
  have hg : Summable g := (hc.coefficientTail H).mul_left (n : ℝ)
  calc
    _ = ∑' a : ℕ, f a := rfl
    _ ≤ ∑' a : ℕ, g a := (hg.of_nonneg_of_le hf0 hfg).tsum_le_tsum hfg hg
    _ = _ := by rw [tsum_mul_left, coefficientTail_mass]

/-- The fourth statement of (9.5): the unweighted coefficient sum is o(X).
Dominated convergence uses precisely the given weighted summability;
no boundedness of the individual c_a is assumed. -/
theorem coefficientPrefix_div_tendsto_zero {c : ℕ → ℤ} (hc : IsThin c) :
    Tendsto (fun X : ℕ => coefficientPrefix c X / (X : ℝ)) atTop (𝓝 0) := by
  let F : ℕ → ℕ → ℝ := fun X a => if a ∈ Icc 1 X then |(c a : ℝ)| / X else 0
  have hlim (a : ℕ) : Tendsto (fun X => F X a) atTop (𝓝 (0 : ℝ)) := by
    by_cases ha : a = 0
    · simp only [ha, F, mem_Icc, Nat.not_succ_le_zero, false_and, if_false]
      exact tendsto_const_nhds
    · have hdiv : Tendsto (fun X : ℕ => |(c a : ℝ)| / (X : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      apply hdiv.congr'
      filter_upwards [eventually_ge_atTop a] with X hX
      simp [F, mem_Icc, Nat.one_le_iff_ne_zero.mpr ha, hX]
  have hbound : ∀ᶠ X : ℕ in atTop, ∀ a : ℕ, ‖F X a‖ ≤ |(c a : ℝ)| / a := by
    apply Eventually.of_forall
    intro X a
    by_cases ha : a ∈ Icc 1 X
    · have haR : (0 : ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
      change ‖if a ∈ Icc 1 X then |(c a : ℝ)| / (X : ℝ) else 0‖ ≤ _
      rw [if_pos ha, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (abs_nonneg (c a : ℝ)) (Nat.cast_nonneg X))]
      exact div_le_div_of_nonneg_left (abs_nonneg _) haR (by exact_mod_cast (mem_Icc.mp ha).2)
    · simp only [F, if_neg ha, norm_zero]
      positivity
  have h := tendsto_tsum_of_dominated_convergence hc hlim hbound
  have heq (X : ℕ) : (∑' a : ℕ, F X a) = coefficientPrefix c X / X := by
    rw [tsum_eq_sum (s := Icc 1 X) (fun a ha => by simp only [F, if_neg ha])]
    simp only [coefficientPrefix, sum_div]
    apply sum_congr rfl
    intro a ha
    simp only [F, if_pos ha]
  simpa only [heq, tsum_zero] using h

/-- The version needed for Lemma after choosing the fixed modulus M.
-/
theorem coefficientPrefix_scaled_div_tendsto_zero {c : ℕ → ℤ} (hc : IsThin c)
    {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun T : ℕ => coefficientPrefix c (3 * T * M) / (T : ℝ))
      atTop (𝓝 0) := by
  have hm : Tendsto (fun T : ℕ => 3 * T * M) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro T
    change T ≤ 3 * T * M
    nlinarith
  have h := ((coefficientPrefix_div_tendsto_zero hc).comp hm).mul_const (3 * (M : ℝ))
  apply (by simpa only [zero_mul, Function.comp_apply] using h :
    Tendsto (fun T : ℕ => (coefficientPrefix c (3 * T * M) / (3 * T * M : ℕ)) *
      (3 * (M : ℝ))) atTop (𝓝 0)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
  have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  push_cast
  field_simp

theorem exists_slice_progression_length {c : ℕ → ℤ} (hc : IsThin c)
    {M I : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I) :
    ∃ T : ℕ, 128 * I ≤ T ∧ coefficientPrefix c (3 * T * M) ≤ (T : ℝ) / (128 * I) := by
  have hε : (0 : ℝ) < 1 / (128 * (I : ℝ)) := by positivity
  have hsmall := (coefficientPrefix_scaled_div_tendsto_zero hc hM).eventually (gt_mem_nhds hε)
  obtain ⟨T, hT, hs⟩ := ((eventually_ge_atTop (128 * I)).and hsmall).exists
  have hTr : (0 : ℝ) < T := by exact_mod_cast (by nlinarith : 0 < T)
  refine ⟨T, hT, ?_⟩
  have h := (div_lt_iff₀ hTr).mp hs
  simpa only [one_div_mul_eq_div] using h.le

end LambertDigits.Thin
