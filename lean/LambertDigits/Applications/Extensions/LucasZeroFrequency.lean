

import LambertDigits.Applications.Extensions.LucasPolynomial

/-! # Natural zero frequency of the literal full greedy digit sequence -/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Galois

def fullGreedyZeroNaturalFrequency (β x : ℝ) (N : ℕ) : ℝ :=
  (((range N).filter (fun n => fullGreedyDigits β x n = 0)).card : ℝ) / N

theorem normalizedValue_eq_self_of_Ico {β x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    normalizedValue β x = x := by
  have hex : ∃ M : ℕ, |x| < β ^ M := by
    refine ⟨0, ?_⟩
    simpa only [pow_zero, abs_of_nonneg hx.1] using hx.2
  have hz : Nat.find hex = 0 := (Nat.find_eq_zero hex).mpr
    (by simpa only [pow_zero, abs_of_nonneg hx.1] using hx.2)
  have hnorm : normalizationExponent β x = 0 := by
    unfold normalizationExponent
    rw [dif_pos hex]
    exact hz
  rw [normalizedValue, hnorm, pow_zero, div_one, abs_of_nonneg hx.1]

namespace PositiveQuadratic

theorem nonzero_count_le_window {u : ℕ → ℤ} (hu : ∀ n, 0 ≤ u n)
    {β ξ : ℝ} {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) ξ)
    (hξ : ξ ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    ((range N).filter (fun n => fullGreedyDigits β ξ n ≠ 0)).card ≤
      ((Icc 1 N).filter (fun m => 1 ≤ lucasWindow u β⁻¹ m)).card := by
  classical
  apply card_le_card_of_injOn (fun n : ℕ => n + 1)
  · intro n hn
    have hn' := mem_filter.mp hn
    change n + 1 ∈ (Icc 1 N).filter (fun m => 1 ≤ lucasWindow u β⁻¹ m)
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, by have := mem_range.mp hn'.1; omega⟩, ?_⟩
    by_contra hbad
    have hz := digit_zero_of_window hu hβ2 hconj hs hξ.2
      (by omega : 1 ≤ n + 1) (lt_of_not_ge hbad)
    apply hn'.2
    rw [fullGreedyDigits, normalizedValue_eq_self_of_Ico hξ]
    simpa only [Nat.add_sub_cancel] using hz
  · intro a _ b _ hab
    change a + 1 = b + 1 at hab
    omega

/-- No symbolic digit coding is substituted: the count uses fullGreedyDigits. -/
theorem zero_natural_frequency {u : ℕ → ℤ} (hu : ∀ n, 0 ≤ u n)
    {β ξ C : ℝ} {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) ξ)
    (hξ : ξ ∈ Set.Ico (0 : ℝ) 1) (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K)
    (hsparse : LambertDigits.Pisot.Transfer.SparseCoefficientSupport u) :
    Tendsto (fullGreedyZeroNaturalFrequency β ξ) atTop (𝓝 1) := by
  classical
  have hβ : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  have hbad := lucasWindow_bad_density_zero hC hmean hsparse
    (inv_nonneg.mpr hβ0.le) (inv_lt_one_of_one_lt₀ hβ) (by norm_num : (0 : ℝ) < 1)
  have hnz : Tendsto (fun N : ℕ =>
      (((range N).filter (fun n => fullGreedyDigits β ξ n ≠ 0)).card : ℝ) / N)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun N => ?_) hbad
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast nonzero_count_le_window hu hβ2 hconj hs hξ N)
      (Nat.cast_nonneg N)
  have hlimit := (tendsto_const_nhds (x := (1 : ℝ))).sub hnz
  simp only [sub_zero] at hlimit
  apply hlimit.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hcount := card_filter_add_card_filter_not (s := range N)
    (fun n => fullGreedyDigits β ξ n = 0)
  rw [card_range] at hcount
  have hcountR :
      (((range N).filter (fun n => fullGreedyDigits β ξ n = 0)).card : ℝ) +
      (((range N).filter (fun n => fullGreedyDigits β ξ n ≠ 0)).card : ℝ) = N := by
    exact_mod_cast hcount
  change 1 - _ = _
  unfold fullGreedyZeroNaturalFrequency
  apply (eq_div_iff hN0).mpr
  field_simp
  linarith

end PositiveQuadratic
end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.PositiveQuadratic.nonzero_count_le_window
#print axioms LambertDigits.NumberFields.Galois.PositiveQuadratic.zero_natural_frequency
