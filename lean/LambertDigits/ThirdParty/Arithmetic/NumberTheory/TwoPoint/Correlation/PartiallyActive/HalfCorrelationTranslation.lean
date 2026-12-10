/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelationExponential

/-! Prefix translation with a free error, for the polynomial half-density scale. -/
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface Filter Finset
open scoped Topology
noncomputable section

/-- Paper: prop:half-import (Proposition E.16(i)), exact uniform
    translation cost for arbitrary shifts and arbitrary prefix saving. -/
theorem orderedCorrelation_prefix_estimates
    {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {C X u R E : ℝ} (hC : 0 < C) (hX : 0 < X)
    (hXsqrt : 8 ≤ Real.sqrt X) (hR0 : 0 ≤ R) (hE0 : 0 ≤ E)
    (hRsmall : R ≤ Real.sqrt X / 4)
    (h ℓ : ℕ) (r m : ℤ) (hm : |(m : ℝ)| ≤ R)
    (hu : Real.sqrt X ≤ u) (huX : u ≤ X)
    (hpref : ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
      ‖pPrefix f g h ℓ (r + m) x‖ ≤ C * x * E) :
    ‖progressionCorrelationSum f g m (m + (h : ℤ)) r ℓ 0 ⌊u⌋₊‖ ≤ 2 * C * u * E + R ∧
    ‖progressionCorrelationSum f g m (m + (h : ℤ)) r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤ 5 * C * u * E := by
  have hupos : 0 < u := (Real.sqrt_pos.2 hX).trans_le hu
  have hu0 := hupos.le
  have hRu : R ≤ u := by linarith
  have hUFlo : u - 1 ≤ (⌊u⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one u]
  have hUFhi : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
  have hVFlo : 2 * u - 1 ≤ (⌊2 * u⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (2 * u)]
  have hVFhi : (⌊2 * u⌋₊ : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  have hUrange := as_shifted_endpoint_range hX.le hXsqrt hRsmall hm hu
    (show u ≤ 2 * X by linarith) hUFlo hUFhi
  have hVrange := as_shifted_endpoint_range hX.le hXsqrt hRsmall hm
    (show Real.sqrt X ≤ 2 * u by linarith) (by linarith : 2 * u ≤ 2 * X) hVFlo hVFhi
  have hUz : 0 ≤ (⌊u⌋₊ : ℤ) + m := by
    have hpos : (0 : ℝ) ≤ (⌊u⌋₊ : ℝ) + (m : ℝ) := by linarith [hUrange.1]
    exact_mod_cast hpos
  have hVz : 0 ≤ (⌊2 * u⌋₊ : ℤ) + m := by
    have hpos : (0 : ℝ) ≤ (⌊2 * u⌋₊ : ℝ) + (m : ℝ) := by linarith [hVrange.1]
    exact_mod_cast hpos
  have hpU := hpref ((⌊u⌋₊ : ℝ) + (m : ℝ)) hUrange.1 hUrange.2
  have hpV := hpref ((⌊2 * u⌋₊ : ℝ) + (m : ℝ)) hVrange.1 hVrange.2
  have hmu : (m : ℝ) ≤ R := (le_abs_self _).trans hm
  have hUupper : (⌊u⌋₊ : ℝ) + (m : ℝ) ≤ 2 * u := by linarith
  have hUVupper : ((⌊u⌋₊ : ℝ) + (m : ℝ)) +
      ((⌊2 * u⌋₊ : ℝ) + (m : ℝ)) ≤ 5 * u := by linarith
  have hprefRaw : ‖progressionCorrelationSum f g m (m + (h : ℤ)) r ℓ 0 ⌊u⌋₊‖ ≤
      2 * C * u * E + R := by
    have hraw := progressionCorrelationSum_translation_prefix_error hf hg h ℓ ⌊u⌋₊ r m hUz
    rw [zPrefix_zProgTerm_int f g h ℓ (r + m) _ hUz] at hraw
    push_cast at hraw
    have hboundU : C * ((⌊u⌋₊ : ℝ) + (m : ℝ)) * E ≤ 2 * C * u * E := by
      nlinarith [mul_le_mul_of_nonneg_left hUupper (mul_nonneg hC.le hE0)]
    exact hraw.trans (by linarith)
  have hdyadRaw : ‖progressionCorrelationSum f g m (m + (h : ℤ)) r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
      5 * C * u * E := by
    rw [progressionCorrelationSum_translation_interval f g h ℓ ⌊u⌋₊ ⌊2 * u⌋₊ r m
      (Nat.floor_mono (by linarith)) hUz]
    push_cast
    have htri := norm_sub_le
      (pPrefix f g h ℓ (r + m) ((⌊2 * u⌋₊ : ℝ) + (m : ℝ)))
      (pPrefix f g h ℓ (r + m) ((⌊u⌋₊ : ℝ) + (m : ℝ)))
    have hsumBound := mul_le_mul_of_nonneg_left hUVupper (mul_nonneg hC.le hE0)
    nlinarith
  exact ⟨hprefRaw,hdyadRaw⟩

#print axioms orderedCorrelation_prefix_estimates
end
end LambertDigits.Correlation.Construction
