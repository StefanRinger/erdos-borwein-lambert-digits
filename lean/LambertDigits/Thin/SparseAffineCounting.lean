import LambertDigits.Thin.SparseDistribution
import LambertDigits.Thin.SparseFirstArithmetic

/-! # Affine compatibility counting on the m₀ sample -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

theorem unitResidueSample_affine_compatibility_proportion_le {g b M z : ℕ}
    (hg : 0 < g) (hM : 0 < M) (hgdiv : g ∣ b * (M * smallPrimeProduct z)) (i : ℤ) :
    (((unitResidueSample M (smallPrimeProduct z)).filter fun m₀ =>
      (g : ℤ) ∣ (b : ℤ) * m₀ + i).card : ℝ) /
      (unitResidueSample M (smallPrimeProduct z)).card ≤
        (Nat.gcd g b : ℝ) * smallPrimeWeight z g / g := by
  let R := unitResidueSample M (smallPrimeProduct z)
  let d := Nat.gcd g b
  let u := g / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hg
  have hdg : d ∣ g := Nat.gcd_dvd_left g b
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hg hdg) hd
  have huL : u ∣ M * smallPrimeProduct z := div_gcd_dvd_of_dvd_mul hg hgdiv
  have hug : u ∣ g := ⟨d, (Nat.div_mul_cancel hdg).symm⟩
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hmul : (u : ℝ) * d = g := by exact_mod_cast Nat.div_mul_cancel hdg
  let C := R.filter fun m₀ => (g : ℤ) ∣ (b : ℤ) * m₀ + i
  change (C.card : ℝ) / R.card ≤ (d : ℝ) * smallPrimeWeight z g / g
  by_cases hC : C.Nonempty
  · obtain ⟨r, hr⟩ := hC
    have hrdiv : (g : ℤ) ∣ i + r * b := by
      simpa only [mul_comm, add_comm] using (Finset.mem_filter.mp hr).2
    have hsub : C ⊆ R.filter (fun m₀ => m₀ ≡ r [ZMOD (u : ℤ)]) := by
      intro m hm
      obtain ⟨hmR, hmdiv⟩ := Finset.mem_filter.mp hm
      have hmdiv' : (g : ℤ) ∣ i + m * b := by simpa only [mul_comm, add_comm] using hmdiv
      exact Finset.mem_filter.mpr
        ⟨hmR, progression_solutions_modEq (a := g) (M := b) hg hmdiv' hrdiv⟩
    calc
      (C.card : ℝ) / R.card ≤
          ((R.filter fun m₀ => m₀ ≡ r [ZMOD (u : ℤ)]).card : ℝ) / R.card :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
      _ ≤ smallPrimeWeight z u / u := unitResidueSample_modEq_proportion_le hM hu huL r
      _ ≤ smallPrimeWeight z g / u :=
        div_le_div_of_nonneg_right (smallPrimeWeight_mono_of_dvd hug) huR.le
      _ = (d : ℝ) * smallPrimeWeight z g / g := by
        apply (div_eq_div_iff huR.ne' hgR.ne').mpr
        rw [← hmul]
        ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC, Finset.card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans (one_le_smallPrimeWeight _ _))) hgR.le

/-- The affine version of (K4), including the necessary compatibility
condition gcd(g,b) ∣ i. -/
theorem unitResidueSample_affine_divisibility_proportion_le {g b M z : ℕ}
    (hg : 0 < g) (hM : 0 < M) (hgdiv : g ∣ b * (M * smallPrimeProduct z)) (i : ℤ) :
    (((unitResidueSample M (smallPrimeProduct z)).filter fun m₀ =>
      (g : ℤ) ∣ (b : ℤ) * m₀ + i).card : ℝ) /
      (unitResidueSample M (smallPrimeProduct z)).card ≤
        (if (Nat.gcd g b : ℤ) ∣ i then 1 else 0) *
          (Nat.gcd g b : ℝ) * smallPrimeWeight z g / g := by
  by_cases hdi : (Nat.gcd g b : ℤ) ∣ i
  · rw [if_pos hdi, one_mul]
    exact unitResidueSample_affine_compatibility_proportion_le hg hM hgdiv i
  · have hempty : ((unitResidueSample M (smallPrimeProduct z)).filter fun m₀ =>
        (g : ℤ) ∣ (b : ℤ) * m₀ + i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      have hdiv : (g : ℤ) ∣ i + m * b := by
        simpa only [mul_comm, add_comm] using (Finset.mem_filter.mp hm).2
      exact hdi (gcd_dvd_of_dvd_progression hdiv)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, if_neg hdi]
    simp

end LambertDigits.Thin
