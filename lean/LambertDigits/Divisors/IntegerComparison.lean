import LambertDigits.Divisors.WindowTail

/-! # The discrete conclusion of a bilateral comparison

An integer cannot consist of one nonzero small center and a strictly
smaller remainder. This is the final discrete step in both comparisons
of  `thm:pisot-large-divisors`.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- A real integer series cannot have one small center larger than its whole remainder. -/
theorem integer_series_isolated_center_impossible
    (F : ℤ → ℝ) (hs : Summable F) (hgrid : ∃ z : ℤ, (∑' h : ℤ, F h) = z)
    {ε : ℝ} (hε : ε ≤ 1 / 4)
    (hcenter0 : ε < |F 0|) (hcenter1 : |F 0| ≤ 1 / 4)
    (hrest : |∑' h : ℤ, if h = 0 then 0 else F h| < ε) : False := by
  let R : ℝ := ∑' h : ℤ, if h = 0 then 0 else F h
  have hsplit : (∑' h : ℤ, F h) = F 0 + R := hs.tsum_eq_add_tsum_ite 0
  have hsmall : |∑' h : ℤ, F h| < 1 := by
    rw [hsplit]
    have hh := abs_add_le (F 0) R
    dsimp [R] at hh
    linarith
  obtain ⟨z, hz⟩ := hgrid
  have hzsmall : |z| < (1 : ℤ) := by exact_mod_cast (hz ▸ hsmall)
  have hz0 : z = 0 := by have := abs_lt.mp hzsmall; omega
  have hsum0 : (∑' h : ℤ, F h) = 0 := by rw [hz, hz0, Int.cast_zero]
  have heq : F 0 = -R := by linarith [hsplit]
  have habs : |F 0| = |R| := by rw [heq, abs_neg]
  exact (hcenter0.trans (habs ▸ hrest)).false

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.integer_series_isolated_center_impossible
