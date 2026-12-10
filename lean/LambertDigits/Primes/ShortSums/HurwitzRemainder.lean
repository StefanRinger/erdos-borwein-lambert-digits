import LambertDigits.Primes.ShortSums.HurwitzSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Integral remainder of the Hurwitz cell series -/

noncomputable section
open Complex Set Metric Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Primes.ShortSums

theorem tsum_rpow_tail_le {σ : ℝ} (hσ : 0 < σ) {M : ℕ} (hM : 1 ≤ M) :
    (∑' n : ℕ, ((n + M + 1 : ℕ) : ℝ) ^ (-σ - 1)) ≤
      (M : ℝ) ^ (-σ) / σ := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ - 1)) (Ici (M : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hMpos.trans_le hx) hxy (by linarith)
  have hi := hanti.tsum_comp_add_le_integral M
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ - 1 < -1) hMpos)
    (by intro x hx; exact Real.rpow_nonneg (hMpos.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -σ - 1 < -1) hMpos] at hi
  convert hi using 1 <;> simp only [sub_add_cancel, neg_div_neg_eq]

theorem norm_hurwitz_error_remainder_le {u : ℝ} {s : ℂ} (hu : 0 ≤ u)
    (hsre : 0 < s.re) (hs : s ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    ‖∑' n : ℕ, hurwitzErrorTerm u (n + M) s‖ ≤
      ‖s‖ * (M : ℝ) ^ (-s.re) / s.re := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hpM : Summable (fun n : ℕ => ((n + M + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (M + 1)).mpr hp
  have hn := tsum_of_norm_bounded (hpM.mul_left ‖s‖).hasSum
    (fun n => norm_hurwitz_error_term_le hu hsre hs (n + M))
  rw [tsum_mul_left] at hn
  calc
    ‖∑' n : ℕ, hurwitzErrorTerm u (n + M) s‖
      ≤ ‖s‖ * ∑' n : ℕ, ((n + M + 1 : ℕ) : ℝ) ^ (-s.re - 1) := hn
    _ ≤ ‖s‖ * ((M : ℝ) ^ (-s.re) / s.re) :=
      mul_le_mul_of_nonneg_left (tsum_rpow_tail_le hsre hM) (norm_nonneg s)
    _ = ‖s‖ * (M : ℝ) ^ (-s.re) / s.re := by ring

#print axioms tsum_rpow_tail_le
#print axioms norm_hurwitz_error_remainder_le

end LambertDigits.Primes.ShortSums
