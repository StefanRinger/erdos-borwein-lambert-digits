import LambertDigits.Primes.ShortSums.HurwitzCells
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp

/-! # Locally uniform sum of the Hurwitz cells -/

noncomputable section
open Complex Set Metric Filter
open scoped Topology BigOperators

namespace LambertDigits.Primes.ShortSums

def hurwitzErrorTerm (u : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  hurwitzCellsError ((n : ℝ) + 1 + u) s

def hurwitzErrorSeries (u : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, hurwitzErrorTerm u n s

theorem differentiable_at_hurwitz_root_s {a : ℝ} {s : ℂ}
    (ha : 0 < a) (hs : s ≠ 1) : DifferentiableAt ℂ (hurwitzRoot a) s := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hden : -s + 1 ≠ 0 := by
    rw [neg_add_eq_sub]
    exact sub_ne_zero.mpr hs.symm
  unfold hurwitzRoot
  exact ((differentiableAt_id.neg.add_const 1).const_cpow (Or.inl haC)).div
    (differentiableAt_id.neg.add_const 1) hden

theorem differentiable_at_hurwitz_cells_error {a : ℝ} {s : ℂ}
    (ha : 0 < a) (hs : s ≠ 1) : DifferentiableAt ℂ (hurwitzCellsError a) s := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold hurwitzCellsError
  exact ((differentiableAt_id.neg).const_cpow (Or.inl haC)).sub
    ((differentiable_at_hurwitz_root_s (by linarith) hs).sub
      (differentiable_at_hurwitz_root_s ha hs))

theorem norm_hurwitz_error_term_le {u : ℝ} {s : ℂ} (hu : 0 ≤ u)
    (hsre : 0 < s.re) (hs : s ≠ 1) (n : ℕ) :
    ‖hurwitzErrorTerm u n s‖ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have ha : 0 < (n : ℝ) + 1 + u := by positivity
  refine (norm_hurwitz_cells_error_le ha hsre hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
  apply Real.rpow_le_rpow_of_nonpos hn _ (by linarith)
  push_cast
  linarith

theorem summable_hurwitz_error_term {u : ℝ} {s : ℂ} (hu : 0 ≤ u)
    (hsre : 0 < s.re) (hs : s ≠ 1) : Summable (fun n : ℕ => hurwitzErrorTerm u n s) := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hp₁ : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
    (summable_nat_add_iff 1).mpr hp
  exact (hp₁.mul_left ‖s‖).of_norm_bounded (norm_hurwitz_error_term_le hu hsre hs)

/-- Weierstrass on every open subdomain with a positive real-part
lower bound and bounded height; the majorant is a p-series. -/
theorem differentiable_on_hurwitz_error_series_of_bound
    {u ε T : ℝ} {U : Set ℂ} (hu : 0 ≤ u) (hε : 0 < ε) (hU : IsOpen U)
    (hRe : ∀ s ∈ U, ε ≤ s.re) (hNorm : ∀ s ∈ U, ‖s‖ ≤ T)
    (hne : ∀ s ∈ U, s ≠ 1) : DifferentiableOn ℂ (hurwitzErrorSeries u) U := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-ε - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hp₁ : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-ε - 1)) :=
    (summable_nat_add_iff 1).mpr hp
  refine Complex.differentiableOn_tsum_of_summable_norm (hp₁.mul_left T) ?_ hU ?_
  · intro n s hs
    exact (differentiable_at_hurwitz_cells_error (by positivity : 0 < (n : ℝ) + 1 + u)
      (hne s hs)).differentiableWithinAt
  · intro n s hs
    calc
      ‖hurwitzErrorTerm u n s‖
        ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
          norm_hurwitz_error_term_le hu (hε.trans_le (hRe s hs)) (hne s hs) n
      _ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-ε - 1) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 n)
        linarith [hRe s hs]
      _ ≤ T * ((n + 1 : ℕ) : ℝ) ^ (-ε - 1) :=
        mul_le_mul_of_nonneg_right (hNorm s hs) (Real.rpow_nonneg (by positivity) _)

/-- The error series is holomorphic on `Re s>0`, away from the
formal pole. No continuation property is postulated here. -/
theorem differentiable_at_hurwitz_error_series {u : ℝ} {s : ℂ} (hu : 0 ≤ u)
    (hsre : 0 < s.re) (hs : s ≠ 1) : DifferentiableAt ℂ (hurwitzErrorSeries u) s := by
  let r : ℝ := min (s.re / 2) (‖s - 1‖ / 2)
  have hr : 0 < r := lt_min (by linarith) (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hs)))
  have hRe : ∀ z ∈ ball s r, s.re / 2 ≤ z.re := by
    intro z hz
    have hd : ‖z - s‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
    have hdiff : s.re - z.re ≤ ‖z - s‖ := by
      simpa only [Complex.sub_re, norm_sub_rev] using Complex.re_le_norm (s - z)
    have hrl : r ≤ s.re / 2 := min_le_left _ _
    linarith
  have hNorm : ∀ z ∈ ball s r, ‖z‖ ≤ ‖s‖ + r := by
    intro z hz
    have hd : ‖z - s‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
    have hn := norm_le_norm_sub_add z s
    linarith
  have hne : ∀ z ∈ ball s r, z ≠ 1 := by
    intro z hz heq
    subst z
    have hd : ‖s - 1‖ < r := by simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hz
    have hrr : r ≤ ‖s - 1‖ / 2 := min_le_right _ _
    linarith [norm_nonneg (s - 1)]
  exact (differentiable_on_hurwitz_error_series_of_bound hu (by linarith) isOpen_ball
    hRe hNorm hne).differentiableAt (ball_mem_nhds s hr)

#print axioms summable_hurwitz_error_term
#print axioms differentiable_at_hurwitz_error_series

end LambertDigits.Primes.ShortSums
