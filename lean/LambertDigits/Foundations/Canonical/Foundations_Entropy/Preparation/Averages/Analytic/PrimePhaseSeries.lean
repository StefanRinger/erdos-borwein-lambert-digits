import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimePhaseBasic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Summable local phase series

The local factor in Lemma groups a summable real coefficient sequence by
its negative residue modulo a prime. Grouping does not increase its `ℓ¹` norm.
Consequently truncating the sequence changes the local mean by an error of order
`1 / p`, uniformly over bounded prime values.
-/

open Finset

namespace LambertDigits.Averages

/-- The coefficient sum assigned to one residue in Lemma.
-/
noncomputable def residuePhaseSum (p : ℕ) (b : ℕ → ℝ) (v : ZMod p) : ℝ :=
  ∑' (r : ℕ), if v = -(r : ZMod p) then b r else 0

/-- The local phase arising from a real coefficient sequence.
-/
noncomputable def primePhase (p : ℕ) (b : ℕ → ℝ) (c : ℝ) (v : ZMod p) : ℂ :=
  phaseChar (c * residuePhaseSum p b v)

/-- Each residue subseries of a summable coefficient sequence is summable.
-/
theorem summable_residuePhaseSum_terms (p : ℕ) {b : ℕ → ℝ} (hb : Summable b)
    (v : ZMod p) : Summable (fun r : ℕ => if v = -(r : ZMod p) then b r else 0) := by
  apply (hb.indicator {r : ℕ | v = -(r : ZMod p)}).congr
  intro r
  exact Set.indicator_apply _ _ _

/-- Grouping coefficients by a residue respects subtraction.
-/
theorem residuePhaseSum_sub (p : ℕ) {b d : ℕ → ℝ} (hb : Summable b)
    (hd : Summable d) (v : ZMod p) :
    residuePhaseSum p (fun r => b r - d r) v =
      residuePhaseSum p b v - residuePhaseSum p d v := by
  unfold residuePhaseSum
  rw [← (summable_residuePhaseSum_terms p hb v).tsum_sub
    (summable_residuePhaseSum_terms p hd v)]
  apply tsum_congr
  intro r
  split_ifs <;> simp

/-- Grouping an absolutely summable sequence into residues cannot increase its
total absolute mass.
-/
theorem sum_abs_residuePhaseSum_le (p : ℕ) [NeZero p] {b : ℕ → ℝ}
    (hb : Summable b) : ∑ v : ZMod p, |residuePhaseSum p b v| ≤ ∑' r, |b r| := by
  classical
  calc
    ∑ v : ZMod p, |residuePhaseSum p b v|
        ≤ ∑ v : ZMod p, ∑' (r : ℕ), if v = -(r : ZMod p) then |b r| else 0 := by
      apply sum_le_sum
      intro v _
      simpa only [residuePhaseSum, Real.norm_eq_abs, apply_ite, abs_zero] using
        norm_tsum_le_tsum_norm (summable_residuePhaseSum_terms p hb v).norm
    _ = ∑' (r : ℕ), ∑ v : ZMod p, if v = -(r : ZMod p) then |b r| else 0 := by
      symm
      exact Summable.tsum_finsetSum
        (fun v _ => summable_residuePhaseSum_terms p hb.abs v)
    _ = ∑' r, |b r| := by simp

/-- Uniform expectations are linear under subtraction.
-/
theorem uniformMean_sub {α R : Type*} [Fintype α] [Field R] (f g : α → R) :
    uniformMean (fun v => f v - g v) = uniformMean f - uniformMean g := by
  simp only [uniformMean, sum_sub_distrib, sub_div]

/-- The norm of a uniform complex mean is at most the uniform mean norm.
-/
theorem norm_uniformMean_le {α : Type*} [Fintype α] (f : α → ℂ) :
    ‖uniformMean f‖ ≤ (∑ v, ‖f v‖) / Fintype.card α := by
  rw [uniformMean, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

/-- Changing a summable coefficient sequence changes its local phase average by
at most its `ℓ¹` distance times `2π|c|/p`.
-/
theorem norm_uniformMean_primePhase_sub_le (p : ℕ) [NeZero p]
    {b d : ℕ → ℝ} (hb : Summable b) (hd : Summable d) (c : ℝ) :
    ‖uniformMean (primePhase p b c) - uniformMean (primePhase p d c)‖ ≤
      (2 * Real.pi * |c| / p) * ∑' r, |b r - d r| := by
  rw [← uniformMean_sub]
  apply (norm_uniformMean_le _).trans
  rw [ZMod.card]
  calc
    (∑ v : ZMod p, ‖primePhase p b c v - primePhase p d c v‖) / p
        ≤ (∑ v : ZMod p, 2 * Real.pi * |c| *
          |residuePhaseSum p (fun r => b r - d r) v|) / p := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro v _
      calc
        ‖primePhase p b c v - primePhase p d c v‖
            ≤ 2 * Real.pi * |c * residuePhaseSum p b v -
              c * residuePhaseSum p d v| := norm_phaseChar_sub_le _ _
        _ = _ := by rw [← mul_sub, abs_mul, residuePhaseSum_sub p hb hd v]; ring
    _ = (2 * Real.pi * |c| / p) * ∑ v : ZMod p,
        |residuePhaseSum p (fun r => b r - d r) v| := by rw [← mul_sum]; ring
    _ ≤ (2 * Real.pi * |c| / p) * ∑' r, |b r - d r| :=
      mul_le_mul_of_nonneg_left (sum_abs_residuePhaseSum_le p (hb.sub hd))
        (by positivity)

/-- Truncation of the coefficient sequence before an integer cutoff.
-/
def truncatePhaseCoefficients (R : ℕ) (b : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r < R then b r else 0

/-- Every truncated phase coefficient sequence is summable.
-/
theorem summable_truncatePhaseCoefficients (R : ℕ) (b : ℕ → ℝ) :
    Summable (truncatePhaseCoefficients R b) := by
  apply summable_of_ne_finset_zero (s := range R)
  intro r hr
  simp only [mem_range, not_lt] at hr
  simp [truncatePhaseCoefficients, not_lt.mpr hr]

/-- The residue sum of a truncation is the corresponding finite sum.
-/
theorem residuePhaseSum_truncate (p R : ℕ) (b : ℕ → ℝ) (v : ZMod p) :
    residuePhaseSum p (truncatePhaseCoefficients R b) v =
      ∑ r ∈ range R, if v = -(r : ZMod p) then b r else 0 := by
  rw [residuePhaseSum, tsum_eq_sum (s := range R)]
  · apply sum_congr rfl
    intro r hr
    simp [truncatePhaseCoefficients, mem_range.mp hr]
  · intro r hr
    have hr' : ¬ r < R := by simpa only [mem_range] using hr
    simp [truncatePhaseCoefficients, hr']

/-- The `ℓ¹` truncation error is the ordinary absolute tail.
-/
theorem tsum_abs_sub_truncatePhaseCoefficients (R : ℕ) {b : ℕ → ℝ} (hb : Summable b) :
    (∑' r, |b r - truncatePhaseCoefficients R b r|) = ∑' r, |b (r + R)| := by
  have hpoint : (fun r => |b r - truncatePhaseCoefficients R b r|) =
      fun r => |b r| - truncatePhaseCoefficients R (fun k => |b k|) r := by
    funext r
    simp only [truncatePhaseCoefficients]
    split_ifs <;> simp
  rw [hpoint, hb.abs.tsum_sub (summable_truncatePhaseCoefficients R _)]
  have htrunc : (∑' r, truncatePhaseCoefficients R (fun k => |b k|) r) =
      ∑ r ∈ range R, |b r| := by
    rw [tsum_eq_sum (s := range R)]
    · apply sum_congr rfl
      intro r hr
      simp [truncatePhaseCoefficients, mem_range.mp hr]
    · intro r hr
      simp only [mem_range] at hr
      simp [truncatePhaseCoefficients, hr]
  rw [htrunc]
  linarith [hb.abs.sum_add_tsum_nat_add R]

end LambertDigits.Averages
