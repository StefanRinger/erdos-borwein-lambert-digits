import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Discrete geometric entropy bounds

The finite-sample alternative to the Gaussian argument in Lemma, together with
Lemma. All observable laws remain in the `Sample` framework. Gibbs' inequality
against a geometric comparison law bounds the entropy of a natural-valued observable
by the geometric entropy at its mean. Encoding the sign costs at most one additional
bit for an integer-valued observable.
-/

open Finset Real

namespace LambertDigits.Averages

/-- Geometric entropy in bits, `g(u) = ((1+u) log(1+u) - u log u) / log 2`.
-/
noncomputable def geometricEntropy (u : ℝ) : ℝ :=
  ((1 + u) * log (1 + u) - u * log u) / log 2

/-- The geometric entropy of mean zero vanishes.
-/
@[simp] theorem geometricEntropy_zero : geometricEntropy 0 = 0 := by
  simp [geometricEntropy]

/-- Geometric comparison weights of positive mean `t`.
-/
noncomputable def geometricWeight (t : ℝ) (n : ℕ) : ℝ :=
  (1 + t)⁻¹ * (t / (1 + t)) ^ n

/-- Every comparison weight is positive when the mean is positive.
-/
theorem geometricWeight_pos {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 < geometricWeight t n := by
  unfold geometricWeight
  positivity

/-- The geometric comparison weights are summable.
-/
theorem summable_geometricWeight {t : ℝ} (ht : 0 < t) :
    Summable (geometricWeight t) := by
  have hr0 : 0 ≤ t / (1 + t) := by positivity
  have hr1 : t / (1 + t) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  exact (summable_geometric_of_lt_one hr0 hr1).mul_left (1 + t)⁻¹

/-- The geometric comparison weights have total mass one.
-/
theorem tsum_geometricWeight {t : ℝ} (ht : 0 < t) :
    ∑' n, geometricWeight t n = 1 := by
  have hr0 : 0 ≤ t / (1 + t) := by positivity
  have hr1 : t / (1 + t) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  simp only [geometricWeight]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have ht1 : 1 + t ≠ 0 := by positivity
  field_simp
  ring

/-- The negative logarithm of a geometric weight is affine in the index.
-/
theorem neg_log_geometricWeight {t : ℝ} (ht : 0 < t) (n : ℕ) :
    -log (geometricWeight t n) = log (1 + t) + n * (log (1 + t) - log t) := by
  rw [geometricWeight, log_mul (by positivity) (by positivity), log_inv, log_pow,
    log_div ht.ne' (by positivity)]
  ring

/-- `g(u) ≤ (log(1+u)+1)/log 2` for nonnegative means, giving the logarithmic growth
needed in Lemma.
-/
theorem geometricEntropy_le_log {u : ℝ} (hu : 0 ≤ u) :
    geometricEntropy u ≤ (log (1 + u) + 1) / log 2 := by
  rcases hu.eq_or_lt with h0 | hpos
  · rw [← h0, geometricEntropy_zero]
    positivity
  · have hlog := log_le_sub_one_of_pos (div_pos (by positivity : 0 < 1 + u) hpos)
    rw [log_div (by positivity) hpos.ne'] at hlog
    have h := mul_le_mul_of_nonneg_left hlog hpos.le
    have hratio : u * ((1 + u) / u - 1) = 1 := by field_simp; ring
    rw [hratio] at h
    unfold geometricEntropy
    exact div_le_div_of_nonneg_right (by nlinarith) (log_pos one_lt_two).le

namespace Sample

variable {ι α : Type*} [DecidableEq α] (S : Sample ι)

/-- Expectation under a finite sample.
-/
noncomputable def mean (X : ι → ℝ) : ℝ := ∑ i ∈ S.s, S.w i * X i

/-- Variance under a finite sample.
-/
noncomputable def variance (X : ι → ℝ) : ℝ := S.mean fun i => (X i - S.mean X) ^ 2

/-- A nonnegative observable has nonnegative expectation.
-/
theorem mean_nonneg (X : ι → ℝ) (hX : ∀ i ∈ S.s, 0 ≤ X i) : 0 ≤ S.mean X :=
  sum_nonneg fun i hi => mul_nonneg (S.w_nonneg i hi) (hX i hi)

/-- Variance is nonnegative for every finite sample.
-/
theorem variance_nonneg (X : ι → ℝ) : 0 ≤ S.variance X :=
  S.mean_nonneg _ (fun _ _ => sq_nonneg _)

/-- An observable constant at every point of positive weight has zero entropy.
-/
theorem H_eq_zero_of_eq_on_positive (X : ι → α) (a : α)
    (hX : ∀ i ∈ S.s, 0 < S.w i → X i = a) : S.H X = 0 := by
  have hmass : S.law X a = 1 := by
    rw [law, ← S.sum_w]
    refine sum_subset (filter_subset _ _) fun i hi hnot => ?_
    rcases (S.w_nonneg i hi).eq_or_lt with h0 | hw
    · exact h0.symm
    · exact False.elim (hnot (mem_filter.2 ⟨hi, hX i hi hw⟩))
  have hH : S.H X * log 2 = 0 := by
    rw [S.H_mul_log_two_eq_sum]
    refine sum_eq_zero fun i hi => ?_
    rcases (S.w_nonneg i hi).eq_or_lt with h0 | hw
    · rw [← h0, zero_mul]
    · rw [hX i hi hw, hmass, log_one, neg_zero, mul_zero]
  exact (mul_eq_zero.mp hH).resolve_right log_two_pos'.ne'

/-- A natural-valued observable of mean zero has zero entropy.
-/
theorem H_nat_eq_zero_of_mean_eq_zero (X : ι → ℕ)
    (hmean : S.mean (fun i => (X i : ℝ)) = 0) : S.H X = 0 := by
  refine S.H_eq_zero_of_eq_on_positive X 0 fun i hi hw => ?_
  have hle : S.w i * (X i : ℝ) ≤ S.mean (fun j => (X j : ℝ)) :=
    single_le_sum (fun j hj => mul_nonneg (S.w_nonneg j hj) (Nat.cast_nonneg _)) hi
  have hzero : S.w i * (X i : ℝ) = 0 :=
    le_antisymm (hle.trans_eq hmean) (mul_nonneg hw.le (Nat.cast_nonneg _))
  exact_mod_cast (mul_eq_zero.mp hzero).resolve_left hw.ne'

/-- Gibbs' inequality against an arbitrary geometric law, in nats.
-/
theorem H_mul_log_two_le_geometric (X : ι → ℕ) {t : ℝ} (ht : 0 < t) :
    S.H X * log 2 ≤ log (1 + t) +
      S.mean (fun i => (X i : ℝ)) * (log (1 + t) - log t) := by
  have hsum : ∑ a ∈ S.s.image X, geometricWeight t a ≤ 1 :=
    (Summable.sum_le_tsum (S.s.image X) (fun a _ => (geometricWeight_pos ht a).le)
      (summable_geometricWeight ht)).trans_eq (tsum_geometricWeight ht)
  have h := S.H_mul_log_two_le X (geometricWeight t)
    (fun a _ => (geometricWeight_pos ht a).le) hsum
    (fun i _ _ => geometricWeight_pos ht (X i))
  refine h.trans_eq ?_
  simp_rw [neg_log_geometricWeight ht, mul_add, ← mul_assoc]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, S.sum_w, one_mul]
  rfl

/-- Discrete geometric maximal entropy: `H(X) ≤ g(E X)` for a natural-valued observable.
-/
theorem H_nat_le_geometric (X : ι → ℕ) :
    S.H X ≤ geometricEntropy (S.mean fun i => (X i : ℝ)) := by
  have hmean : 0 ≤ S.mean (fun i => (X i : ℝ)) :=
    S.mean_nonneg _ (fun _ _ => Nat.cast_nonneg _)
  rcases hmean.eq_or_lt with hzero | hpos
  · rw [S.H_nat_eq_zero_of_mean_eq_zero X hzero.symm, ← hzero, geometricEntropy_zero]
  · have h := S.H_mul_log_two_le_geometric X hpos
    rw [geometricEntropy, le_div_iff₀ log_two_pos']
    nlinarith

/-- A natural-valued observable with mean at most a positive `t` has entropy at most
`g(t)`.
-/
theorem H_nat_le_geometric_of_mean_le (X : ι → ℕ) {t : ℝ} (ht : 0 < t)
    (hmean : S.mean (fun i => (X i : ℝ)) ≤ t) : S.H X ≤ geometricEntropy t := by
  have hslope : 0 ≤ log (1 + t) - log t :=
    sub_nonneg.mpr (log_le_log ht (by linarith))
  have h := S.H_mul_log_two_le_geometric X ht
  have hmul := mul_le_mul_of_nonneg_right hmean hslope
  rw [geometricEntropy, le_div_iff₀ log_two_pos']
  nlinarith

/-- Encoding the sign around an integer center costs at most one bit.
-/
theorem H_int_le_H_natAbs (Z : ι → ℤ) (m : ℤ) :
    S.H Z ≤ 1 + S.H (fun i => (Z i - m).natAbs) := by
  let Y : ι → ℕ := fun i => (Z i - m).natAbs
  have hdet : S.H Z ≤ S.H (fun i => (Z i, Y i)) :=
    S.H_le_of_determined Z _ (fun _ _ _ _ h => (Prod.mk.inj h).1)
  have hfib : ∀ b, ((S.s.image fun i => (Z i, Y i)).filter fun p => p.2 = b).card ≤ 2 := by
    intro b
    have hsub : ((S.s.image fun i => (Z i, Y i)).filter fun p => p.2 = b) ⊆
        ({(m + (b : ℤ), b), (m - (b : ℤ), b)} : Finset (ℤ × ℕ)) := by
      intro p hp
      obtain ⟨hpimage, hpb⟩ := mem_filter.mp hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hpimage
      change (Z i - m).natAbs = b at hpb
      rcases Int.natAbs_eq_iff.mp hpb with hplus | hminus
      · exact mem_insert.mpr (Or.inl (Prod.ext (by omega) hpb))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext (by omega) hpb)))
    exact (card_le_card hsub).trans card_le_two
  have hpair := S.H_pair_le Z Y 2 hfib
  have hdet' := mul_le_mul_of_nonneg_right hdet log_two_pos'.le
  norm_num only [Nat.cast_ofNat] at hpair
  exact le_of_mul_le_mul_right (by nlinarith : S.H Z * log 2 ≤ (1 + S.H Y) * log 2)
    log_two_pos'

/-- Discrete geometric bound around any integer center:
`H(Z) ≤ 1 + g(E|Z-m|)`.
-/
theorem H_int_le_geometric (Z : ι → ℤ) (m : ℤ) :
    S.H Z ≤ 1 + geometricEntropy (S.mean fun i => |(Z i : ℝ) - (m : ℝ)|) := by
  have h := S.H_nat_le_geometric (fun i => (Z i - m).natAbs)
  simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at h
  exact (S.H_int_le_H_natAbs Z m).trans (add_le_add le_rfl h)

/-- An upper bound on the mean absolute deviation gives a geometric entropy bound.
-/
theorem H_int_le_geometric_of_mean_abs_le (Z : ι → ℤ) (m : ℤ) {t : ℝ} (ht : 0 < t)
    (hmean : S.mean (fun i => |(Z i : ℝ) - (m : ℝ)|) ≤ t) :
    S.H Z ≤ 1 + geometricEntropy t := by
  have hmean' : S.mean (fun i => ((Z i - m).natAbs : ℝ)) ≤ t := by
    simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] using hmean
  exact (S.H_int_le_H_natAbs Z m).trans
    (add_le_add le_rfl (S.H_nat_le_geometric_of_mean_le _ ht hmean'))

/-- The exact constant in Lemma is less than `4.25` bits.
The strict inequality reduces to the integer inequality `2^19 < 3^12`.
-/
theorem one_add_geometricEntropy_three_lt : 1 + geometricEntropy 3 < 17 / 4 := by
  have hlog := log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 19)
    (by norm_num : (2 : ℝ) ^ 19 < 3 ^ 12)
  rw [log_pow, log_pow] at hlog
  have hfour : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [geometricEntropy]
  norm_num only [show (1 : ℝ) + 3 = 4 by norm_num]
  rw [hfour]
  norm_num only [Nat.cast_ofNat] at hlog
  have hnum : 4 * (2 * log 2) - 3 * log 3 < (13 / 4) * log 2 := by linarith
  have hq := (div_lt_iff₀ log_two_pos').mpr hnum
  linarith

/-- **Lemma** in the finite-sample framework: `E|Z| ≤ 3` implies `H(Z) < 4.25`.
The strict conclusion also yields the paper's non-strict bound.
-/
theorem H_int_lt_seventeen_div_four (Z : ι → ℤ)
    (hmean : S.mean (fun i => |(Z i : ℝ)|) ≤ 3) : S.H Z < 17 / 4 := by
  have h := S.H_int_le_geometric_of_mean_abs_le Z 0 (by norm_num : (0 : ℝ) < 3)
    (by simpa only [Int.cast_zero, sub_zero] using hmean)
  exact h.trans_lt one_add_geometricEntropy_three_lt

/-- Expectation is monotone on the sample support.
-/
theorem mean_mono {X Y : ι → ℝ} (h : ∀ i ∈ S.s, X i ≤ Y i) : S.mean X ≤ S.mean Y :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (S.w_nonneg i hi)

/-- Expectation preserves addition.
-/
theorem mean_add (X Y : ι → ℝ) :
    S.mean (fun i => X i + Y i) = S.mean X + S.mean Y := by
  simp only [mean, mul_add, sum_add_distrib]

/-- The expectation of a constant is that constant.
-/
theorem mean_const (c : ℝ) : S.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, S.sum_w, one_mul]

/-- Cauchy--Schwarz bounds the mean absolute value by the root mean square.
-/
theorem mean_abs_le_sqrt_mean_sq (X : ι → ℝ) :
    S.mean (fun i => |X i|) ≤ sqrt (S.mean fun i => (X i) ^ 2) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul S.s (r := fun i => S.w i * |X i|)
    (f := S.w) (g := fun i => S.w i * (X i) ^ 2)
    S.w_nonneg (fun i hi => mul_nonneg (S.w_nonneg i hi) (sq_nonneg _))
    (fun i _ => by rw [mul_pow, sq_abs]; exact (by ring : _ = _).le)
  rw [S.sum_w, one_mul] at h
  exact le_sqrt_of_sq_le h

/-- Rounding the mean to an integer increases the mean absolute deviation by at most
`1/2`; Cauchy--Schwarz supplies the `sqrt(variance)` term.
-/
theorem mean_abs_sub_round_mean_le (X : ι → ℝ) :
    S.mean (fun i => |X i - (round (S.mean X) : ℝ)|) ≤ sqrt (S.variance X) + 1 / 2 := by
  have hpoint : ∀ i ∈ S.s, |X i - (round (S.mean X) : ℝ)| ≤
      |X i - S.mean X| + 1 / 2 := by
    intro i _
    calc |X i - (round (S.mean X) : ℝ)|
        = |(X i - S.mean X) + (S.mean X - (round (S.mean X) : ℝ))| := by congr 1; ring
      _ ≤ |X i - S.mean X| + |S.mean X - (round (S.mean X) : ℝ)| := abs_add_le _ _
      _ ≤ |X i - S.mean X| + 1 / 2 := add_le_add le_rfl (abs_sub_round _)
  calc S.mean (fun i => |X i - (round (S.mean X) : ℝ)|)
      ≤ S.mean (fun i => |X i - S.mean X| + 1 / 2) := S.mean_mono hpoint
    _ = S.mean (fun i => |X i - S.mean X|) + 1 / 2 := by rw [S.mean_add, S.mean_const]
    _ ≤ sqrt (S.variance X) + 1 / 2 :=
      add_le_add (S.mean_abs_le_sqrt_mean_sq (fun i => X i - S.mean X)) le_rfl

/-- Discrete alternative to Lemma:
`H(Z) ≤ 1 + (log(3/2 + sqrt(Var Z)) + 1) / log 2`.
This replaces the Gaussian constant while preserving the required logarithmic rate.
-/
theorem H_int_le_log_variance (Z : ι → ℤ) :
    S.H Z ≤ 1 + (log (3 / 2 + sqrt (S.variance fun i => (Z i : ℝ))) + 1) / log 2 := by
  let X : ι → ℝ := fun i => (Z i : ℝ)
  let m : ℤ := round (S.mean X)
  have hμ0 : 0 ≤ S.mean (fun i => |X i - (m : ℝ)|) :=
    S.mean_nonneg _ (fun _ _ => abs_nonneg _)
  have hmean := S.mean_abs_sub_round_mean_le X
  have hlog : log (1 + S.mean (fun i => |X i - (m : ℝ)|)) ≤
      log (3 / 2 + sqrt (S.variance X)) :=
    log_le_log (by positivity) (by dsimp only [m]; linarith)
  calc S.H Z ≤ 1 + geometricEntropy (S.mean fun i => |X i - (m : ℝ)|) :=
        S.H_int_le_geometric Z m
    _ ≤ 1 + (log (1 + S.mean (fun i => |X i - (m : ℝ)|)) + 1) / log 2 :=
        add_le_add le_rfl (geometricEntropy_le_log hμ0)
    _ ≤ 1 + (log (3 / 2 + sqrt (S.variance X)) + 1) / log 2 := by
        gcongr

/-- Explicit logarithmic variance bound from the discrete geometric comparison:
`H(Z) ≤ (1/2) log₂(Var(Z)+1) + 6` (alternative to Lemma).
The absolute constant is deliberately coarse; the coefficient `1/2` is preserved.
-/
theorem H_int_le_half_log_variance_add_six (Z : ι → ℤ) :
    S.H Z ≤ logb 2 (S.variance (fun i => (Z i : ℝ)) + 1) / 2 + 6 := by
  let v := S.variance (fun i => (Z i : ℝ))
  have hv : 0 ≤ v := S.variance_nonneg _
  have hroot : 1 ≤ sqrt (v + 1) := one_le_sqrt.mpr (by linarith)
  have hmono : sqrt v ≤ sqrt (v + 1) := sqrt_le_sqrt (by linarith)
  have hcmp : 3 / 2 + sqrt v ≤ (5 / 2) * sqrt (v + 1) := by linarith
  have hlog := log_le_log (by positivity : 0 < 3 / 2 + sqrt v) hcmp
  rw [log_mul (by norm_num) (by positivity), log_sqrt (by linarith)] at hlog
  have hlogTwo : (1 / 2 : ℝ) ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hconstant : log (5 / 2 : ℝ) + 1 ≤ 5 * log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 2)
    norm_num at h
    linarith
  have hstep : (log (3 / 2 + sqrt v) + 1) / log 2 ≤ log (v + 1) / log 2 / 2 + 5 := by
    rw [div_le_iff₀ log_two_pos']
    have hcancel : log (v + 1) / log 2 * log 2 = log (v + 1) :=
      div_mul_cancel₀ _ log_two_pos'.ne'
    nlinarith
  calc S.H Z ≤ 1 + (log (3 / 2 + sqrt v) + 1) / log 2 := S.H_int_le_log_variance Z
    _ ≤ 1 + (log (v + 1) / log 2 / 2 + 5) := add_le_add le_rfl hstep
    _ = logb 2 (S.variance (fun i => (Z i : ℝ)) + 1) / 2 + 6 := by rw [logb]; ring

/-- A constant factor can be moved outside a finite expectation (Lemma and Proposition).
-/
theorem mean_const_mul (a : ℝ) (X : ι → ℝ) :
    S.mean (fun i => a * X i) = a * S.mean X := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

end Sample

end LambertDigits.Averages
