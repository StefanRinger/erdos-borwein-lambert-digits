import LambertDigits.Divisors.ShiftedConditionalMoment
import LambertDigits.Divisors.BilateralMean

/-! # The uniform conditional error of complete cutoff filters

The entire positive divisor tail is averaged before any summation over
the bilateral trace kernel. The resulting constant is independent of
both the conditioning modulus and the finite upper cutoff.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: the actual finite-divisor input
convolved with a bilateral real kernel.
-/
def cutoffKernelFilter (K : ℤ → ℝ) (c : ℕ → ℤ) (χ : ℤ → ℤ)
    (R : ℕ) (m : ℤ) : ℝ :=
  ∑' h : ℤ, K h * (χ (m+h) * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (m+h) : ℤ)

/-- `eq:pisot-trace-filter`: bounded periodic divisor inputs
give absolutely convergent kernel filters at every integer time.
-/
theorem cutoffKernelFilter_summable (K : ℤ → ℝ)
    (hK : Summable (fun h => |K h|)) (c : ℕ → ℤ) (χ : ℤ → ℤ)
    {J : ℝ} (hJ : 0 ≤ J) (hχ : ∀ z, |(χ z : ℝ)| ≤ J)
    (R : ℕ) (m : ℤ) :
    Summable (fun h : ℤ =>
      K h * ((χ (m+h) * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (m+h) : ℤ) : ℝ)) := by
  let C : ℝ := ∑ a ∈ Icc 1 R, |(c a : ℝ)|
  have hC : 0 ≤ C := sum_nonneg (fun a ha => abs_nonneg _)
  apply (hK.mul_right (J * C)).of_norm_bounded
  intro h
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Int.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hχ _) (LambertDigits.Pisot.Geometry.abs_periodicDivisorCutoff_real_le c R _)
      (abs_nonneg _) hJ) (abs_nonneg _)

/-- `eq:pisot-trace-filter`: subtraction of the actual cutoff
filters is the series of their exact signed coefficient differences.
-/
theorem cutoffKernelFilter_sub (K : ℤ → ℝ)
    (hK : Summable (fun h => |K h|)) (c : ℕ → ℤ) (χ : ℤ → ℤ)
    {J : ℝ} (hJ : 0 ≤ J) (hχ : ∀ z, |(χ z : ℝ)| ≤ J)
    (R T : ℕ) (m : ℤ) (q : ℝ) :
    q * (cutoffKernelFilter K c χ T m - cutoffKernelFilter K c χ R m) =
      ∑' h : ℤ, q * K h *
        ((χ (m+h) * (LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T (m+h) -
          LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (m+h)) : ℤ) : ℝ) := by
  have hsT := cutoffKernelFilter_summable K hK c χ hJ hχ T m
  have hsR := cutoffKernelFilter_summable K hK c χ hJ hχ R m
  unfold cutoffKernelFilter
  rw [← hsT.tsum_sub hsR, ← tsum_mul_left]
  apply tsum_congr
  intro h
  push_cast
  ring

/-- `eq:pisot-trace-filter`: the complete conditional filter
difference is bounded by the original whole-tail control t. The
weighted kernel constant is independent of the two finite moduli.
-/
theorem conditional_cutoffKernelFilter_error
    {M Q R T : ℕ} [NeZero M] [NeZero Q]
    (hMQ : M ∣ Q) (r : ZMod M) (hRT : R ≤ T)
    (c : ℕ → ℤ) (χ : ℤ → ℤ) {J : ℝ} (hJ : 0 ≤ J)
    (hχ : ∀ z, |(χ z : ℝ)| ≤ J)
    (K : ℤ → ℝ) (D : ℤ → ℕ) (hD : ∀ h, 0 < D h)
    (hgD : ∀ h : ℤ, Nat.gcd (r + (h : ZMod M)).val M ∣ D h)
    {α t : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t)
    (hK : Summable (fun h => |K h| ^ α))
    (hKD : Summable (fun h => |K h| ^ α * (D h : ℝ)))
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q)
    (hprefix : ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α) ≤ t * N)
    (q : ℝ) :
    LambertDigits.Thin.finiteMean
      (univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r)
      (fun z => |q * (cutoffKernelFilter K c χ T z.val -
        cutoffKernelFilter K c χ R z.val)| ^ α) ≤
      ((|q| ^ α * J ^ α) * (∑' h : ℤ, |K h| ^ α * (D h : ℝ))) * t := by
  have hKa : Summable (fun h => |K h|) :=
    summable_of_summable_fractional_int _ (fun h => abs_nonneg _)
      hα hα1 hK
  let s := univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r
  let C : ℝ := (∑ a ∈ Icc 1 T, |(c a : ℝ)|) +
    (∑ a ∈ Icc 1 R, |(c a : ℝ)|)
  have hC : 0 ≤ C := add_nonneg
    (sum_nonneg fun a ha => abs_nonneg _) (sum_nonneg fun a ha => abs_nonneg _)
  let F : ℤ → ZMod Q → ℝ := fun h z => q * K h *
    ((χ (z.val+h) * (LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T (z.val+h) -
      LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (z.val+h)) : ℤ) : ℝ)
  let B : ℤ → ℝ := fun h => (|q| * (J * C)) ^ α * |K h| ^ α
  let W : ℤ → ℝ := fun h => (|q| ^ α * J ^ α) * (|K h| ^ α * (D h : ℝ))
  have hB : Summable B := hK.mul_left _
  have hW : Summable W := hKD.mul_left _
  have hb (z : ZMod Q) (hz : z ∈ s) (h : ℤ) : |F h z| ^ α ≤ B h := by
    have hdiff :
        |((LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T (z.val+h) -
          LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (z.val+h) : ℤ) : ℝ)| ≤ C := by
      rw [Int.cast_sub]
      have htri := norm_sub_le (LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T (z.val+h) : ℝ)
        (LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (z.val+h) : ℝ)
      simp only [Real.norm_eq_abs] at htri
      exact htri.trans (add_le_add
        (LambertDigits.Pisot.Geometry.abs_periodicDivisorCutoff_real_le c T _)
        (LambertDigits.Pisot.Geometry.abs_periodicDivisorCutoff_real_le c R _))
    have hbase : |F h z| ≤ (|q| * (J * C)) * |K h| := by
      dsimp [F]
      rw [abs_mul, abs_mul, Int.cast_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul (hχ _) hdiff (abs_nonneg _) hJ)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
    exact (Real.rpow_le_rpow (abs_nonneg _) hbase hα.le).trans_eq
      (Real.mul_rpow (mul_nonneg (abs_nonneg _) (mul_nonneg hJ hC)) (abs_nonneg _))
  have hm (h : ℤ) : LambertDigits.Thin.finiteMean s (fun z => |F h z| ^ α) ≤ W h * t := by
    have he (z : ZMod Q) : |F h z| ^ α = (|q| ^ α * |K h| ^ α) *
        |((χ (z.val+h) * (LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T (z.val+h) -
          LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (z.val+h)) : ℤ) : ℝ)| ^ α := by
      dsimp [F]
      rw [abs_mul, abs_mul, Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _), Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    simp_rw [he]
    rw [finiteMean_const_mul]
    exact (mul_le_mul_of_nonneg_left
      (residueClass_twisted_difference_moment_le hMQ (hD h) r h (hgD h)
        c χ hJ hχ hRT α t hα.le hprefix hperiod)
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) α)
        (Real.rpow_nonneg (abs_nonneg _) α))).trans_eq (by dsimp [W]; ring)
  have he (z : ZMod Q) : q * (cutoffKernelFilter K c χ T z.val -
      cutoffKernelFilter K c χ R z.val) = ∑' h, F h z :=
    cutoffKernelFilter_sub K hKa c χ hJ hχ R T z.val q
  simp_rw [he]
  have hh := finiteMean_bilateral_moment_le s F hα hα1 ht B W hB hW hb hm
  simpa only [W, tsum_mul_left] using hh

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.cutoffKernelFilter_summable
#print axioms LambertDigits.Divisors.cutoffKernelFilter_sub
#print axioms LambertDigits.Divisors.conditional_cutoffKernelFilter_error
