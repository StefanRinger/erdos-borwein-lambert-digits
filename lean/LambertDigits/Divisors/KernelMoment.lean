import LambertDigits.Divisors.TraceKernel

/-! # Shifted fractional trace-kernel moments

The second comparison in `thm:pisot-large-divisors` uses only the
summable first moment of the genuine trace kernel.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace LambertDigits.Divisors

/-- The fixed positive first-moment constant for the scalar trace kernel. -/
def traceKernelMoment {β η : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) : ℝ :=
  1 + ∑' h : ℤ, (1 + (h.natAbs : ℝ)) * |traceKernel hβ h| ^ η

/-- The first-moment constant is strictly positive. -/
theorem traceKernelMoment_pos {β η : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    0 < traceKernelMoment (η := η) hβ := by
  have hh : 0 ≤ ∑' h : ℤ, (1 + (h.natAbs : ℝ)) * |traceKernel hβ h| ^ η :=
    tsum_nonneg (fun _ => by positivity)
  unfold traceKernelMoment
  linarith

/-- `thm:pisot-large-divisors`: shifting the trace kernel costs at
most a linear factor in the shift in every positive fractional moment. -/
theorem traceKernel_shifted_moment {β η : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hη : 0 < η) (j : ℤ) :
    Summable (fun h : ℤ => (h.natAbs : ℝ) * |traceKernel hβ (h+j)| ^ η) ∧
      (∑' h : ℤ, (h.natAbs : ℝ) * |traceKernel hβ (h+j)| ^ η) ≤
        traceKernelMoment (η := η) hβ * (1 + (j.natAbs : ℝ)) := by
  let w : ℤ → ℝ := fun h => (1 + (h.natAbs : ℝ)) * |traceKernel hβ h| ^ η
  have hw : Summable w := traceKernel_weighted_summable hβ hη
  have hs : Summable (fun h : ℤ => w (h+j)) := hw.comp_injective (add_left_injective j)
  have hp (h : ℤ) : (h.natAbs : ℝ) * |traceKernel hβ (h+j)| ^ η ≤
      (1 + (j.natAbs : ℝ)) * w (h+j) := by
    have hh : h.natAbs ≤ (h+j).natAbs + j.natAbs := by
      simpa only [add_sub_cancel_right] using Int.natAbs_sub_le (h+j) j
    have hhR : (h.natAbs : ℝ) ≤ ((h+j).natAbs : ℝ) + (j.natAbs : ℝ) := by exact_mod_cast hh
    have hprod : (h.natAbs : ℝ) ≤
        (1 + (j.natAbs : ℝ)) * (1 + ((h+j).natAbs : ℝ)) := by
      have hj0 : (0 : ℝ) ≤ (j.natAbs : ℝ) := Nat.cast_nonneg _
      have hh0 : (0 : ℝ) ≤ ((h+j).natAbs : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hj0 hh0]
    exact (mul_le_mul_of_nonneg_right hprod
      (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by dsimp [w]; ring)
  have hf := (hs.mul_left (1 + (j.natAbs : ℝ))).of_nonneg_of_le
    (fun h => by positivity) hp
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∑' h : ℤ, (1 + (j.natAbs : ℝ)) * w (h+j) :=
      hf.tsum_le_tsum hp (hs.mul_left _)
    _ = (1 + (j.natAbs : ℝ)) * ∑' h : ℤ, w h := by
      rw [tsum_mul_left]
      congr 1
      exact Equiv.tsum_eq (Equiv.addRight j) w
    _ ≤ traceKernelMoment (η := η) hβ * (1 + (j.natAbs : ℝ)) := by
      unfold traceKernelMoment
      dsimp [w]
      have hj0 : (0 : ℝ) ≤ (j.natAbs : ℝ) := Nat.cast_nonneg _
      nlinarith only [hj0]

#print axioms traceKernelMoment_pos
#print axioms traceKernel_shifted_moment

end LambertDigits.Divisors
