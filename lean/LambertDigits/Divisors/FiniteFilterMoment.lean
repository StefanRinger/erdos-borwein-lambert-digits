import LambertDigits.Divisors.KernelMoment
import LambertDigits.Divisors.PeriodicTraceFilter
import LambertDigits.Divisors.BilateralMean

/-! # Finite mean bounds for the completed scalar filter

A linear bound on the shifted coefficient moments is transported to the
actual bilateral Pisot filter in `thm:pisot-large-divisors`.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- The trace kernel is summable to every positive fractional power. -/
theorem traceKernel_fractional_summable {β η : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hη : 0 < η) : Summable (fun i : ℤ => |traceKernel hβ i| ^ η) := by
  apply (traceKernel_weighted_summable hβ hη).of_nonneg_of_le
    (fun i => Real.rpow_nonneg (abs_nonneg _) _)
  intro i
  have hn : (0 : ℝ) ≤ i.natAbs := Nat.cast_nonneg _
  have hp : 0 ≤ |traceKernel hβ i| ^ η := Real.rpow_nonneg (abs_nonneg _) _
  nlinarith [mul_nonneg hn hp]

/-- `thm:pisot-large-divisors`: the finite mean of a whole filter
difference is bounded by the common coefficient-moment constant times
the exact first kernel moment. -/
theorem finiteMean_traceFilter_difference_le
    {A : Type*} (s : Finset A) (r : A → ℤ)
    {β η B L Cu Cv : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hη : 0 < η) (hη1 : η ≤ 1) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (u v : ℤ → ℤ) (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hu : ∀ n : ℤ, |(u n : ℝ)| ≤ Cu)
    (hv : ∀ n : ℤ, |(v n : ℝ)| ≤ Cv)
    (hmean : ∀ h : ℤ, LambertDigits.Thin.finiteMean s
      (fun x => |((u (r x+h) - v (r x+h) : ℤ) : ℝ)| ^ η) ≤
        B * (L + (h.natAbs : ℝ))) (j : ℤ) :
    LambertDigits.Thin.finiteMean s (fun x =>
      |periodicTraceFilter hβ u (r x-j) - periodicTraceFilter hβ v (r x-j)| ^ η) ≤
      B * (L + 1 + (j.natAbs : ℝ)) * traceKernelMoment (η := η) hβ := by
  let F : ℤ → A → ℝ := fun i x =>
    traceKernel hβ i * ((u (r x-j+i) - v (r x-j+i) : ℤ) : ℝ)
  have hK := traceKernel_fractional_summable hβ hη
  have hdelta (n : ℤ) : |((u n - v n : ℤ) : ℝ)| ≤ Cu + Cv := by
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add (hu n) (hv n))
  have hdom (x : A) (i : ℤ) : |F i x| ^ η ≤
      |traceKernel hβ i| ^ η * (Cu+Cv)^η := by
    dsimp [F]
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hdelta _) hη.le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have heq (x : A) : periodicTraceFilter hβ u (r x-j) - periodicTraceFilter hβ v (r x-j) =
      ∑' i : ℤ, F i x := by
    rw [periodicTraceFilter_eq_tsum hβ u hCu hu, periodicTraceFilter_eq_tsum hβ v hCv hv]
    rw [← (periodicTraceFilter_summable hβ u hCu hu _).tsum_sub
      (periodicTraceFilter_summable hβ v hCv hv _)]
    apply tsum_congr
    intro i
    dsimp [F]
    rw [Int.cast_sub]
    ring
  have hpoint (i : ℤ) : LambertDigits.Thin.finiteMean s (fun x => |F i x| ^ η) ≤
      (B * (L+1+(j.natAbs : ℝ))) *
        ((1+(i.natAbs : ℝ)) * |traceKernel hβ i| ^ η) := by
    have he : LambertDigits.Thin.finiteMean s (fun x => |F i x| ^ η) =
        LambertDigits.Thin.finiteMean s
          (fun x => |((u (r x+(i-j)) - v (r x+(i-j)) : ℤ) : ℝ)| ^ η) *
          |traceKernel hβ i| ^ η := by
      rw [← LambertDigits.Thin.finiteMean_mul_const]
      apply LambertDigits.Thin.finiteMean_congr
      intro x hx
      dsimp [F]
      rw [show r x-j+i = r x+(i-j) by omega, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]
    rw [he]
    have hnat : (i-j).natAbs ≤ i.natAbs + j.natAbs := Int.natAbs_sub_le i j
    have hnatR : ((i-j).natAbs : ℝ) ≤ (i.natAbs : ℝ) + (j.natAbs : ℝ) := by exact_mod_cast hnat
    have hi0 : (0 : ℝ) ≤ i.natAbs := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j.natAbs := Nat.cast_nonneg _
    have hscale : L + ((i-j).natAbs : ℝ) ≤
        (L+1+(j.natAbs : ℝ)) * (1+(i.natAbs : ℝ)) := by
      nlinarith [mul_nonneg hL hi0, mul_nonneg hj0 hi0]
    calc
      _ ≤ (B * (L + ((i-j).natAbs : ℝ))) * |traceKernel hβ i| ^ η :=
        mul_le_mul_of_nonneg_right (hmean (i-j)) (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ (B * ((L+1+(j.natAbs : ℝ)) * (1+(i.natAbs : ℝ)))) * |traceKernel hβ i| ^ η :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hB)
          (Real.rpow_nonneg (abs_nonneg _) _)
      _ = _ := by ring
  have hbilateral := finiteMean_bilateral_moment_le s F hη hη1 hB
    (fun i => |traceKernel hβ i| ^ η * (Cu+Cv)^η)
    (fun i => (L+1+(j.natAbs : ℝ)) *
      ((1+(i.natAbs : ℝ)) * |traceKernel hβ i| ^ η))
    (hK.mul_right ((Cu+Cv)^η))
    ((traceKernel_weighted_summable hβ hη).mul_left (L+1+(j.natAbs : ℝ)))
    (fun x hx i => hdom x i)
    (fun i => (hpoint i).trans_eq (by ring))
  have hpre : 0 ≤ B*(L+1+(j.natAbs : ℝ)) := by positivity
  calc
    _ = LambertDigits.Thin.finiteMean s (fun x => |∑' i : ℤ, F i x| ^ η) :=
      LambertDigits.Thin.finiteMean_congr s (fun x hx => congrArg (fun z : ℝ => |z|^η) (heq x))
    _ ≤ (∑' i : ℤ, (L+1+(j.natAbs : ℝ)) *
        ((1+(i.natAbs : ℝ)) * |traceKernel hβ i| ^ η)) * B := hbilateral
    _ = (B*(L+1+(j.natAbs : ℝ))) *
        ∑' i : ℤ, (1+(i.natAbs : ℝ)) * |traceKernel hβ i| ^ η := by
      rw [tsum_mul_left]
      ring
    _ ≤ _ := by
      unfold traceKernelMoment
      nlinarith only [hpre]

#print axioms traceKernel_fractional_summable
#print axioms finiteMean_traceFilter_difference_le

end LambertDigits.Divisors
