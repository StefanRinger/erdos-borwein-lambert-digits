import LambertDigits.Divisors.FiniteFilterMoment
import LambertDigits.Divisors.PatternFilterRealization

/-! # The fractional mean of the off-centre comparison remainder

The zero coefficient is removed before averaging. Consequently only the
shifted first moment of the trace kernel enters the second comparison.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: a linear off-centre coefficient
moment bound controls the complete off-centre trace remainder. -/
theorem finiteMean_traceKernel_remainder_le {A : Type*} (s : Finset A)
    {β η B D : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hη : 0 < η) (hη1 : η ≤ 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (δ : ℤ → A → ℝ) (hδ : ∀ h x, |δ h x| ≤ D)
    (hmean : ∀ h : ℤ, h ≠ 0 →
      LambertDigits.Thin.finiteMean s (fun x => |δ h x| ^ η) ≤ B * (h.natAbs : ℝ))
    (j : ℤ) :
    LambertDigits.Thin.finiteMean s (fun x =>
      |∑' h : ℤ, if h = 0 then 0 else traceKernel hβ (h+j) * δ h x| ^ η) ≤
      B * traceKernelMoment (η := η) hβ * (1 + (j.natAbs : ℝ)) := by
  let F : ℤ → A → ℝ := fun h x =>
    if h = 0 then 0 else traceKernel hβ (h+j) * δ h x
  have hK := (traceKernel_fractional_summable hβ hη).comp_injective (add_left_injective j)
  have hdom (x : A) (h : ℤ) : |F h x| ^ η ≤ |traceKernel hβ (h+j)| ^ η * D^η := by
    dsimp [F]
    split_ifs with hh
    · simp only [abs_zero, Real.zero_rpow hη.ne']
      positivity
    · rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (hδ h x) hη.le)
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hp (h : ℤ) : LambertDigits.Thin.finiteMean s (fun x => |F h x| ^ η) ≤
      ((h.natAbs : ℝ) * |traceKernel hβ (h+j)| ^ η) * B := by
    by_cases hh : h = 0
    · subst h
      simp [F, Real.zero_rpow hη.ne', LambertDigits.Thin.finiteMean]
    · have he : LambertDigits.Thin.finiteMean s (fun x => |F h x| ^ η) =
          |traceKernel hβ (h+j)| ^ η * LambertDigits.Thin.finiteMean s (fun x => |δ h x| ^ η) := by
        simp only [F, if_neg hh, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact finiteMean_const_mul _ _ _
      rw [he]
      exact (mul_le_mul_of_nonneg_left (hmean h hh)
        (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
  obtain ⟨hW, hsum⟩ := traceKernel_shifted_moment hβ hη j
  have hh := finiteMean_bilateral_moment_le s F hη hη1 hB
    (fun h => |traceKernel hβ (h+j)| ^ η * D^η)
    (fun h => (h.natAbs : ℝ) * |traceKernel hβ (h+j)| ^ η)
    (hK.mul_right _) hW (fun x hx h => hdom x h) hp
  exact hh.trans ((mul_le_mul_of_nonneg_right hsum hB).trans_eq (by ring))

/-- The actual two-centre filter difference splits into its central
coefficient and the off-centre remainder, with the printed kernel shift. -/
theorem periodicTraceFilter_difference_split {β D : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (u : ℤ → ℤ) (hD : 0 ≤ D) (hu : ∀ n : ℤ, |(u n : ℝ)| ≤ D)
    (r r' j : ℤ) :
    periodicTraceFilter hβ u (r-j) - periodicTraceFilter hβ u (r'-j) =
      traceKernel hβ j * ((u r-u r' : ℤ) : ℝ) +
        ∑' h : ℤ, if h = 0 then 0 else
          traceKernel hβ (h+j) * ((u (r+h)-u (r'+h) : ℤ) : ℝ) := by
  let f : ℤ → ℝ := fun h => traceKernel hβ (h+j) * ((u (r+h)-u (r'+h) : ℤ) : ℝ)
  have hs₁ : Summable (fun h : ℤ => traceKernel hβ (h+j) * (u (r+h) : ℝ)) := by
    have hh := (periodicTraceFilter_summable hβ u hD hu (r-j)).comp_injective
      (add_left_injective j)
    apply hh.congr
    intro h
    dsimp only [Function.comp_apply]
    congr 3
    omega
  have hs₂ : Summable (fun h : ℤ => traceKernel hβ (h+j) * (u (r'+h) : ℝ)) := by
    have hh := (periodicTraceFilter_summable hβ u hD hu (r'-j)).comp_injective
      (add_left_injective j)
    apply hh.congr
    intro h
    dsimp only [Function.comp_apply]
    congr 3
    omega
  have hs : Summable f := by
    simpa only [f, Int.cast_sub, mul_sub] using hs₁.sub hs₂
  have he : periodicTraceFilter hβ u (r-j) - periodicTraceFilter hβ u (r'-j) = ∑' h, f h := by
    rw [periodicTraceFilter_shift_eq_tsum hβ u hD hu,
      periodicTraceFilter_shift_eq_tsum hβ u hD hu, ← hs₁.tsum_sub hs₂]
    simp only [f, Int.cast_sub, mul_sub]
  rw [he, hs.tsum_eq_add_tsum_ite 0]
  simp only [f, zero_add, add_zero]

/-- A positive central circle separation is bounded by the two
filter circle means and the fractional moment of their remainder. -/
theorem finiteMean_center_circle_le {A : Type*} (s : Finset A) (hs : s.Nonempty)
    (F G C R : A → ℝ) {η a : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hsplit : ∀ x ∈ s, F x-G x = C x+R x)
    (hcenter : ∀ x ∈ s, a ≤ ‖(C x : UnitAddCircle)‖) :
    a ≤ LambertDigits.Thin.finiteMean s (fun x => ‖(F x : UnitAddCircle)‖) +
      LambertDigits.Thin.finiteMean s (fun x => ‖(G x : UnitAddCircle)‖) +
      LambertDigits.Thin.finiteMean s (fun x => |R x|^η) := by
  have hp (x : A) (hx : x ∈ s) :
      a ≤ ‖(F x : UnitAddCircle)‖ + ‖(G x : UnitAddCircle)‖ + |R x|^η := by
    have he : (C x : UnitAddCircle) =
        (F x : UnitAddCircle) - (G x : UnitAddCircle) - (R x : UnitAddCircle) := by
      rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
      congr 1
      linarith [hsplit x hx]
    calc
      a ≤ ‖(C x : UnitAddCircle)‖ := hcenter x hx
      _ = ‖(F x : UnitAddCircle) - (G x : UnitAddCircle) - (R x : UnitAddCircle)‖ := by rw [he]
      _ ≤ ‖(F x : UnitAddCircle)‖ + ‖(G x : UnitAddCircle)‖ + ‖(R x : UnitAddCircle)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))
      _ ≤ _ := add_le_add_right (circle_norm_le_abs_rpow (R x) hη hη1) _
  have hh := LambertDigits.Thin.finiteMean_mono s hp
  rw [LambertDigits.Thin.finiteMean_const s hs, LambertDigits.Thin.finiteMean_add, LambertDigits.Thin.finiteMean_add] at hh
  exact hh

#print axioms finiteMean_traceKernel_remainder_le
#print axioms periodicTraceFilter_difference_split
#print axioms finiteMean_center_circle_le

end LambertDigits.Divisors
