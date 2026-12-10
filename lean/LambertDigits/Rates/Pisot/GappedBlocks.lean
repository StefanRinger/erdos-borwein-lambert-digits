import LambertDigits.Rates.Pisot.ParryMixing
import LambertDigits.Rates.Pisot.ParryGibbs
import LambertDigits.Rates.Parry.FiniteObservations
import LambertDigits.Pisot.Parry.GreedyTests

/-! # The literal gapped Parry block law

The product domination is derived from the actual cylinder/future mixing
bound, with precisely one mixing factor for each gap.
-/
noncomputable section
open Finset Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Rates.Parry
open scoped Classical
namespace LambertDigits.Rates.Pisot
variable {β : ℝ}

/-- Actual equal-length blocks separated by `g` unobserved coordinates. -/
def gappedCylinder (β : ℝ) (r g : ℕ) : (n : ℕ) → (Fin n → Fin r → ℕ) → Set ℝ
  | 0, _ => Set.univ
  | n+1, w => greedyCylinder β r (w 0) ∩
      (betaMap β)^[r+g] ⁻¹' gappedCylinder β r g n (fun i => w i.succ)

theorem gappedCylinder_measurable (β : ℝ) (r g n : ℕ) (w : Fin n → Fin r → ℕ) :
    MeasurableSet (gappedCylinder β r g n w) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    exact (measurableSet_greedyCylinder β r (w 0)).inter
      ((ih _).preimage ((measurable_betaMap β).iterate (r+g)))

/-- The true gapped block mass is bounded by the product of true marginal
cylinder masses, with the corrected mixing prefactor. -/
theorem gappedCylinder_product_upper (hβ : IsPisot β) (r g n : ℕ)
    (w : Fin n → Fin r → ℕ) :
    (parryMeasure β).real (gappedCylinder β r g n w) ≤
      (1+parryMixingConstant hβ*parryMixingRate hβ^g)^(n-1) *
        ∏ i, (parryMeasure β).real (greedyCylinder β r (w i)) := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  let F : ℝ := 1+parryMixingConstant hβ*parryMixingRate hβ^g
  have hF : 0 ≤ F := by
    have hc := parryMixingConstant_ge_one hβ
    have ht := (parryMixingRate_bounds hβ).1
    dsimp only [F]
    positivity
  induction n with
  | zero => simp [gappedCylinder]
  | succ n ih =>
    cases n with
    | zero => simp [gappedCylinder]
    | succ n =>
      have hm := (le_abs_self _).trans
        (greedyCylinder_future_mixing hβ (w 0) g
          (gappedCylinder_measurable β r g (n+1) (fun i => w i.succ)))
      have hu : (parryMeasure β).real (gappedCylinder β r g (n+2) w) ≤
          F * (parryMeasure β).real (greedyCylinder β r (w 0)) *
            (parryMeasure β).real (gappedCylinder β r g (n+1) (fun i => w i.succ)) := by
        change (parryMeasure β).real
          (greedyCylinder β r (w 0) ∩ (betaMap β)^[r+g] ⁻¹'
            gappedCylinder β r g (n+1) (fun i => w i.succ)) ≤ _
        dsimp only [F]
        linarith
      have hh := mul_le_mul_of_nonneg_left (ih (fun i => w i.succ))
        (mul_nonneg hF (measureReal_nonneg : 0 ≤ (parryMeasure β).real (greedyCylinder β r (w 0))))
      apply hu.trans
      convert hh using 1 <;> try rfl
      rw [Fin.prod_univ_succ]
      simp only [Nat.add_sub_cancel, pow_succ]
      dsimp only [F] at *
      ring

end LambertDigits.Rates.Pisot
