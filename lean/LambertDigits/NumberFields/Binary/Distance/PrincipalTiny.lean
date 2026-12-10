import LambertDigits.NumberFields.Binary.Distance.PrimeDistanceCore

/-! # The tiny principal twist without a polynomial-norm hypothesis

Only the quadratic phase-loss bound is used in
this branch; it remains valid at the half frequency in case IV.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary.Distance

/-- The actual principal tiny-height branch needs only the proved phase loss. -/
theorem principal_tiny_distance_eventually {m k : ℕ} (d : ExponentPrimeData m)
    (c : ℝ) (hc : 0 < c)
    (hloss : ∀ δ θ : ℝ, 0 ≤ δ →
      LambertDigits.Collision.distanceOfIntegers δ ((k : ℝ) * θ) → c * δ ^ 2 ≤ d.phaseLoss θ)
    (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
      (∀ n : ℕ, ‖g n‖ ≤ 1) → d.PrimeValues A X g θ →
      LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) ((k : ℝ) * θ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X →
      ∀ t : ℝ, |t| ≤ Real.log X ^ (-1 / 2 : ℝ) →
        (c / 32) * Real.sqrt (LambertDigits.Collision.lambda X) ≤
          LambertDigits.PrimeInputs.distanceSquare g (1 : DirichletCharacter ℂ q) t (X ^ (2 : ℕ)) := by
  obtain ⟨E, R, Y, hE, hR, hY, hwin⟩ := d.exists_window_bounds
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (max 1 (8 * R)),
    LambertDigits.PrimeInputs.eventually_lambda_rpow_le_modulus_bound A,
    LambertDigits.PrimeInputs.modulus_bound_tendsto.eventually_ge_atTop Y,
    eventually_small_log_length_lower,
    eventually_small_phase_error_scaled c hc,
    eventually_quarter_gap_le_one] with X hX hlog hl hAQ hQY hslen herr hδ
  intro g θ hg hprime hgap q hq hqQ t hsmall
  let l : ℝ := LambertDigits.Collision.lambda X
  let δ : ℝ := l ^ (-1 / 4 : ℝ)
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
  have hlpos : 0 < l := zero_lt_one.trans_le hl1
  have hRl : R ≤ l / 8 := by
    have hh := (le_max_right _ _).trans hl
    dsimp only [l]
    linarith
  have hδ0 : 0 ≤ δ := hδ.1
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hXX : X ≤ X ^ (2 : ℕ) := by nlinarith
  have hSord : LambertDigits.PrimeInputs.modulusBound X ≤ LambertDigits.PrimeInputs.smallUpperBound X :=
    LambertDigits.PrimeInputs.modulus_bound_le_small_upper_bound hX hlpos.le
  have hSup : LambertDigits.PrimeInputs.smallUpperBound X ≤ X ^ (2 : ℕ) :=
    (LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)).trans hXX
  have hident : δ ^ (2 : ℕ) * l = Real.sqrt l := LambertDigits.PrimeInputs.quarter_power_sq_mul hlpos
  let L : ℝ := Real.log (Real.log (LambertDigits.PrimeInputs.smallUpperBound X)) -
      Real.log (Real.log (LambertDigits.PrimeInputs.modulusBound X))
  have hRL : R ≤ L := hRl.trans hslen
  have hL : 0 < L := zero_lt_one.trans_le (hR.trans hRL)
  obtain ⟨hclass, hmass, herror⟩ :=
    hwin (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X) hQY hSord hRL
  have hphase := hloss δ θ hδ0 hgap
  have heps : 0 ≤ (Real.log X) ^ (-1 / 4 : ℝ) :=
    Real.rpow_nonneg (zero_le_one.trans hlog) _
  have hd := d.principal_window_distance_lower hg hq t θ
    (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X) (X ^ (2 : ℕ))
    c δ L ((Real.log X) ^ (-1 / 4 : ℝ)) hL.le heps hSup hqQ
    (fun p hp hlo hup => hprime p hp (hAQ.trans_lt hlo) (hup.trans hSup))
    (fun p hp _ hup => LambertDigits.PrimeInputs.small_height_phase_bound hX hp hsmall hup)
    hmass hclass hphase herr
  calc
    (c / 32) * Real.sqrt l = (c / 4) * δ ^ 2 * (l / 8) := by rw [← hident]; ring
    _ ≤ (c / 4) * δ ^ 2 * L :=
      mul_le_mul_of_nonneg_left hslen (by positivity)
    _ ≤ _ := hd

#print axioms principal_tiny_distance_eventually
end LambertDigits.NumberFields.Binary.Distance
