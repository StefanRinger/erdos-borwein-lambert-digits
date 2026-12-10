import LambertDigits.Rates.MassTransfer
import LambertDigits.Rates.MertensReciprocalExplicit

/-! # Relative effective crossing of the active prime mass

`thm:rate`: an actual supplied crossing function yields one scale
threshold valid at every later scale. The full-prime example uses an
explicit elementary Mertens envelope and no selected Mertens constant.
-/

noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates
open scoped Classical

namespace LambertDigits.Rates.Effective

/-- A supplied bound for a location at which each requested active mass
has been reached. No monotonicity of the supplied function is required. -/
def IsMassCrossing (P : Set ℕ) (crossing : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, t ≤ activeMass P (crossing t)

/-- `thm:rate`: the relative scale threshold with one unit of
mass reserve, expressed directly in the supplied crossing function.
-/
def relativeScaleThreshold (crossing : ℝ → ℝ) (massThreshold : ℝ) : ℝ :=
  max 3 (crossing (massThreshold + 1))

/-- Every later scale passes the same mass threshold and its reserve. -/
theorem mass_ge_of_relativeScaleThreshold {P : Set ℕ} {crossing : ℝ → ℝ}
    (hcrossing : IsMassCrossing P crossing) (massThreshold Y : ℝ)
    (hY : relativeScaleThreshold crossing massThreshold ≤ Y) :
    massThreshold + 1 ≤ activeMass P Y := by
  exact (hcrossing _).trans (activeMass_monotone P ((le_max_right _ _).trans hY))

/-- The printed square-scale condition places every retained prefix
subscale beyond the same relative threshold. -/
theorem sqrt_ge_relativeScaleThreshold {crossing : ℝ → ℝ} {massThreshold N : ℝ}
    (hN : (relativeScaleThreshold crossing massThreshold)^2 ≤ N) :
    relativeScaleThreshold crossing massThreshold ≤ sqrt N := by
  have hpos : 0 ≤ relativeScaleThreshold crossing massThreshold := by
    exact (by norm_num : (0:ℝ) ≤ 3).trans (le_max_left _ _)
  have hN0 : 0 ≤ N := (sq_nonneg _).trans hN
  exact (le_sqrt hpos hN0).mpr hN

/-- A concrete full-prime mass crossing from the global error `96`.
The initial two in the active mass account for the constant `94`. -/
def fullPrimeCrossing (t : ℝ) : ℝ := exp (exp (max 1 t + 94))

theorem fullPrimeMass_eq (Y : ℝ) :
    activeMass {p : ℕ | p.Prime} Y = 2 + LambertDigits.Arithmetic.Model.primeReciprocal Y := by
  unfold activeMass LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum LambertDigits.Arithmetic.Model.primeReciprocal
    PrimeGapNormality.Prime.mertensPrimeReciprocalSum
  congr 1
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, (Nat.mem_primesLE.mp h).2⟩⟩
  · intro p _
    rfl

/-- The full-prime crossing is certified for every real requested mass. -/
theorem fullPrimeCrossing_spec : IsMassCrossing {p : ℕ | p.Prime} fullPrimeCrossing := by
  intro t
  have hm : 1 ≤ max 1 t := le_max_left _ _
  have he := add_one_le_exp (max 1 t + 94)
  have he' := add_one_le_exp (exp (max 1 t + 94))
  have hx : 3 ≤ fullPrimeCrossing t := by unfold fullPrimeCrossing; linarith
  have hb := (abs_le.mp (primeReciprocal_abs_sub_loglog_le hx)).1
  have hlog : log (log (fullPrimeCrossing t)) = max 1 t + 94 := by
    simp only [fullPrimeCrossing, log_exp]
  rw [hlog] at hb
  rw [fullPrimeMass_eq]
  linarith [le_max_right (1:ℝ) t]

/-- A fully explicit common scale above which every square-root prime
window loses at most one unit of reciprocal mass. -/
def sqrtMassWindowThreshold : ℝ := (mertensWindowThreshold ((1-log 2)/2))^2

theorem primeWindow_sqrt_le_one_of_threshold {X : ℝ}
    (hX : sqrtMassWindowThreshold ≤ X) : LambertDigits.Arithmetic.Model.primeWindow (sqrt X) X ≤ 1 := by
  have hl : log (2:ℝ) < 1 := by linarith [erdos_log_two_upper]
  have hM : 3 ≤ mertensWindowThreshold ((1-log 2)/2) := le_max_left _ _
  have hX0 : 0 ≤ X := (sq_nonneg _).trans hX
  have hroot : mertensWindowThreshold ((1-log 2)/2) ≤ sqrt X :=
    (le_sqrt (by linarith) hX0).mpr hX
  have hX1 : 1 < X := by unfold sqrtMassWindowThreshold at hX; nlinarith
  have hrootX : sqrt X ≤ X := sqrt_le_self_iff.mpr (Or.inr hX1.le)
  have h := (abs_le.mp (primeWindow_explicit_threshold
    (by linarith : 0 < (1-log 2)/2) hroot hrootX)).2
  have hid : log (log (sqrt X)) = log (log X)-log 2 := by
    rw [log_sqrt hX0, log_div (log_pos hX1).ne' (by norm_num : (2:ℝ) ≠ 0)]
  rw [hid] at h
  linarith

/-- The one-unit reserve is valid uniformly for every active subset. -/
theorem activeMass_sqrt_loss_of_threshold (P : Set ℕ) {X Y : ℝ}
    (hX : sqrtMassWindowThreshold ≤ X) (hY : sqrt X ≤ Y) (hYX : Y ≤ X) :
    activeMass P X - 1 ≤ activeMass P Y ∧ activeMass P Y ≤ activeMass P X := by
  have hp := primeWindow_sqrt_le_one_of_threshold hX
  have hdiff := (activeMass_sub_le_primeWindow P (sqrt_nonneg X) (hY.trans hYX)).trans hp
  have hmono := activeMass_monotone P hY
  exact ⟨by linarith, activeMass_monotone P hYX⟩

end LambertDigits.Rates.Effective
