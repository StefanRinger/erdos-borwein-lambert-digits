import LambertDigits.Normality.Divergence.Class
import LambertDigits.Arithmetic.Model.Mertens

/-!
# Uniform mass loss on square-root subscales

Only the classical full-prime reciprocal sum is used. The result holds for
every active subset, irrespective of density or speed of divergence.
-/

noncomputable section
open scoped BigOperators Classical Topology
open Finset Filter Real LambertDigits.Normality.Divergence

namespace LambertDigits.Rates

/-- Monotonicity of the exact active reciprocal mass. -/
theorem activeMass_monotone (P : Set ℕ) : Monotone (activeMass P) := by
  intro X Y hXY
  have hsub : (⌊X⌋₊).primesLE.filter (fun p => p ∈ P) ⊆
      (⌊Y⌋₊).primesLE.filter (fun p => p ∈ P) := by
    intro p hp
    exact mem_filter.mpr ⟨Nat.primesLE_mono (Nat.floor_mono hXY) (mem_filter.mp hp).1,
      (mem_filter.mp hp).2⟩
  have hs := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ => (p : ℝ)⁻¹) (fun p _ _ => by positivity)
  simpa only [activeMass, LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum, add_le_add_iff_left] using hs

/-- Discarding an active interval costs at most the full-prime interval. -/
theorem activeMass_sub_le_primeWindow (P : Set ℕ) {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ≤ Y) :
    activeMass P Y - activeMass P X ≤ LambertDigits.Arithmetic.Model.primeWindow X Y := by
  let A := (⌊X⌋₊).primesLE.filter (fun p => p ∈ P)
  let B := (⌊Y⌋₊).primesLE.filter (fun p => p ∈ P)
  have hsub : A ⊆ B := by
    intro p hp
    exact mem_filter.mpr ⟨Nat.primesLE_mono (Nat.floor_mono hXY) (mem_filter.mp hp).1,
      (mem_filter.mp hp).2⟩
  have hwindow : B \ A ⊆ (⌊Y⌋₊).primesLE.filter (fun p : ℕ => X < p) := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpB, hpA⟩
    rcases mem_filter.mp hpB with ⟨hpY, hpP⟩
    apply mem_filter.mpr ⟨hpY, ?_⟩
    apply lt_of_not_ge
    intro hpX
    apply hpA
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff hX).2 hpX, (Nat.mem_primesLE.mp hpY).2⟩, hpP⟩
  have hsum := sum_le_sum_of_subset_of_nonneg hwindow
    (f := fun p : ℕ => (p : ℝ)⁻¹) (fun p _ _ => by positivity)
  rw [sum_sdiff_eq_sub hsub] at hsum
  unfold activeMass LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum LambertDigits.Arithmetic.Model.primeWindow
  dsimp only [A, B] at hsum
  linarith

/-- The prime mass between a square root and its parent scale is eventually
less than one; the threshold is independent of every active subset. -/
theorem primeWindow_sqrt_le_one_eventually :
    ∀ᶠ X : ℝ in atTop, LambertDigits.Arithmetic.Model.primeWindow (sqrt X) X ≤ 1 := by
  have hl : log 2 < 1 := by
    have h := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  obtain ⟨X₀, hX₀, hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold ((1 - log 2) / 2) (by linarith)
  filter_upwards [tendsto_sqrt_atTop.eventually_ge_atTop X₀,
    eventually_ge_atTop (4 : ℝ)] with X hroot hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hrootX : sqrt X ≤ X := sqrt_le_self_iff.mpr (Or.inr hX1.le)
  have h := (abs_le.mp (hM (sqrt X) X hroot hrootX)).2
  have hid : log (log (sqrt X)) = log (log X) - log 2 := by
    rw [log_sqrt hX0.le, log_div (log_pos hX1).ne' (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hid] at h
  linarith

/-- The exact one-unit mass reserve for every real square-root subscale. -/
theorem all_activeMass_sqrt_loss_eventually :
    ∀ᶠ X : ℝ in atTop, ∀ P : Set ℕ, ∀ Y : ℝ, sqrt X ≤ Y → Y ≤ X →
      activeMass P X - 1 ≤ activeMass P Y ∧ activeMass P Y ≤ activeMass P X := by
  filter_upwards [primeWindow_sqrt_le_one_eventually, eventually_ge_atTop (1 : ℝ)]
    with X hprime hX
  intro P Y hY hYX
  have hrootX : sqrt X ≤ X := sqrt_le_self_iff.mpr (Or.inr hX)
  have hdiff := (activeMass_sub_le_primeWindow P (sqrt_nonneg X) hrootX).trans hprime
  have hmono := activeMass_monotone P hY
  exact ⟨by linarith, activeMass_monotone P hYX⟩

#print axioms activeMass_sub_le_primeWindow
#print axioms all_activeMass_sqrt_loss_eventually

end LambertDigits.Rates
