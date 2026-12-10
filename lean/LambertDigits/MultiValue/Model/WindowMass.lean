import LambertDigits.MultiValue.Model.IndependentMass
import LambertDigits.MultiValue.Model.Parameters

/-! # Actual prime-window mass and adaptive pivots

The adaptive argument concerns the real
common prime window, not just prefix masses. Its omitted mass is
negligible relative to the total active mass. Disjointness gives one
global omission bound for every selected collection of classes.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model.MultiValueData

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- one original prime class in the literal common window.
-/
def classWindowPrimes (Y : ℝ) (b : Fin r) : Finset ℕ :=
  (d.activeWindowPrimes Y).filter (fun p => p ∈ d.P b)

/-- the actual reciprocal mass of one window class.
-/
def classWindowMass (Y : ℝ) (b : Fin r) : ℝ :=
  ∑ p ∈ d.classWindowPrimes Y b, (p : ℝ)⁻¹

/-- every class-window mean is nonnegative.
-/
theorem classWindowMass_nonneg (Y : ℝ) (b : Fin r) :
    0 ≤ d.classWindowMass Y b :=
  Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

/-- every prime in the common window is active.
-/
theorem mem_activeWindowPrimes_active {Y : ℝ} {p : ℕ}
    (hp : p ∈ d.activeWindowPrimes Y) : p ∈ d.P₀ := by
  change p ∈ d.majorantModel.activeWindowPrimes Y at hp
  rw [d.majorantModel.activeWindowPrimes_eq_filter Y] at hp
  exact (mem_filter.mp (mem_filter.mp hp).1).2

/-- all window-class means sum to the literal full mean.
-/
theorem sum_classWindowMass (Y : ℝ) :
    (∑ b : Fin r, d.classWindowMass Y b) = d.activeWindowMass Y := by
  simp only [classWindowMass, classWindowPrimes, Finset.sum_filter]
  rw [Finset.sum_comm]
  change (∑ p ∈ d.activeWindowPrimes Y,
      ∑ b : Fin r, if p ∈ d.P b then (p : ℝ)⁻¹ else 0) =
    ∑ p ∈ d.activeWindowPrimes Y, (p : ℝ)⁻¹
  apply sum_congr rfl
  intro p hp
  have h := d.active_indicator_eq_sum p
  rw [Set.indicator_of_mem (d.mem_activeWindowPrimes_active hp)] at h
  simpa only [Set.indicator_apply] using h.symm

/-- a class-window mean is bounded by the original prefix
mass whenever the actual window lies below the output scale.
-/
theorem classWindowMass_le_classMass {Y : ℝ}
    (hupper : d.activeWindowUpper Y ≤ Y) (b : Fin r) :
    d.classWindowMass Y b ≤ d.classMass b Y := by
  unfold classWindowMass classMass LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpwindow, hpclass⟩ := mem_filter.mp hp
    change p ∈ d.majorantModel.activeWindowPrimes Y at hpwindow
    rw [d.majorantModel.activeWindowPrimes_eq_filter Y] at hpwindow
    obtain ⟨hpmiddle, _⟩ := mem_filter.mp hpwindow
    obtain ⟨hpprime, _⟩ := mem_filter.mp hpmiddle
    obtain ⟨hpbound, hpp⟩ := Nat.mem_primesLE.mp hpprime
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨hpbound.trans (Nat.floor_mono hupper), hpp⟩, hpclass⟩
  · intro p _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg p)

/-- the offset two in A is retained in the common
omission bound. This quantity is asymptotically negligible relative to A.
-/
def windowLoss (Y : ℝ) : ℝ := d.activeMass Y - d.activeWindowMass Y

/-- one global omission bound controls any collection
of classes, without multiplying the loss by the number of classes.
-/
theorem combined_classMass_le_window_add_loss (I : Finset (Fin r)) {Y : ℝ}
    (hupper : d.activeWindowUpper Y ≤ Y) :
    (∑ b ∈ I, d.classMass b Y) ≤
      (∑ b ∈ I, d.classWindowMass Y b) + d.windowLoss Y := by
  have hsum : (∑ b ∈ I, (d.classMass b Y - d.classWindowMass Y b)) ≤
      ∑ b : Fin r, (d.classMass b Y - d.classWindowMass Y b) := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ I)
    intro b _ _
    exact sub_nonneg.mpr (d.classWindowMass_le_classMass hupper b)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    d.sum_classWindowMass] at hsum
  have hA := d.activeMass_eq_two_add_sum Y
  unfold windowLoss
  linarith

/-- the actual omitted mass divided by A tends to zero.
-/
theorem windowLoss_ratio_tendsto_zero :
    Tendsto (fun Y : ℝ => d.windowLoss Y / d.activeMass Y) atTop (𝓝 0) := by
  have heq : (fun Y : ℝ => d.windowLoss Y / d.activeMass Y) =
      (fun Y : ℝ => 1 - d.activeWindowMass Y / d.activeScale Y) := by
    funext Y
    have hpos : 0 < d.activeMass Y :=
      lt_of_lt_of_le (by norm_num) (d.activeMass_ge_two Y)
    simp only [windowLoss, sub_div, div_self hpos.ne', activeScale]
  rw [heq]
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [sub_self] using
    (hconst.sub d.activeWindowMass_ratio_tendsto_one)

/-- the actual omission inequality holds eventually for
every chosen set of prime classes.
-/
theorem eventually_combined_classMass_le_window_add_loss (I : Finset (Fin r)) :
    ∀ᶠ Y : ℝ in atTop,
      (∑ b ∈ I, d.classMass b Y) ≤
        (∑ b ∈ I, d.classWindowMass Y b) + d.windowLoss Y := by
  filter_upwards [d.majorantModel.eventually_activeWindowUpper_le_scale] with Y hY
  exact d.combined_classMass_le_window_add_loss I hY

/-- positive combined prefix share gives positive
combined mass in the literal common window.
-/
theorem positive_combined_classWindowMass (I : Finset (Fin r))
    (hshare : d.HasPositiveCombinedMassShare I) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
      c * d.activeMass Y ≤ ∑ b ∈ I, d.classWindowMass Y b :=
  d.combined_share_after_small_loss I d.classWindowMass d.windowLoss hshare
    d.windowLoss_ratio_tendsto_zero
    (d.eventually_combined_classMass_le_window_add_loss I)

/-- a fixed positive prefix share gives a fixed positive
share of the actual class-window mean.
-/
theorem positive_classWindowMass {b : Fin r} (hshare : d.HasPositiveMassShare b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
      c * d.activeMass Y ≤ d.classWindowMass Y b := by
  have h := d.positive_combined_classWindowMass {b}
    (d.positiveCombinedMassShare_of_member (mem_singleton_self b) hshare)
  simpa only [Finset.sum_singleton] using h

/-- an eligible class carries a uniform positive
share of the actual window mass at every sufficiently large scale.
-/
theorem exists_actual_window_pivot (I : Finset (Fin r))
    (hshare : d.HasPositiveCombinedMassShare I) :
    ∃ c : ℝ, 0 < c ∧ ∃ pivot : ℝ → Fin r,
      (∀ Y, pivot Y ∈ I) ∧
      (∀ᶠ Y : ℝ in atTop,
        (c / r) * d.activeMass Y ≤ d.classWindowMass Y (pivot Y)) :=
  d.exists_adaptive_window_pivot I d.classWindowMass d.windowLoss hshare
    (Eventually.of_forall (fun Y b _ => d.classWindowMass_nonneg Y b))
    d.windowLoss_ratio_tendsto_zero
    (d.eventually_combined_classMass_le_window_add_loss I)

/-- the selected actual-window pivot is
multiplicatively independent at every scale.
-/
theorem exists_actual_independent_window_pivot {B : ℕ}
    (hshare : d.HasIndependentMassShare B) :
    ∃ c : ℝ, 0 < c ∧ ∃ pivot : ℝ → Fin r,
      (∀ Y, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a (pivot Y)) B) ∧
      (∀ᶠ Y : ℝ in atTop,
        (c / r) * d.activeMass Y ≤ d.classWindowMass Y (pivot Y)) := by
  obtain ⟨c, hc, pivot, hpivot, hmass⟩ :=
    d.exists_actual_window_pivot (d.independentClasses B) hshare
  exact ⟨c, hc, pivot,
    fun Y => (d.mem_independentClasses B _).mp (hpivot Y), hmass⟩

/-- the same actual-window pivot at natural
output scales used by the concrete exponential carrier.
-/
theorem exists_actual_independent_window_pivot_nat {B : ℕ}
    (hshare : d.HasIndependentMassShare B) :
    ∃ c : ℝ, 0 < c ∧ ∃ pivot : ℕ → Fin r,
      (∀ Y, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a (pivot Y)) B) ∧
      (∀ᶠ Y : ℕ in atTop,
        (c / r) * d.activeMass (Y : ℝ) ≤ d.classWindowMass (Y : ℝ) (pivot Y)) := by
  obtain ⟨c, hc, pivot, hpivot, hmass⟩ :=
    d.exists_actual_independent_window_pivot hshare
  exact ⟨c, hc, fun Y => pivot (Y : ℝ), fun Y => hpivot (Y : ℝ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hmass⟩

/-- all active classes together always have positive
prefix share, using only divergence of the total mass.
-/
theorem allClasses_hasPositiveCombinedMassShare :
    d.HasPositiveCombinedMassShare Finset.univ := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [d.activeMass_tendsto_atTop.eventually_ge_atTop 4] with Y hY
  have hsum := d.activeMass_eq_two_add_sum Y
  linarith

end LambertDigits.MultiValue.Model.MultiValueData
