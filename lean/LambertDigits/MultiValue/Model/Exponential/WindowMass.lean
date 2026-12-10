import LambertDigits.MultiValue.Model.WindowMass
import LambertDigits.MultiValue.Model.Exponential.PaperParameters

/-! # Actual Poisson means and adaptive pivot selection

The concrete carrier reads exactly the class windows whose omitted mass
was controlled in `LambertDigits.MultiValue.Model.WindowMass`. Its Poisson means therefore
have the required positive fixed or adaptive share.
-/

noncomputable section
open Finset Filter
open LambertDigits.Resonance.ZeroBlocks
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model.Exponential.ModelData

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- each carrier prime class is the literal class window.
-/
theorem primes_eq_classWindowPrimes {B : ℕ} (h : C.PaperParameters B)
    (Y : ℕ) (b : Fin rank) :
    C.primes Y b = d.classWindowPrimes (Y : ℝ) b := by
  unfold MultiValueData.classWindowPrimes
  rw [← C.allPrimes_eq_actual h Y]
  apply Finset.Subset.antisymm
  · intro p hp
    have hclass := ((mem_activePrimeWindow (d.P b) (C.w Y) p (C.z Y)).mp hp).2.1
    exact mem_filter.mpr ⟨C.primes_subset_allPrimes Y b hp, hclass⟩
  · intro p hp
    obtain ⟨hpwindow, hpclass⟩ := mem_filter.mp hp
    obtain ⟨hpp, _, hlo, hhi⟩ :=
      (mem_activePrimeWindow d.P₀ (C.w Y) p (C.z Y)).mp hpwindow
    exact (mem_activePrimeWindow (d.P b) (C.w Y) p (C.z Y)).mpr
      ⟨hpp, hpclass, hlo, hhi⟩

/-- each actual Poisson mean is exactly its class-window
reciprocal sum, including means equal to zero.
-/
theorem mean_eq_classWindowMass {B : ℕ} (h : C.PaperParameters B)
    (Y : ℕ) (b : Fin rank) : C.mean Y b = d.classWindowMass (Y : ℝ) b := by
  unfold mean MultiValueData.classWindowMass
  rw [C.primes_eq_classWindowPrimes h Y b]

/-- the actual class means sum to the full window mean.
-/
theorem sum_mean_eq_total {B : ℕ} (h : C.PaperParameters B) (Y : ℕ) :
    (∑ b : Fin rank, C.mean Y b) = d.activeWindowMass (Y : ℝ) := by
  simp only [C.mean_eq_classWindowMass h, d.sum_classWindowMass]

/-- a fixed positive mass share gives the required
eventual positive share of the actual Poisson mean.
-/
theorem mean_positive_share_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) {b : Fin rank} (hshare : d.HasPositiveMassShare b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
      c * d.activeMass (Y : ℝ) ≤ C.mean Y b := by
  obtain ⟨c, hc, hmass⟩ := d.positive_classWindowMass hshare
  refine ⟨c, hc, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hmass]
    with Y hY
  simpa only [C.mean_eq_classWindowMass h] using hY

/-- a scale-dependent independent class has a
uniform positive share of the actual Poisson means used in the carrier.
-/
theorem exists_independent_mean_pivot_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) (hshare : d.HasIndependentMassShare B) :
    ∃ c : ℝ, 0 < c ∧ ∃ pivot : ℕ → Fin rank,
      (∀ Y, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a (pivot Y)) B) ∧
      (∀ᶠ Y : ℕ in atTop,
        (c / rank) * d.activeMass (Y : ℝ) ≤ C.mean Y (pivot Y)) := by
  obtain ⟨c, hc, pivot, hpivot, hmass⟩ :=
    d.exists_actual_independent_window_pivot_nat hshare
  refine ⟨c, hc, pivot, hpivot, ?_⟩
  filter_upwards [hmass] with Y hY
  simpa only [C.mean_eq_classWindowMass h] using hY

end LambertDigits.MultiValue.Model.Exponential.ModelData
