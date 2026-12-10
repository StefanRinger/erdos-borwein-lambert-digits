import LambertDigits.Normality.Divergence.ActiveScales
import LambertDigits.Normality.Divergence.ZeroAtoms
import LambertDigits.Resonance.ZeroBlocks.ScalesCollection

/-! # The literal real active scales for the resonant block argument -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence

/-- Paper: app:zero-blocks (Appendix F.4), the actual small-prime cutoff.
-/
def realZeroSmallCutoff (P : Set ℕ) (N : ℝ) : ℕ :=
  LambertDigits.Resonance.ZeroBlocks.exponentialSqrtCutoff (activeMass P N)

/-- Paper: app:zero-blocks (Appendix F.4), the actual number of sites.
-/
def realZeroSiteCount (P : Set ℕ) (B : ℕ) (η : ℝ) (N : ℝ) : ℕ :=
  ⌈4 * activeMass P N / (η * Real.log (B : ℝ))⌉₊

/-- Paper: app:zero-blocks (Appendix F.4), the exact active prime window
with an open lower boundary and closed upper boundary.
-/
def realZeroActiveWindow (P : Set ℕ) (u : ℝ) (N : ℝ) : Finset ℕ :=
  (⌊(N : ℝ) ^ (1 / u)⌋₊).primesLE.filter
    (fun p => p ∈ P ∧ realZeroSmallCutoff P N < p)

/-- Paper: app:zero-blocks (Appendix F.4), positive cutoff at every scale.
-/
theorem realZeroSmallCutoffPositive (P : Set ℕ) (N : ℝ) :
    0 < realZeroSmallCutoff P N :=
  LambertDigits.Resonance.ZeroBlocks.exponentialSqrtCutoff_pos
    ((by norm_num : (1 : ℝ) ≤ 2).trans (activeMass_ge_two P (N : ℝ)))

/-- Paper: app:zero-blocks (Appendix F.4), the small-prime cutoff tends
to infinity without any prescribed rate of active divergence.
-/
theorem realZeroSmallCutoffTendsto {P : Set ℕ} (hdiv : ActivePrimeDivergence P) :
    Tendsto (realZeroSmallCutoff P) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.comp
      (activeMass_tendsto_atTop hdiv)))

/-- Paper: app:zero-blocks (Appendix F.4), every fixed polynomial in
the active mass is absorbed by the true cutoff.
-/
theorem realActivePowerDivZeroCutoffTendsto {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) (m : ℕ) :
    Tendsto (fun N : ℝ => activeMass P N ^ m / (realZeroSmallCutoff P N : ℝ))
      atTop (𝓝 0) :=
  (LambertDigits.Resonance.ZeroBlocks.pow_div_exponentialSqrtCutoff_tendsto_zero m).comp
    (activeMass_tendsto_atTop hdiv)

/-- Paper: zero:local, identification with the existing
finite active-window mass, without changing either boundary.
-/
theorem realZeroActiveWindowEqExisting (P : Set ℕ) (u : ℝ) (N : ℝ) :
    realZeroActiveWindow P u N =
      LambertDigits.Pisot.Transfer.activeWindowPrimes (primeIndicator P)
        (realZeroSmallCutoff P N : ℝ) (N ^ (1 / u)) := by
  ext p
  simp only [realZeroActiveWindow, LambertDigits.Pisot.Transfer.activeWindowPrimes,
    mem_filter, primeIndicator_ne_zero, Nat.cast_lt]
  tauto

/-- Paper: zero:local, the active set is a literal
subset of the finite prime window used by the atom estimate.
-/
theorem realZeroActiveWindowSubsetMiddle (P : Set ℕ) (u : ℝ) (N : ℝ) :
    realZeroActiveWindow P u N ⊆
      LambertDigits.Digits.Foundation.Resonant.middleWindow (realZeroSmallCutoff P N)
        ⌊(N : ℝ) ^ (1 / u)⌋₊ := by
  intro p hp
  obtain ⟨hpz, _, hpw⟩ := mem_filter.mp hp
  obtain ⟨hpz, hpprime⟩ := Nat.mem_primesLE.mp hpz
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpw, hpz⟩, hpprime⟩

#print axioms realZeroSmallCutoffPositive
#print axioms realZeroSmallCutoffTendsto
#print axioms realActivePowerDivZeroCutoffTendsto
#print axioms realZeroActiveWindowEqExisting
#print axioms realZeroActiveWindowSubsetMiddle

end LambertDigits.Foundations.Analytic
