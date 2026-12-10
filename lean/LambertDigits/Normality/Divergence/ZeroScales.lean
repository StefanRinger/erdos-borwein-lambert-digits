import LambertDigits.Normality.Divergence.ActiveScales
import LambertDigits.Normality.Divergence.ZeroAtoms
import LambertDigits.Resonance.ZeroBlocks.ScalesCollection

/-! # The literal active scales for the resonant block argument -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: app:zero-blocks (Appendix F.4), the actual small-prime cutoff.
-/
def zeroSmallCutoff (P : Set ℕ) (N : ℕ) : ℕ :=
  LambertDigits.Resonance.ZeroBlocks.exponentialSqrtCutoff (activeMass P (N : ℝ))

/-- Paper: app:zero-blocks (Appendix F.4), the actual number of sites.
-/
def zeroSiteCount (P : Set ℕ) (B : ℕ) (η : ℝ) (N : ℕ) : ℕ :=
  ⌈4 * activeMass P (N : ℝ) / (η * Real.log (B : ℝ))⌉₊

/-- Paper: app:zero-blocks (Appendix F.4), the exact active prime window
with an open lower boundary and closed upper boundary.
-/
def zeroActiveWindow (P : Set ℕ) (u : ℝ) (N : ℕ) : Finset ℕ :=
  (⌊(N : ℝ) ^ (1 / u)⌋₊).primesLE.filter
    (fun p => p ∈ P ∧ zeroSmallCutoff P N < p)

/-- Paper: app:zero-blocks (Appendix F.4), positive cutoff at every scale.
-/
theorem zeroSmallCutoff_pos (P : Set ℕ) (N : ℕ) :
    0 < zeroSmallCutoff P N :=
  LambertDigits.Resonance.ZeroBlocks.exponentialSqrtCutoff_pos
    ((by norm_num : (1 : ℝ) ≤ 2).trans (activeMass_ge_two P (N : ℝ)))

/-- Paper: app:zero-blocks (Appendix F.4), the small-prime cutoff tends
to infinity without any prescribed rate of active divergence.
-/
theorem zeroSmallCutoff_tendsto {P : Set ℕ} (hdiv : ActivePrimeDivergence P) :
    Tendsto (zeroSmallCutoff P) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.comp
      ((activeMass_tendsto_atTop hdiv).comp tendsto_natCast_atTop_atTop)))

/-- Paper: app:zero-blocks (Appendix F.4), every fixed polynomial in
the active mass is absorbed by the true cutoff.
-/
theorem activePower_div_zeroSmallCutoff_tendsto_zero {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) (m : ℕ) :
    Tendsto (fun N : ℕ => activeMass P (N : ℝ) ^ m / (zeroSmallCutoff P N : ℝ))
      atTop (𝓝 0) :=
  (LambertDigits.Resonance.ZeroBlocks.pow_div_exponentialSqrtCutoff_tendsto_zero m).comp
    ((activeMass_tendsto_atTop hdiv).comp tendsto_natCast_atTop_atTop)

/-- Paper: zero:local, identification with the existing
finite active-window mass, without changing either boundary.
-/
theorem zeroActiveWindow_eq_existing (P : Set ℕ) (u : ℝ) (N : ℕ) :
    zeroActiveWindow P u N =
      LambertDigits.Pisot.Transfer.activeWindowPrimes (primeIndicator P)
        (zeroSmallCutoff P N : ℝ) ((N : ℝ) ^ (1 / u)) := by
  ext p
  simp only [zeroActiveWindow, LambertDigits.Pisot.Transfer.activeWindowPrimes,
    mem_filter, primeIndicator_ne_zero, Nat.cast_lt]
  tauto

/-- Paper: zero:local, the active set is a literal
subset of the finite prime window used by the atom estimate.
-/
theorem zeroActiveWindow_subset_middle (P : Set ℕ) (u : ℝ) (N : ℕ) :
    zeroActiveWindow P u N ⊆
      LambertDigits.Digits.Foundation.Resonant.middleWindow (zeroSmallCutoff P N)
        ⌊(N : ℝ) ^ (1 / u)⌋₊ := by
  intro p hp
  obtain ⟨hpz, _, hpw⟩ := mem_filter.mp hp
  obtain ⟨hpz, hpprime⟩ := Nat.mem_primesLE.mp hpz
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpw, hpz⟩, hpprime⟩

#check zeroSmallCutoff_pos
#check zeroSmallCutoff_tendsto
#check activePower_div_zeroSmallCutoff_tendsto_zero
#check zeroActiveWindow_eq_existing
#check zeroActiveWindow_subset_middle
#print axioms zeroSmallCutoff_pos
#print axioms zeroSmallCutoff_tendsto
#print axioms activePower_div_zeroSmallCutoff_tendsto_zero
#print axioms zeroActiveWindow_eq_existing
#print axioms zeroActiveWindow_subset_middle

end LambertDigits.Normality.Divergence
