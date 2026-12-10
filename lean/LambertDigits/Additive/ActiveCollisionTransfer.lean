import LambertDigits.Additive.ActiveCollisionRates
import LambertDigits.Additive.ColoredCollisionExpectation
import LambertDigits.Additive.ActiveColoredWildField
import LambertDigits.Additive.ActivePhaseSourceGeometry

/-! # Exact active normalization of the original-source collision transfer -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all genuine filtered phase fields transfer to the original cumulative pair increment under their literal normalization. -/
theorem coloredWildPairSumLeIncrementEventually {f w : ℕ → ℕ} (hf : additive f)
    (P k C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → f p ≤ C)
    (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → w n=f n)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet f))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η < 1/2) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings f C Csmall g hC Y,
      ∀ good : Fin (modulus f Y) → Prop,
      (∑ b : Fin g, (coloredWildField f P k C Csmall hC hg η Y K good b).Ptwo) /
          ((g : ℝ)*phaseFieldCellCount f Csmall g η Y) ≤
        collisionTransferFactor f Csmall g Y * (collisionIncrement w η Y/Y) +
          collisionTransferError f C Csmall g Y := by
  have hCsmall : 0 ≤ (Csmall : ℝ) := Nat.cast_nonneg _
  have hη1 : η ≤ 1 := by linarith
  have hPlarge := ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp
    (activeScaleTendsto hdiv)).eventually_ge_atTop (P : ℝ)
  filter_upwards [activeSourcePairSampleLeIncrement hdiv w hCsmall hg hη hηhalf,
    phaseFieldCellCountPositiveEventually hdiv (Csmall : ℝ) hg hη hη1,
    phaseIncidencesPerCellEventually hdiv hCsmall hg hη hη1,
    phaseLengthPositiveEventually hdiv (Csmall : ℝ) hg,
    (activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1,hPlarge,
    primeWindowOrderedEventually hdiv,eventually_ge_atTop (0 : ℝ)]
    with Y hsample hJ hI hlen hξ hν hP hupper hY K good
  have hJR : (0 : ℝ) < phaseFieldCellCount f Csmall g η Y := by exact_mod_cast hJ
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hlenR : (0 : ℝ) < ((wordLength f Csmall g Y-margin f Csmall Y : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hlen
  have hJmul : (g : ℝ)*phaseFieldCellCount f Csmall g η Y =
      ((phaseWordSet f η Y).card : ℝ)*((wordLength f Csmall g Y-margin f Csmall Y : ℕ) : ℝ) := by
    exact_mod_cast phaseFieldCellCountMulPhase f Csmall g η Y
  have hM : ((phaseWordSet f η Y).card : ℝ) ≠ 0 := by
    intro hzero
    rw [hzero,zero_mul] at hJmul
    exact (mul_pos hgR hJR).ne' hJmul
  have hdQ : ∀ d ∈ phaseWordSet f η Y, d ∣ modulus f Y := by
    intro d hd
    exact smallIntegerDvdModulus hξ hν (dilations_pos hd)
      (by have := dilations_le hd; have := dilationPos f Y; nlinarith)
  have hPnat : P ≤ primeCutoff f Y := by
    have hh : (P : ℝ) ≤ (primeCutoff f Y : ℝ) := hP.trans (Nat.le_ceil _)
    exact_mod_cast hh
  have hfree := coloredWildFieldPairSumLeSources hf P k hagree C (cap f Y) (modulus f Y)
    (primeCutoff f Y) (windowUpper f Y) (phaseWordSet f η Y) (offsets f Csmall g Y)
    (primeWindow f Y) (activeWindowColorBound hC Y) (margin f Csmall Y) (wordLength f Csmall g Y)
    (phaseReadLength f Csmall g Y) (modulusPos f Y) hg (by unfold wordLength; omega)
    (phaseLengthDivisible f Csmall g Y) (phaseReadMask f Csmall g η Y good) K
    (arithmeticFailure f C Csmall g Y) (fun _ hd => dilations_pos hd) hdQ hPnat
    (modulusPrimeBound f Y) hupper (memPrimeWindow hY)
    (fun n hn t => arithmeticGoodAtOffset hn t.property)
  change (∑ b : Fin g, (coloredWildField f P k C Csmall hC hg η Y K good b).Ptwo) ≤
    _+(g : ℝ)*phaseReadLength f Csmall g Y*((phaseWordSet f η Y).card*phaseReadLength f Csmall g Y)*
      (arithmeticFailureMass f C Csmall g Y+4/activeScale f Y^4) at hfree
  have htotal := hfree.trans (add_le_add hsample le_rfl)
  have hprob : 0 ≤ arithmeticFailureMass f C Csmall g Y+4/activeScale f Y^4 :=
    add_nonneg (arithmeticFailureMassNonneg f C Csmall g Y) (by positivity)
  have hcoef : ((g : ℝ)*phaseReadLength f Csmall g Y*
        ((phaseWordSet f η Y).card*phaseReadLength f Csmall g Y))/
        ((g : ℝ)*phaseFieldCellCount f Csmall g η Y) ≤
      2*(g : ℝ)*phaseReadLength f Csmall g Y := by
    calc
      _ = (phaseReadLength f Csmall g Y : ℝ)*
          ((phaseIncidenceCount f Csmall g η Y : ℝ)/phaseFieldCellCount f Csmall g η Y) := by
        unfold phaseIncidenceCount
        push_cast
        field_simp
      _ ≤ (phaseReadLength f Csmall g Y : ℝ)*(2*g) :=
        mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ (((phaseWordSet f η Y).card : ℝ)*phaseReadLength f Csmall g Y*
        (1+4*modulus f Y/sampleScale f Y)/Y*collisionIncrement w η Y +
        (g : ℝ)*phaseReadLength f Csmall g Y*((phaseWordSet f η Y).card*phaseReadLength f Csmall g Y)*
        (arithmeticFailureMass f C Csmall g Y+4/activeScale f Y^4))/
        ((g : ℝ)*phaseFieldCellCount f Csmall g η Y) :=
      div_le_div_of_nonneg_right htotal (mul_nonneg hgR.le hJR.le)
    _ = collisionTransferFactor f Csmall g Y*(collisionIncrement w η Y/Y) +
        (((g : ℝ)*phaseReadLength f Csmall g Y*
          ((phaseWordSet f η Y).card*phaseReadLength f Csmall g Y))/
          ((g : ℝ)*phaseFieldCellCount f Csmall g η Y))*
          (arithmeticFailureMass f C Csmall g Y+4/activeScale f Y^4) := by
      rw [add_div]
      congr 1
      · rw [hJmul]
        unfold collisionTransferFactor
        field_simp
      · ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hprob)

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.coloredWildPairSumLeIncrementEventually
