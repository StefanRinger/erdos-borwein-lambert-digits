import LambertDigits.Additive.ActiveCollisionUpperRates
import LambertDigits.Additive.SourceCollisionUpper
import LambertDigits.Additive.ActiveColoredField
import LambertDigits.Additive.ActivePhaseSourceGeometry

/-! # The genuine all-phase upper collision bound at the active scales -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual all-phase field second moment is bounded by the true source collision mean with its fully discharged active boundary and comparison errors. -/
theorem coloredFieldPairSumUpperBoundEventually {f : ℕ → ℕ} (hf : additive f)
    (C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → f p ≤ C)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet f))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings f C Csmall g hC Y,
      ∀ good : Fin (modulus f Y) → Prop,
      (∑ b : Fin g, (coloredField f C Csmall hC hg η Y K good b).Ptwo)/
          ((g : ℝ)*phaseFieldCellCount f Csmall g η Y) ≤
        2*collisionTransferFactor f Csmall g Y*
          (activeDilationCollisionMean f f η Y+collisionBoundaryUpperMean f Csmall Csmall g η Y)+
            collisionTransferError f C Csmall g Y := by
  have hCsmall : 0 ≤ (Csmall : ℝ) := Nat.cast_nonneg _
  have hη1 : η ≤ 1 := by linarith
  filter_upwards [phaseFieldCellCountPositiveEventually hdiv (Csmall : ℝ) hg hη hη1,
    phaseIncidencesPerCellEventually hdiv hCsmall hg hη hη1,
    phaseLengthPositiveEventually hdiv (Csmall : ℝ) hg,
    (activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1,sourceModulusSmall hdiv,
    primeWindowOrderedEventually hdiv,eventually_ge_atTop (0 : ℝ)]
    with Y hJ hI hlen hξ hν hN hupper hY K good
  have hJR : (0 : ℝ) < phaseFieldCellCount f Csmall g η Y := by exact_mod_cast hJ
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hlenR : (0 : ℝ) < ((wordLength f Csmall g Y-margin f Csmall Y : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hlen
  have hJmul : (g : ℝ)*phaseFieldCellCount f Csmall g η Y =
      ((phaseWordSet f η Y).card : ℝ)*((wordLength f Csmall g Y-margin f Csmall Y : ℕ) : ℝ) := by
    exact_mod_cast phaseFieldCellCountMulPhase f Csmall g η Y
  have hM : ((phaseWordSet f η Y).card : ℝ) ≠ 0 := by
    exact_mod_cast (phaseWordSetCardPositive f hη hη1 Y).ne'
  have hdQ : ∀ d ∈ phaseWordSet f η Y, d ∣ modulus f Y := by
    intro d hd
    exact smallIntegerDvdModulus hξ hν (dilations_pos hd)
      (by have := dilations_le hd; have := dilationPos f Y; nlinarith)
  have hfree := coloredFieldPairSumLeCollisions hf C (cap f Y) (modulus f Y) (primeCutoff f Y)
    Csmall (windowUpper f Y) (phaseWordSet f η Y) (offsets f Csmall g Y)
    (primeWindow f Y) (activeWindowColorBound hC Y) hpow (margin f Csmall Y) (wordLength f Csmall g Y)
    (phaseReadLength f Csmall g Y) (modulusPos f Y) hg (by unfold wordLength; omega)
    (phaseLengthDivisible f Csmall g Y) (phaseReadMask f Csmall g η Y good) K
    (arithmeticFailure f C Csmall g Y) hN (fun _ hd => dilations_pos hd) hdQ
    (modulusPrimeBound f Y) hupper (memPrimeWindow hY)
    (fun n hn t => arithmeticGoodAtOffset hn t.property)
  change (∑ b : Fin g, (coloredField f C Csmall hC hg η Y K good b).Ptwo) ≤
    _+(g : ℝ)*phaseReadLength f Csmall g Y*((phaseWordSet f η Y).card*phaseReadLength f Csmall g Y)*
      (arithmeticFailureMass f C Csmall g Y+4/activeScale f Y^4) at hfree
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
  have hd := div_le_div_of_nonneg_right hfree (mul_nonneg hgR.le hJR.le)
  rw [add_div] at hd
  have he :
      (2*(phaseReadLength f Csmall g Y : ℝ)*(1+4*modulus f Y/sampleScale f Y)*
        (∑ d ∈ phaseWordSet f η Y, (C_f f (sampleScale f Y/d)+
          TameModel.collisionBoundary_f Csmall (sampleScale f Y/d) (phaseReadLength f Csmall g Y))))/
        ((g : ℝ)*phaseFieldCellCount f Csmall g η Y) =
      2*collisionTransferFactor f Csmall g Y*
        (activeDilationCollisionMean f f η Y+collisionBoundaryUpperMean f Csmall Csmall g η Y) := by
    rw [hJmul]
    unfold collisionTransferFactor activeDilationCollisionMean collisionBoundaryUpperMean
    rw [sum_add_distrib]
    field_simp
    <;> ring
  rw [he] at hd
  refine hd.trans (add_le_add le_rfl ?_)
  unfold collisionTransferError
  exact (le_of_eq (div_mul_eq_mul_div _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right hcoef hprob)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), an all-real-scale source collision limit yields the sharp upper all-phase field moment, uniformly in every genuine coupling and list-retention mask. -/
theorem coloredFieldPairSumUpperEventually {f : ℕ → ℕ} (hf : additive f)
    (C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → f p ≤ C)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet f))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2)
    {κ : ℝ} (hlimit : Tendsto (C_f f) atTop (𝓝 κ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings f C Csmall g hC Y,
      ∀ good : Fin (modulus f Y) → Prop,
      (∑ b : Fin g, (coloredField f C Csmall hC hg η Y K good b).Ptwo)/
        ((g : ℝ)*phaseFieldCellCount f Csmall g η Y) ≤ 2*κ+ε := by
  have hm := (activeDilationCollisionMeanTendsto f hlimit hη hηhalf).add
    (collisionBoundaryUpperMeanTendsto hdiv Csmall (Nat.cast_nonneg Csmall) hg hη hηhalf)
  have h := (((collisionTransferFactorTendsto hdiv (Nat.cast_nonneg Csmall) hg).mul hm).const_mul 2).add
    (collisionTransferErrorTendsto hdiv C hC (Nat.cast_nonneg Csmall) hg)
  simp only [add_zero,one_mul] at h
  have hlim : Tendsto (fun Y : ℝ =>
      2*collisionTransferFactor f Csmall g Y*
        (activeDilationCollisionMean f f η Y+collisionBoundaryUpperMean f Csmall Csmall g η Y)+
          collisionTransferError f C Csmall g Y) atTop (𝓝 (2*κ)) := by
    simpa only [mul_assoc] using h
  filter_upwards [coloredFieldPairSumUpperBoundEventually hf C Csmall hC hpow hdiv hg hη hηhalf,
    hlim.eventually (ge_mem_nhds (by linarith : 2*κ < 2*κ+ε))] with Y hb hsmall K good
  exact (hb K good).trans hsmall

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.coloredFieldPairSumUpperEventually
