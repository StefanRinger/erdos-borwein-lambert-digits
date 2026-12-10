import LambertDigits.Additive.ResidueExceptionMass
import LambertDigits.Correlation.Natural.Prefix

/-! # The actual natural densities of the additive shift residues -/

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- The literal natural lower limit, subsequently proved to be a limit. -/
def shiftResidueDensity (w : ℕ → ℕ) (g b : ℕ) : ℝ :=
  Filter.liminf (LambertDigits.Resonance.ZeroBlocks.predicateProportion
    (fun n => (n + w n) % g = b)) atTop

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual positive-prefix predicate proportions stay in [0,1]. -/
theorem predicateProportionBounds (P : ℕ → Prop) (N : ℕ) :
    0 ≤ LambertDigits.Resonance.ZeroBlocks.predicateProportion P N ∧
      LambertDigits.Resonance.ZeroBlocks.predicateProportion P N ≤ 1 := by
  refine ⟨by unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion; positivity, ?_⟩
  by_cases hN : N = 0
  · simp [LambertDigits.Resonance.ZeroBlocks.predicateProportion, hN]
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  apply (div_le_one hNr).mpr
  exact_mod_cast (show ((Ioc 0 N).filter P).card ≤ N by
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_filter_le (Ioc 0 N) P)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
periodic residue approximation has a uniform positive-prefix error. -/
theorem shiftResidueApproximationError {w : ℕ → ℕ} (hw : additive w)
    (g P k b N : ℕ) (hs : Summable (primeResidueErrorWeight w g)) :
    |LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => (n + w n) % g = b) N -
      LambertDigits.Resonance.ZeroBlocks.predicateProportion
        (fun n => periodicShiftResidue w g P k n = b) N| ≤
      LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P := by
  have hc := LambertDigits.Resonance.ZeroBlocks.abs_filter_card_sub_le (Ioc 0 N)
    (fun n => (n + w n) % g = b)
    (fun n => periodicShiftResidue w g P k n = b)
    (fun n => LambertDigits.Binary.badType P k n ∨ exceptionalPrimeSource w g P n)
    (fun n hn hgood => by
      have he := shiftResidueAgreesOutsideExceptions hw g P k
        (Nat.ne_of_gt (mem_Ioc.mp hn).1)
        (fun h => hgood (Or.inl h)) (fun h => hgood (Or.inr h))
      rw [he])
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← sub_div, abs_div, hNabs]
  calc
    _ ≤ (((Ioc 0 N).filter
        (fun n => LambertDigits.Binary.badType P k n ∨ exceptionalPrimeSource w g P n)).card : ℝ) / N := by
      convert div_le_div_of_nonneg_right hc (Nat.cast_nonneg N) using 1 <;> congr
    _ ≤ _ := by
      convert residueExceptionFractionBound w g P k N hs using 1 <;> congr

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
summable exceptional prime values imply existence of every residue density. -/
theorem shiftResidueProportionTendsto {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g)) (b : ℕ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => (n + w n) % g = b))
      atTop (𝓝 (shiftResidueDensity w g b)) := by
  apply LambertDigits.Resonance.ZeroBlocks.tendsto_liminf_of_approximate_limits
    (LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => (n + w n) % g = b))
    (fun P => LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => periodicShiftResidue w g P (2 * P) n = b))
    (fun P => LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
      (fun n => periodicShiftResidue w g P (2 * P) n = b)
      (LambertDigits.Binary.typeModulus g P (2 * P)))
    (fun P => LambertDigits.Binary.badTypeError P (2 * P) + primeResidueErrorTail w g P)
    (isBoundedUnder_of ⟨0, fun N => (predicateProportionBounds _ N).1⟩)
    (isCoboundedUnder_ge_of_le atTop (fun N => (predicateProportionBounds _ N).2))
  · simpa only [add_zero] using
      LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.add (primeResidueErrorTailTendsto w g)
  · intro P
    exact periodicShiftResidueDensity w hg P (2 * P) b
  · exact Eventually.of_forall (fun P => Eventually.of_forall
      (fun N => shiftResidueApproximationError hw g P (2 * P) b N hs))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), integer
positive-prefix frequencies give the same density at every real endpoint. -/
theorem predicateFrequencyRealTendsto (P : ℕ → Prop) (a : ℝ)
    (h : Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion P) atTop (𝓝 a)) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal P) atTop (𝓝 a) := by
  have hf := h.comp (tendsto_nat_floor_atTop (α := ℝ))
  have hr : Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ) / X) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop
  have hh : Tendsto (fun X : ℝ =>
      LambertDigits.Resonance.ZeroBlocks.predicateProportion P ⌊X⌋₊ * ((⌊X⌋₊ : ℝ) / X))
      atTop (𝓝 a) := by simpa only [Function.comp_apply, mul_one] using hf.mul hr
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hn : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hn0 : (⌊X⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (show ⌊X⌋₊ ≠ 0 by omega)
  have hI : Ioc 0 ⌊X⌋₊ = Icc 1 ⌊X⌋₊ := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion LambertDigits.Correlation.Natural.natFrequencyReal LambertDigits.Arithmetic.Model.prefixCount
  rw [hI]
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every
literal source-image residue has its natural density on all real prefixes. -/
theorem shiftResidueNaturalDensity {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g)) (b : ℕ) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun n => (n + w n) % g = b))
      atTop (𝓝 (shiftResidueDensity w g b)) :=
  predicateFrequencyRealTendsto _ _ (shiftResidueProportionTendsto hw hg hs b)

end LambertDigits.Additive

#print axioms LambertDigits.Additive.predicateProportionBounds
#print axioms LambertDigits.Additive.shiftResidueApproximationError
#print axioms LambertDigits.Additive.shiftResidueProportionTendsto
#print axioms LambertDigits.Additive.predicateFrequencyRealTendsto
#print axioms LambertDigits.Additive.shiftResidueNaturalDensity
