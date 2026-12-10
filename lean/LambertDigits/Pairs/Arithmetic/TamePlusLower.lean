import LambertDigits.Pairs.Arithmetic.TamePlusCollisionLower
import LambertDigits.Pairs.Arithmetic.RepeatedSources
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceLower
import LambertDigits.Additive.Model.TameNonvalues
import LambertDigits.Additive.Model.TamePairSources

/-! # The complete unconditional tame-plus lower conclusions -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(i)), tame-plus extension.
This is the original cumulative source count n<n'≤X; no target-height
cutoff and no ordered-pair convention is substituted. -/
def tamePlusCumulativePairs (f : ℕ → ℕ) (X : ℝ) : ℕ :=
  (plusPairsF f (Icc 1 ⌊X⌋₊)).card

/-- Paper: prop:arith-interface (Proposition 3.3(i)).
The exact factor two identifies the existing ordered-source count. -/
theorem tamePlusOrderedPairIdentity (f : ℕ → ℕ) (X : ℝ) :
    G f ⌊X⌋₊ = 2*tamePlusCumulativePairs f X := by
  have hfin : (((Icc 1 ⌊X⌋₊) ×ˢ (Icc 1 ⌊X⌋₊)).filter
      (fun p => p.1 ≠ p.2 ∧ shift f p.1 = shift f p.2)) =
      ((Icc 1 ⌊X⌋₊).offDiag.filter
        fun p => shift f p.1 = shift f p.2) := by
    ext p
    simp only [mem_filter, mem_product, mem_offDiag]
    tauto
  unfold G tamePlusCumulativePairs
  rw [hfin, ordered_collision_f_card_finset]

/-- Paper: prop:arith-interface (Proposition 3.3(i)), tame-plus extension.
The cumulative lower half is unconditional, even without the tame bound. -/
theorem tamePlusCumulativeLower {f : ℕ → ℕ} (hf : Class f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, (1/2-ε)*X ≤ (tamePlusCumulativePairs f X : ℝ) := by
  filter_upwards [additiveOrderedPairsRealLower hf (2*ε) (by positivity)] with X hX
  have he : (G f ⌊X⌋₊ : ℝ) = 2*(tamePlusCumulativePairs f X : ℝ) := by
    exact_mod_cast tamePlusOrderedPairIdentity f X
  rw [he] at hX
  nlinarith

/-- Paper: prop:arith-interface (Proposition 3.3(i)), tame-plus extension. -/
theorem tamePlusCumulativeLiminf {f : ℕ → ℕ} (hf : Class f) :
    ((1/2 : ℝ) : EReal) ≤
      liminf (fun X : ℝ => (((tamePlusCumulativePairs f X : ℝ)/X) : EReal)) atTop := by
  apply realLiminfLowerOfEpsilon
  intro ε hε
  filter_upwards [tamePlusCumulativeLower hf ε hε,
    eventually_gt_atTop (0 : ℝ)] with X hX hpos
  exact (le_div_iff₀ hpos).mpr hX

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), tame-plus extension.
Both actual empty-height lower bounds are correlation-free. -/
theorem tamePlusVoidLower {f : ℕ → ℕ} (hf : Class f) (hz : tame f) :
    dyadicLowerBound f (Real.exp (-1)) ∧
      globalLowerBound f (Real.exp (-1)) :=
  ⟨tame_nonvalues hf hz, global_of_dyadic f _ (tame_nonvalues hf hz)⟩

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), tame-plus extension.
The actual empty-height set has the literal dyadic liminf exp(-1). -/
theorem tamePlusVoidDyadicLiminf {f : ℕ → ℕ} (hf : Class f) (hz : tame f) :
    (Real.exp (-1) : EReal) ≤
      liminf (fun Y : ℝ => (((Vdyadic f Y : ℝ)/Y) : EReal)) atTop := by
  apply realLiminfLowerOfEpsilon
  intro ε hε
  obtain ⟨Y₀,hY₀,hbound⟩ := (tamePlusVoidLower hf hz).1 ε hε
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  exact (le_div_iff₀ (by linarith : 0 < Y)).mpr (hbound Y hY)

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), tame-plus extension.
The actual empty-height set has the literal natural liminf exp(-1). -/
theorem tamePlusVoidNaturalLiminf {f : ℕ → ℕ} (hf : Class f) (hz : tame f) :
    (Real.exp (-1) : EReal) ≤
      liminf (fun X : ℝ => (((V f X : ℝ)/X) : EReal)) atTop := by
  apply realLiminfLowerOfEpsilon
  intro ε hε
  obtain ⟨X₀,hX₀,hbound⟩ := (tamePlusVoidLower hf hz).2 ε hε
  filter_upwards [eventually_ge_atTop X₀] with X hX
  exact (le_div_iff₀ (by linarith : 0 < X)).mpr (hbound X hX)

end LambertDigits.Pairs.Arithmetic
