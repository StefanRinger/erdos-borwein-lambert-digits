import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceCollisionLower
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceVoidLower
import LambertDigits.Pairs.Arithmetic.PureData
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # The literal correlation-free lower conclusions of the arithmetic interface -/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Pairs.Arithmetic

/-- The epsilon form of an asymptotic lower bound implies the literal
extended-real liminf, with no boundedness assumption on the function. -/
theorem realLiminfLowerOfEpsilon {α : Type*} (F : Filter α)
    (f : α → ℝ) (a : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in F, a - ε ≤ f x) :
    (a : EReal) ≤ liminf (fun x => (f x : EReal)) F := by
  apply (le_liminf_iff).2
  intro z hz
  obtain ⟨q, hzq, hqa⟩ := EReal.exists_between_coe_real hz
  have hq : q < a := EReal.coe_lt_coe_iff.mp hqa
  filter_upwards [h ((a-q)/2) (by linarith)] with x hx
  exact hzq.trans (EReal.coe_lt_coe_iff.mpr (by linarith))

/-- Paper: prop:arith-interface (Proposition 3.3(i)).
Both the full and every fixed near dilation mean have the actual
collision lower bound, without an upper pair or correlation input. -/
alias arithmeticCollisionMeanLower :=
  LambertDigits.NumberFields.Galois.PartiallyActiveData.collisionMean_lower

/-- Paper: prop:arith-interface (Proposition 3.3(i)).
The exact class-pair count has the stated lower natural liminf. -/
theorem arithmeticCumulativeLiminf {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r R γ : ℕ) (hr : 0 < r) :
    (d.collisionConstant r R γ : EReal) ≤
      liminf (fun X : ℝ => (((d.cumulativePairs r R γ X : ℝ)/X) : EReal)) atTop := by
  apply realLiminfLowerOfEpsilon
  intro ε hε
  filter_upwards [d.cumulativePairs_lower r R γ hr ε hε,
    eventually_gt_atTop (0 : ℝ)] with X hX hpos
  exact (le_div_iff₀ hpos).mpr hX

/-- Paper: prop:arith-interface (Proposition 3.3(iii)).
Merged empty heights have the literal dyadic liminf exp(-delta).
Every positive source with a nonzero original unit mark is excluded. -/
theorem arithmeticVoidDyadicLiminf {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r : ℕ) (hr : 0 < r) :
    (Real.exp (-d.supportDensity) : EReal) ≤
      liminf (fun Y : ℝ => (((LambertDigits.Arithmetic.Model.dyadicCount (d.EmptyHeight r) Y : ℝ)/Y) : EReal))
        atTop := by
  apply realLiminfLowerOfEpsilon
  intro ε hε
  obtain ⟨Y₀, hY₀, hbound⟩ := d.dyadic_empty_sites_partially_active r hr ε hε
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have hpos : 0 < Y := by linarith
  exact (le_div_iff₀ hpos).mpr (hbound Y hY)

/-- Paper: prop:arith-interface (Proposition 3.3(iii)).
The same merged empty-height set has lower natural density exp(-delta). -/
theorem arithmeticVoidNaturalLiminf {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r : ℕ) (hr : 0 < r) :
    (Real.exp (-d.supportDensity) : EReal) ≤
      liminf (fun X : ℝ => (((LambertDigits.Arithmetic.Model.prefixCount (d.EmptyHeight r) X : ℝ)/X) : EReal))
        atTop := by
  apply realLiminfLowerOfEpsilon
  intro ε hε
  obtain ⟨X₀, hX₀, hbound⟩ := d.natural_empty_sites_partially_active r hr ε hε
  filter_upwards [eventually_ge_atTop X₀] with X hX
  have hpos : 0 < X := by linarith
  exact (le_div_iff₀ hpos).mpr (hbound X hX)

/-- Paper: prop:arith-interface (Proposition 3.3(i),(iii)).
All original lower conclusions, through every real scale, for arbitrary
positive activity including half activity. -/
theorem arithmeticCountingLowerBounds {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r : ℕ) (hr : 0 < r) :
    d.lowerBounds r :=
  ⟨d.collision_lower_bounds r hr, d.dyadic_empty_sites_partially_active r hr,
    d.natural_empty_sites_partially_active r hr⟩

/-- Paper: prop:arith-interface (Proposition 3.3(i),(iii)).
The fully active pure data of Definition have the same unconditional
lower conclusions for their unchanged original coefficients.
-/
theorem fullyActiveArithmeticLowerBounds {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (r : ℕ) (hr : 0 < r) :
    (fullyActiveData d).lowerBounds r :=
  arithmeticCountingLowerBounds (fullyActiveData d) r hr

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.arithmeticCountingLowerBounds
#print axioms LambertDigits.Pairs.Arithmetic.arithmeticCumulativeLiminf
#print axioms LambertDigits.Pairs.Arithmetic.arithmeticVoidNaturalLiminf
