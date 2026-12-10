import LambertDigits.Pairs.Arithmetic.RepeatedSourcesLimits
import LambertDigits.Additive.BoundedPrimeRepeated
import LambertDigits.Additive.BoundedPrimeOrderedCollisions
import LambertDigits.Additive.ActiveColoredPoisson

/-! # Corollary on its literal three distinct source-count assertions
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the original
smaller-partner count has lower natural density at least exp(-1),
without any correlation or pair-upper-bound input. -/
theorem additiveRepeatedSourcesLower {w : ℕ→ℕ} (hw : Class w) :
    ∀ε : ℝ,0<ε→∃X₀ : ℝ,1 ≤ X₀ ∧ ∀X : ℝ,X₀ ≤ X→
      (Real.exp (-1)-ε)*X ≤ (repeatedSources w X : ℝ) :=
  (LambertDigits.Additive.boundedPrimeUniversalLowerBounds hw.additive 1 le_rfl
    (fun p hp=>(hw.prime p hp).le)
    (LambertDigits.Additive.Active.constantPrimeActiveDivergence w (by decide) hw.prime)).2

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), original ordered
pairs of distinct sources have lower asymptotic coefficient one,
without correlation and with the exact ordered-pair convention. -/
theorem additiveOrderedPairsLower {w : ℕ→ℕ} (hw : Class w) :
    ∀ε : ℝ,0<ε→∃N₀ : ℕ,1 ≤ N₀ ∧ ∀N : ℕ,N₀ ≤ N→
      (1-ε)*(N : ℝ) ≤ (G w N : ℝ) := by
  have hh := LambertDigits.Additive.boundedPrimeOrderedCollisions hw.additive 1 le_rfl
    (fun p hp=>(hw.prime p hp).le)
    (LambertDigits.Additive.Active.constantPrimeActiveDivergence w (by decide) hw.prime)
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hh.1 ε hε)
  refine ⟨max 1 N₀,le_max_left _ _,fun N hN=>?_⟩
  have h := hN₀ N ((le_max_right _ _).trans hN)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hh.2 ε) (Nat.cast_nonneg N)).trans h

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the ordered-pair
lower bound also holds on every sufficiently large real source endpoint. -/
theorem additiveOrderedPairsRealLower {w : ℕ→ℕ} (hw : Class w)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠX : ℝ in atTop,(1-ε)*X ≤ (G w ⌊X⌋₊ : ℝ) := by
  have hdiv := LambertDigits.Additive.Active.constantPrimeActiveDivergence w (by decide) hw.prime
  have hh := LambertDigits.Additive.boundedPrimeOrderedCollisions hw.additive 1 le_rfl
    (fun p hp=>(hw.prime p hp).le) hdiv
  filter_upwards [LambertDigits.Additive.boundedPrimeOrderedCollisionsReal hw.additive 1 le_rfl
    (fun p hp=>(hw.prime p hp).le) hdiv ε hε,eventually_ge_atTop (0 : ℝ)] with X hX h0
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hh.2 ε) h0).trans hX

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), complete repeated
values statement: two unconditional lower bounds and the exact all-real
smaller-partner frequency under the ordinary correlation input. -/
theorem additiveShiftPairs (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {w : ℕ→ℕ} (hw : Class w) :
    (∀ε : ℝ,0<ε→∃X₀ : ℝ,1 ≤ X₀ ∧ ∀X : ℝ,X₀ ≤ X→
      (Real.exp (-1)-ε)*X ≤ (repeatedSources w X : ℝ)) ∧
    (∀ε : ℝ,0<ε→∃N₀ : ℕ,1 ≤ N₀ ∧ ∀N : ℕ,N₀ ≤ N→
      (1-ε)*(N : ℝ) ≤ (G w N : ℝ)) ∧
    Tendsto (fun X : ℝ=>(repeatedSources w X : ℝ)/X)
      atTop (𝓝 (Real.exp (-1))) :=
  ⟨additiveRepeatedSourcesLower hw,additiveOrderedPairsLower hw,additiveRepeatedSourcesLimit hAS hw⟩

#print axioms additiveRepeatedSourcesLower
#print axioms additiveOrderedPairsLower
#print axioms additiveShiftPairs
end LambertDigits.Pairs.Arithmetic
