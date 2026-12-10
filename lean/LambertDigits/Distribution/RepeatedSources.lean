import LambertDigits.Distribution.FullyActive
import LambertDigits.Pairs.Arithmetic.RepeatedSources

/-! # Repeated sources and ordered pairs
-/
noncomputable section
open Filter Finset Real LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Distribution

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the original
smaller-partner count has lower density at least exp(-1).
Source: LambertDigits.Pairs.Arithmetic.additiveRepeatedSourcesLower.
-/
theorem repeatedSourcesLower {w : ℕ→ℕ} (hw : Class w) :
    ∀ε : ℝ,0<ε→∃X₀ : ℝ,1 ≤ X₀ ∧ ∀X : ℝ,X₀ ≤ X→
      (Real.exp (-1)-ε)*X ≤ (repeatedSources w X : ℝ) :=
  LambertDigits.Pairs.Arithmetic.additiveRepeatedSourcesLower hw

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the actual ordered
pair count has lower coefficient one without correlation.
Source: LambertDigits.Pairs.Arithmetic.additiveOrderedPairsLower.
-/
theorem additiveOrderedPairsLower {w : ℕ→ℕ} (hw : Class w) :
    ∀ε : ℝ,0<ε→∃N₀ : ℕ,1 ≤ N₀ ∧ ∀N : ℕ,N₀ ≤ N→
      (1-ε)*(N : ℝ) ≤ (G w N : ℝ) :=
  LambertDigits.Pairs.Arithmetic.additiveOrderedPairsLower hw

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the original
smaller-partner frequency converges through every real prefix endpoint.
Source: LambertDigits.Pairs.Arithmetic.additiveRepeatedSourcesLimit.
-/
theorem repeatedSourcesLimit {w : ℕ→ℕ} (hw : Class w) :
    Tendsto (fun X : ℝ=>(repeatedSources w X : ℝ)/X)
      atTop (𝓝 (Real.exp (-1))) :=
  LambertDigits.Pairs.Arithmetic.additiveRepeatedSourcesLimit theoremAS_fullyActive hw

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), all three literal
source assertions with the ordinary AS input discharged by its closed theorem.
Source: LambertDigits.Pairs.Arithmetic.additiveShiftPairs.
-/
theorem additiveShiftPairs {w : ℕ→ℕ} (hw : Class w) :
    (∀ε : ℝ,0<ε→∃X₀ : ℝ,1 ≤ X₀ ∧ ∀X : ℝ,X₀ ≤ X→
      (Real.exp (-1)-ε)*X ≤ (repeatedSources w X : ℝ)) ∧
    (∀ε : ℝ,0<ε→∃N₀ : ℕ,1 ≤ N₀ ∧ ∀N : ℕ,N₀ ≤ N→
      (1-ε)*(N : ℝ) ≤ (G w N : ℝ)) ∧
    Tendsto (fun X : ℝ=>(repeatedSources w X : ℝ)/X)
      atTop (𝓝 (Real.exp (-1))) :=
  LambertDigits.Pairs.Arithmetic.additiveShiftPairs theoremAS_fullyActive hw

#print axioms repeatedSourcesLower
#print axioms additiveOrderedPairsLower
#print axioms repeatedSourcesLimit
#print axioms additiveShiftPairs
end LambertDigits.Distribution
