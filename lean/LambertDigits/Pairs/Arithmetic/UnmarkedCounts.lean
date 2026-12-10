import LambertDigits.Pairs.Logarithmic.Window
import LambertDigits.Arithmetic.Model.MinusElementary
import LambertDigits.Resonance.Natural.HittingLaws

/-! # Literal separate counters for the two unmarked signs -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:res-natural-conditional (Corollary 3.10). Both positive
sources are bounded by X; the plus-omega pair is counted exactly once.
-/
def omegaPlusPairs (X : ℝ) : ℕ :=
  (((Icc 1 ⌊X⌋₊) ×ˢ (Icc 1 ⌊X⌋₊)).filter fun p => p.1 < p.2 ∧
    p.1 + LambertDigits.Arithmetic.Model.omega p.1 = p.2 + LambertDigits.Arithmetic.Model.omega p.2).card

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The minus
counter has its own literal height equality and the same unordered convention.
-/
def omegaMinusPairs (X : ℝ) : ℕ :=
  (((Icc 1 ⌊X⌋₊) ×ˢ (Icc 1 ⌊X⌋₊)).filter fun p => p.1 < p.2 ∧
    p.1 - LambertDigits.Arithmetic.Model.omega p.1 = p.2 - LambertDigits.Arithmetic.Model.omega p.2).card

/-- Paper: cor:res-natural-conditional (Corollary 3.10), its requested
Omega extension. This explicitly counts multiplicities in the plus height.
-/
def bigOmegaPlusPairs (X : ℝ) : ℕ :=
  (((Icc 1 ⌊X⌋₊) ×ˢ (Icc 1 ⌊X⌋₊)).filter fun p => p.1 < p.2 ∧
    p.1 + ArithmeticFunction.cardFactors p.1 =
      p.2 + ArithmeticFunction.cardFactors p.2).card

/-- Paper: cor:res-natural-conditional (Corollary 3.10), its requested
Omega extension. This is the separate minus multiplicity-height counter.
-/
def bigOmegaMinusPairs (X : ℝ) : ℕ :=
  (((Icc 1 ⌊X⌋₊) ×ˢ (Icc 1 ⌊X⌋₊)).filter fun p => p.1 < p.2 ∧
    p.1 - ArithmeticFunction.cardFactors p.1 =
      p.2 - ArithmeticFunction.cardFactors p.2).card

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The literal
plus preimage count uses all positive sources, which necessarily lie below m.
-/
def omegaPlusCount (m : ℕ) : ℕ :=
  ((Icc 1 m).filter fun n => n + LambertDigits.Arithmetic.Model.omega n = m).card

/-- Paper: cor:res-natural-conditional (Corollary 3.10). Every actual
minus preimage lies below 2m, as proved by the existing source-bound theorem.
-/
def omegaMinusCount (m : ℕ) : ℕ :=
  ((Icc 1 (2*m)).filter fun n => n - LambertDigits.Arithmetic.Model.omega n = m).card

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem omegaPlusPairsEq (X : ℝ) : omegaPlusPairs X = LambertDigits.Pairs.Logarithmic.N2 X := rfl

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem omegaMinusPairsEq (X : ℝ) : omegaMinusPairs X = LambertDigits.Pairs.Logarithmic.N2minus X := rfl

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem omegaPlusCountEq (m : ℕ) : omegaPlusCount m = LambertDigits.Arithmetic.Model.Hplus m := rfl

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem omegaMinusCountEq (m : ℕ) : omegaMinusCount m = LambertDigits.Arithmetic.Model.Hminus m := rfl

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The actual
minus finite source list equals the complete source set of the existing
natural window theorem; no artificial truncation enters the law.
-/
theorem omegaMinusCountSources (m : ℕ) :
    omegaMinusCount m = (LambertDigits.Digits.Laws.sourcesMinus m).card := by
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, LambertDigits.Digits.Laws.mem_sourcesMinus]
  constructor
  · intro h
    exact ⟨h.1.1,h.2⟩
  · intro h
    refine ⟨⟨h.1,?_⟩,h.2⟩
    exact h.2 ▸ LambertDigits.Arithmetic.Model.source_le_twice_hMinus n

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.omegaMinusCountSources
