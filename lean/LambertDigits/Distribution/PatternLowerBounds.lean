import LambertDigits.Additive.PatternNonvalues

/-! # Closed correlation-free lower bounds for every finite nonvalue pattern -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology
namespace LambertDigits.Distribution

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal original pattern count has the all-scale dyadic and natural
prefix lower bounds, and its lower natural density is at least exp(-|F|).
Source: LambertDigits.Additive.nonvaluePatternDyadicLower / nonvaluePatternPrefixLower /
nonvaluePatternLowerNaturalDensity. No correlation input occurs in this proof.
-/
theorem nonvaluePatternLowerBounds {w : ℕ → ℕ} (hw : Class w) (F : Finset ℕ) :
    (∀ε : ℝ,0<ε → ∃Y₀ : ℝ,1≤Y₀ ∧ ∀Y : ℝ,Y₀≤Y →
      (Real.exp (-(F.card : ℝ))-ε)*Y≤
        (dyadicCount (fun m => ∀f∈F,H w (m+f)=0) Y : ℝ)) ∧
    (∀ε : ℝ,0<ε → ∃X₀ : ℝ,1≤X₀ ∧ ∀X : ℝ,X₀≤X →
      (Real.exp (-(F.card : ℝ))-ε)*X≤
        (prefixCount (fun m => ∀f∈F,H w (m+f)=0) X : ℝ)) ∧
    Real.exp (-(F.card : ℝ)) ≤ lowerNaturalDensity {m | ∀f∈F,H w (m+f)=0} :=
  ⟨LambertDigits.Additive.nonvaluePatternDyadicLower hw F,
    LambertDigits.Additive.nonvaluePatternPrefixLower hw F,
    LambertDigits.Additive.nonvaluePatternLowerNaturalDensity hw F⟩

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.nonvaluePatternLowerBounds
