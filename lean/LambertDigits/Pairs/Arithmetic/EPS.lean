import LambertDigits.Pairs.Arithmetic.UpperCriterion
import LambertDigits.Pairs.Arithmetic.ImportHull

/-! # The literal cumulative EPS statements of
-/
noncomputable section
open Filter LambertDigits.Pairs.Logarithmic
open scoped Topology
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:eps-almost-all (Corollary 4.6), sources with another
positive partner have lower coefficient exp(-1), independently of AS
and of the pair upper bound. The partner is not restricted to the prefix. -/
theorem epsSourcesLower :
    ∀ε : ℝ,0<ε → ∃x₀ : ℝ,1≤x₀ ∧ ∀x : ℝ,x₀≤x →
      (Real.exp (-1)-ε)*x≤(N1 x : ℝ) := by
  have h := n1_lower_bound_from_v_mtwo (Real.exp (-1)) 0
    (LambertDigits.Probability.Coupling.theorem_3_1_b LambertDigits.Sieve.model_lemma26)
    ⟨1,le_rfl,fun x _ => by simp⟩
  simpa only [add_zero] using h

/-- Paper: cor:eps-almost-all (Corollary 4.6), the actual cumulative
unordered pair count has lower coefficient 1/2 and upper order O(x),
without any correlation input. The upper order uses the existing
proved EPS-III endpoint, as explicitly cited in the paper. -/
theorem epsPairBounds :
    (∀ε : ℝ,0<ε → ∃x₀ : ℝ,1≤x₀ ∧ ∀x : ℝ,x₀≤x →
      (1/2-ε)*x≤(N2 x : ℝ)) ∧
    (∃C : ℝ,0<C ∧ ∀x : ℝ,1≤x → (N2 x : ℝ)≤C*x) :=
  ⟨pairs_lower_half,pairs_upper_order⟩

/-- Paper: cor:eps-almost-all (Corollary 4.6), all three literal
natural asymptotics, reusing the existing all-scale AS-to-EPS proof. -/
theorem epsNaturalAsymptotics (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    asymptoticsOn atTop :=
  LambertDigits.Correlation.Natural.eps_asymptotics_from_theorem_as hAS

/-- Paper: cor:eps-almost-all (Corollary 4.6), the complete statement
with separate correlation-free bounds, the natural conclusions under
AS, and the independent cumulative upper criterion. -/
theorem epsAlmostAll (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    (∀ε : ℝ,0<ε → ∃x₀ : ℝ,1≤x₀ ∧ ∀x : ℝ,x₀≤x →
      (Real.exp (-1)-ε)*x≤(N1 x : ℝ)) ∧
    (∀ε : ℝ,0<ε → ∃x₀ : ℝ,1≤x₀ ∧ ∀x : ℝ,x₀≤x →
      (1/2-ε)*x≤(N2 x : ℝ)) ∧
    (∃C : ℝ,0<C ∧ ∀x : ℝ,1≤x → (N2 x : ℝ)≤C*x) ∧
    asymptoticsOn atTop ∧
    (upperPairBound → asymptoticsOn atTop) :=
  ⟨epsSourcesLower,epsPairBounds.1,epsPairBounds.2,
    epsNaturalAsymptotics hAS,epsAsymptoticsOfUpperCriterion⟩

end LambertDigits.Pairs.Arithmetic
#print axioms LambertDigits.Pairs.Arithmetic.epsSourcesLower
#print axioms LambertDigits.Pairs.Arithmetic.epsPairBounds
#print axioms LambertDigits.Pairs.Arithmetic.epsNaturalAsymptotics
#print axioms LambertDigits.Pairs.Arithmetic.epsAlmostAll
