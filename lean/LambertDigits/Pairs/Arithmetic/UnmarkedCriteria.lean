import LambertDigits.Pairs.Arithmetic.UnmarkedExcessUpper
import LambertDigits.Pairs.Arithmetic.UnmarkedMinusBoundary
import LambertDigits.Pairs.Arithmetic.UnmarkedNaturalLaws
import LambertDigits.Pairs.Arithmetic.UpperCriterion

/-! # The four actual unmarked criteria, separately for both signs -/

noncomputable section
open Filter
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The literal
extended-real cumulative upper criterion for the separate minus map.
-/
def OmegaMinusUpperCriterion : Prop :=
  Filter.limsup (fun x : ℝ => (((omegaMinusPairs x : ℝ)/x) : EReal)) atTop ≤
    ((1/2 : ℝ) : EReal)

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The genuine
unconditional cumulative lower bound closes the minus limsup criterion.
-/
theorem omegaMinusUpperIffPairs :
    OmegaMinusUpperCriterion ↔
      Tendsto (fun x : ℝ => (omegaMinusPairs x : ℝ)/x) atTop (𝓝 (1/2)) := by
  constructor
  · intro hupper
    apply tendsto_order.mpr
    constructor
    · intro r hr
      obtain ⟨x₀,hx₀,hbound⟩ :=
        LambertDigits.Pairs.Logarithmic.pairs_lower_half_minus ((1/2-r)/2) (by linarith)
      filter_upwards [eventually_ge_atTop x₀] with x hx
      have hxpos : 0 < x := by linarith
      have hl := (le_div_iff₀ hxpos).mpr (hbound x hx)
      change 1/2-(1/2-r)/2 ≤ (omegaMinusPairs x : ℝ)/x at hl
      linarith
    · intro r hr
      have hrE : ((1/2 : ℝ) : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.mpr hr
      have he := eventually_lt_of_limsup_lt (hupper.trans_lt hrE)
      exact he.mono (fun x hx => EReal.coe_lt_coe_iff.mp hx)
  · intro h
    exact (EReal.tendsto_coe.mpr h).limsup_eq.le

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The local
minus collision limit makes the original positive full excess vanish.
-/
theorem omegaMinusExcessOfCollision
    (hC : Tendsto LambertDigits.Arithmetic.Model.Cminus atTop (𝓝 (1/2))) :
    Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0) := by
  have habs : Tendsto LambertDigits.Collision.absoluteMinus atTop (𝓝 0) := by
    change Tendsto (fun u : ℝ => |LambertDigits.Arithmetic.Model.Cminus u-1/2|) atTop (𝓝 0)
    simpa only [sub_self,abs_zero] using (hC.sub_const (1/2)).abs
  exact squeeze_zero LambertDigits.Collision.excess_minus_nonneg
    LambertDigits.Collision.excess_minus_le_absolute
    (LambertDigits.Correlation.Natural.dilation_mean_tendsto_zero habs)

/-- Paper: cor:res-natural-conditional (Corollary 3.10). A genuine
prefix limit follows from its unconditional lower half and its actual
positive dilation excess, with every crossing pair paid.
-/
theorem unmarkedHalfLimitOfExcess (N : ℝ → ℕ) (C E : ℝ → ℝ)
    (hmono : Monotone N)
    (hlower : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (1/2-ε)*x ≤ (N x : ℝ))
    (hsplit : ∀ u : ℝ, 0 < u → (N (2*u) : ℝ) = (N u : ℝ)+u*(C u+E u))
    (hcross : Tendsto E atTop (𝓝 0))
    (hex : Tendsto (unmarkedDilationExcess C (1/2)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (N x : ℝ)/x) atTop (𝓝 (1/2)) := by
  have hm : Monotone (fun x : ℝ => (N x : ℝ)) := by
    intro x y hxy
    change (N x : ℝ) ≤ (N y : ℝ)
    exact_mod_cast hmono hxy
  have hupper := unmarkedCumulativeUpper (fun x => (N x : ℝ)) C E
    (1/2) (by norm_num) hm hsplit hcross hex
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨x₀,hx₀,hbound⟩ := hlower ((1/2-r)/2) (by linarith)
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hxpos : 0 < x := by linarith
    have hl := (le_div_iff₀ hxpos).mpr (hbound x hx)
    linarith
  · intro r hr
    filter_upwards [hupper ((r-1/2)/2) (by linarith)] with x hx
    linarith

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The true
plus excess alone gives its true cumulative unordered-pair limit.
-/
theorem omegaPlusPairsOfExcess
    (hex : Tendsto LambertDigits.Sieve.Shared.excessPlus atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (omegaPlusPairs x : ℝ)/x) atTop (𝓝 (1/2)) := by
  apply unmarkedHalfLimitOfExcess omegaPlusPairs LambertDigits.Arithmetic.Model.Cplus
    (fun u => (LambertDigits.Pairs.Logarithmic.Q u : ℝ)/u)
  · exact fun _ _ hxy => LambertDigits.Pairs.Logarithmic.N2_mono hxy
  · exact LambertDigits.Pairs.Logarithmic.pairs_lower_half
  · intro u hu
    have hh := LambertDigits.Pairs.Logarithmic.N2_increment_eq hu
    have hq : u*((LambertDigits.Pairs.Logarithmic.Q u : ℝ)/u) = (LambertDigits.Pairs.Logarithmic.Q u : ℝ) := by
      field_simp [hu.ne']
    rw [mul_add,hq]
    change (LambertDigits.Pairs.Logarithmic.N2 (2*u) : ℝ) = (LambertDigits.Pairs.Logarithmic.N2 u : ℝ) +
      (u*LambertDigits.Arithmetic.Model.Cplus u+(LambertDigits.Pairs.Logarithmic.Q u : ℝ))
    linarith
  · exact LambertDigits.Pairs.Logarithmic.Q_div_tendsto
  · simpa only [unmarkedDilationExcessPlus] using hex

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The true
minus excess alone gives its true cumulative unordered-pair limit.
-/
theorem omegaMinusPairsOfExcess
    (hex : Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (omegaMinusPairs x : ℝ)/x) atTop (𝓝 (1/2)) := by
  apply unmarkedHalfLimitOfExcess omegaMinusPairs LambertDigits.Arithmetic.Model.Cminus
    (fun u => (omegaMinusCrossing u : ℝ)/u)
  · exact fun _ _ hxy => LambertDigits.Pairs.Logarithmic.N2minus_mono hxy
  · exact LambertDigits.Pairs.Logarithmic.pairs_lower_half_minus
  · intro u hu
    have hh := omegaMinusPairIncrement hu
    have hq : u*((omegaMinusCrossing u : ℝ)/u) = (omegaMinusCrossing u : ℝ) := by
      field_simp [hu.ne']
    rw [mul_add,hq]
    linarith
  · exact omegaMinusCrossingRate
  · simpa only [unmarkedDilationExcessMinus] using hex

/-- Paper: cor:res-natural-conditional (Corollary 3.10). All four
literal plus criteria are equivalent through every real scale.
-/
theorem omegaPlusPairCriteria :
    (Tendsto LambertDigits.Sieve.Shared.excessPlus atTop (𝓝 0) ↔ LambertDigits.Pairs.Logarithmic.upperPairBound) ∧
    (LambertDigits.Pairs.Logarithmic.upperPairBound ↔
      Tendsto (fun x : ℝ => (omegaPlusPairs x : ℝ)/x) atTop (𝓝 (1/2))) ∧
    (Tendsto (fun x : ℝ => (omegaPlusPairs x : ℝ)/x) atTop (𝓝 (1/2)) ↔
      Tendsto LambertDigits.Arithmetic.Model.Cplus atTop (𝓝 (1/2))) := by
  have hp := epsUpperCriterionIff
  have hc := LambertDigits.Pairs.Logarithmic.Cplus_tendsto_of_N2_tendsto
  have he := LambertDigits.Correlation.Natural.EPSDensities.excess_plus_tendsto_of_cplus_tendsto
  exact ⟨⟨fun h => hp.mpr (omegaPlusPairsOfExcess h),fun h => he (hc (hp.mp h))⟩,
    hp,⟨hc,LambertDigits.Correlation.Natural.n2_tendsto_from_cplus⟩⟩

/-- Paper: cor:res-natural-conditional (Corollary 3.10). All four
literal minus criteria are equivalent, using its own finite source pairs,
its own crossing bound and its own collision excess.
-/
theorem omegaMinusPairCriteria :
    (Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0) ↔ OmegaMinusUpperCriterion) ∧
    (OmegaMinusUpperCriterion ↔
      Tendsto (fun x : ℝ => (omegaMinusPairs x : ℝ)/x) atTop (𝓝 (1/2))) ∧
    (Tendsto (fun x : ℝ => (omegaMinusPairs x : ℝ)/x) atTop (𝓝 (1/2)) ↔
      Tendsto LambertDigits.Arithmetic.Model.Cminus atTop (𝓝 (1/2))) := by
  exact ⟨⟨fun h => omegaMinusUpperIffPairs.mpr (omegaMinusPairsOfExcess h),
    fun h => omegaMinusExcessOfCollision (omegaMinusCollisionOfPairs
      (omegaMinusUpperIffPairs.mp h))⟩,
    omegaMinusUpperIffPairs,⟨omegaMinusCollisionOfPairs,omegaMinusPairsOfCollision⟩⟩

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The plus
cumulative upper criterion already determines every true natural word.
-/
theorem omegaPlusNaturalWordsOfUpper (h : LambertDigits.Pairs.Logarithmic.upperPairBound) :
    UnmarkedNaturalWordLaws omegaPlusCount :=
  omegaPlusNaturalWords (omegaPlusPairCriteria.1.mpr h)

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The separate
minus upper criterion determines its full natural and dyadic word laws.
-/
theorem omegaMinusNaturalWordsOfUpper (h : OmegaMinusUpperCriterion) :
    UnmarkedNaturalWordLaws omegaMinusCount :=
  omegaMinusNaturalWords (omegaMinusPairCriteria.1.mpr h)

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.omegaPlusPairCriteria
#print axioms LambertDigits.Pairs.Arithmetic.omegaMinusPairCriteria
#print axioms LambertDigits.Pairs.Arithmetic.omegaPlusNaturalWordsOfUpper
#print axioms LambertDigits.Pairs.Arithmetic.omegaMinusNaturalWordsOfUpper
