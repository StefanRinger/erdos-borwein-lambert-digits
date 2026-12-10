import LambertDigits.Pairs.Arithmetic.RepeatedSourcesFinite
import LambertDigits.Additive.BoundedPrimeSources
import LambertDigits.Additive.Laws

/-! # All-real repeated-source limits from the actual first moment and void law -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the genuine first
source moment equals one for every additive function with prime value one. -/
theorem additiveSourceMassLower {w : ℕ→ℕ} (hw : Class w) :
    LambertDigits.Additive.SourceMassLower w := by
  intro ε hε
  exact LambertDigits.Additive.boundedPrimeSourceMassLower hw.additive 1
    (fun p hp=>(hw.prime p hp).le) hε

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), a true first-moment
limit and true void law squeeze the actual smaller-partner count,
without any assertion about an unbounded second moment. -/
theorem repeatedSourcesNatLimitOfSourceMass (w : ℕ→ℕ)
    (hsource : LambertDigits.Additive.SourceMassLower w) (d : ℝ)
    (hvoid : Tendsto (fun N : ℕ=>(LambertDigits.Additive.Model.V w (N : ℝ) : ℝ)/(N : ℝ)) atTop (𝓝 d)) :
    Tendsto (fun N : ℕ=>(repeatedSources w (N : ℝ) : ℝ)/(N : ℝ)) atTop (𝓝 d) := by
  have hmass := LambertDigits.Additive.sourceMassMeanTendsto w hsource
  have hlower := (hmass.add hvoid).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hlower' : Tendsto (fun N : ℕ=>
      (∑m∈Icc 1 N,(H w m : ℝ))/(N : ℝ)+(LambertDigits.Additive.Model.V w (N : ℝ) : ℝ)/(N : ℝ)-1)
      atTop (𝓝 d) := by simpa only [add_sub_cancel_left] using hlower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower' hvoid
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNp : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hfinite := sum_H_le_nonvalues_add_repeats w N
    have hdiv := div_le_div_of_nonneg_right hfinite hNp.le
    rw [add_div,sub_div,div_self hNp.ne'] at hdiv
    linarith
  · filter_upwards [] with N
    exact div_le_div_of_nonneg_right (by exact_mod_cast repeatedSourcesLeVoids w N)
      (Nat.cast_nonneg N)

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the exact smaller-partner
frequency holds for every additive prime-value-one function under the ordinary AS input. -/
theorem additiveRepeatedSourcesNatLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ→ℕ} (hw : Class w) :
    Tendsto (fun N : ℕ=>(repeatedSources w (N : ℝ) : ℝ)/(N : ℝ))
      atTop (𝓝 (Real.exp (-1))) := by
  apply repeatedSourcesNatLimitOfSourceMass w (additiveSourceMassLower hw)
  have h := (LambertDigits.Additive.additiveNaturalAtom hAS hw 0).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def,LambertDigits.Correlation.Natural.natFrequencyReal,LambertDigits.Additive.Model.V,Nat.factorial_zero,Nat.cast_one,div_one]
    using h

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the original
smaller-partner count is unchanged on replacing a real source endpoint by its floor. -/
theorem repeatedSourcesFloorEq (w : ℕ→ℕ) (X : ℝ) :
    repeatedSources w (⌊X⌋₊ : ℝ)=repeatedSources w X := by
  simp only [repeatedSources,prefixCount,Nat.floor_natCast]

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the exact repeated-source
frequency converges through all real endpoints, with the literal original count. -/
theorem additiveRepeatedSourcesLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ→ℕ} (hw : Class w) :
    Tendsto (fun X : ℝ=>(repeatedSources w X : ℝ)/X)
      atTop (𝓝 (Real.exp (-1))) := by
  have h := ((additiveRepeatedSourcesNatLimit hAS hw).comp
    (tendsto_nat_floor_atTop (α := ℝ))).mul (tendsto_nat_floor_div_atTop (R := ℝ))
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hn : (⌊X⌋₊ : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.floor_pos.mpr hX))
  dsimp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ hn,repeatedSourcesFloorEq]

#print axioms additiveRepeatedSourcesLimit
end LambertDigits.Pairs.Arithmetic
