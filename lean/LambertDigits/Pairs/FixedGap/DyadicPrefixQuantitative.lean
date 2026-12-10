import LambertDigits.Pairs.FixedGap.DyadicPrefixRateBounds

/-! # Preservation of the literal relative error in the dyadic-to-prefix transfer -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Pairs.FixedGap
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the actual slow normalization preserves the displayed relative error through all real prefixes. -/
theorem weightedPrefixErrorBound (P : ℕ → Prop) (κ : ℝ)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      |prefixWeight u*((LambertDigits.Arithmetic.Model.dyadicCount P u : ℝ)/u)-κ| ≤ C*relativeErrorRate u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x-κ| ≤ C*relativeErrorRate x := by
  obtain ⟨C, hC, hbound⟩ := h
  let g : ℝ → ℝ := fun x =>
    (prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x-κ)/relativeErrorRate x
  let a : ℝ → ℝ := fun x =>
    (1/2 : ℝ)*(prefixWeight x/prefixWeight (x/2))*(relativeErrorRate (x/2)/relativeErrorRate x)
  let e : ℝ → ℝ := fun x =>
    (prefixWeight x/prefixWeight (x/2)-1)/relativeErrorRate x
  have hh : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have ha : Tendsto a atTop (𝓝 (1/2 : ℝ)) := by
    have ht := (prefixWeightHalfRatioTendsto.mul relativeErrorRateHalfRatioTendsto).const_mul (1/2 : ℝ)
    simpa only [a, mul_one, mul_assoc] using ht
  have hae : ∀ᶠ x : ℝ in atTop, a x ≤ (3/4 : ℝ) :=
    ha.eventually (ge_mem_nhds (by norm_num : (1/2 : ℝ) < 3/4))
  have hee : ∀ᶠ x : ℝ in atTop, |e x| ≤ 1 := by
    have he := prefixWeightHalfRatioErrorTendsto.abs.eventually
      (ge_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
    simpa only [e, Function.comp_apply] using he
  have hstep : ∀ᶠ x : ℝ in atTop,
      |g x| ≤ (3/4 : ℝ)*|g (x/2)|+((3/4 : ℝ)*C+|κ|) := by
    filter_upwards [hae, hee, hh.eventually hbound,
      lambdaTendstoAtTop.eventually_gt_atTop 1,
      (lambdaTendstoAtTop.comp hh).eventually_gt_atTop 1,
      (prefixWeightTendstoAtTop.comp hh).eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with x hax hex hd hxLam hhLam hw hx
    dsimp only [Function.comp_apply] at hd hhLam hw
    have hrx := relativeErrorRatePos hxLam
    have hrh := relativeErrorRatePos hhLam
    have ha0 : 0 ≤ a x := by
      dsimp [a]
      exact mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (prefixWeightNonneg x) hw.le)) (div_nonneg hrh.le hrx.le)
    let d : ℝ := (prefixWeight (x/2)*((LambertDigits.Arithmetic.Model.dyadicCount P (x/2) : ℝ)/(x/2))-κ)/
      relativeErrorRate (x/2)
    have hdC : |d| ≤ C := by
      dsimp [d]
      rw [abs_div, abs_of_pos hrh]
      exact (div_le_iff₀ hrh).mpr hd
    have hinc : (LambertDigits.Arithmetic.Model.prefixCount P (x/2) : ℝ)+(LambertDigits.Arithmetic.Model.dyadicCount P (x/2) : ℝ) =
        (LambertDigits.Arithmetic.Model.prefixCount P x : ℝ) := by
      have he := LambertDigits.Arithmetic.Model.prefixCount_add_dyadicCount P (x/2) (by positivity)
      rw [show (2 : ℝ)*(x/2) = x by ring] at he
      exact_mod_cast he
    have hid : g x = a x*g (x/2)+a x*d+κ*e x := by
      dsimp only [g, a, d, e, LambertDigits.Correlation.Natural.natFrequencyReal]
      rw [← hinc]
      field_simp [hx.ne', hw.ne', hrx.ne', hrh.ne']
      ring
    rw [hid]
    calc
      _ ≤ |a x*g (x/2)+a x*d|+|κ*e x| := abs_add_le _ _
      _ ≤ (|a x*g (x/2)|+|a x*d|)+|κ*e x| := by
        exact add_le_add (abs_add_le (a x*g (x/2)) (a x*d)) le_rfl
      _ = a x*|g (x/2)|+a x*|d|+|κ| *|e x| := by
        rw [abs_mul (a x) (g (x/2)), abs_mul (a x) d, abs_mul κ (e x), abs_of_nonneg ha0]
      _ ≤ (3/4 : ℝ)*|g (x/2)|+(3/4 : ℝ)*C+|κ| *1 := by
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hax (abs_nonneg _))
            (mul_le_mul hax hdC (abs_nonneg _) (by norm_num)))
          (mul_le_mul_of_nonneg_left hex (abs_nonneg _))
      _ = _ := by ring
  obtain ⟨K, hK, hKbound⟩ := eventualBoundOfHalfContraction g
    (q := (3/4 : ℝ)) (A := (3/4 : ℝ)*C+|κ|)
    (by norm_num) (by norm_num) (by positivity) (weightedPrefixRateLocalBound P κ) hstep
  refine ⟨K+1, by linarith, ?_⟩
  filter_upwards [hKbound, lambdaTendstoAtTop.eventually_gt_atTop 1] with x hx hLam
  have hr := relativeErrorRatePos hLam
  have hKG : |g x| ≤ K+1 := by linarith
  dsimp only [g] at hKG
  rw [abs_div, abs_of_pos hr] at hKG
  exact (div_le_iff₀ hr).mp hKG

/-- Paper: cor:single-gap (Corollary 4.7), the complete quantitative transfer for the exact displayed floor counts. -/
theorem dyadicPrefixErrorBound (P : ℕ → Prop) (κ : ℝ)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      |(2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)/u)*
        (((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter P).card : ℝ)-κ| ≤ C*relativeErrorRate u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
        (((Ioc 0 ⌊x⌋₊).filter P).card : ℝ)-κ| ≤ C*relativeErrorRate x := by
  have hdyadic : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      |prefixWeight u*((LambertDigits.Arithmetic.Model.dyadicCount P u : ℝ)/u)-κ| ≤ C*relativeErrorRate u := by
    obtain ⟨C, hC, he⟩ := h
    refine ⟨C, hC, ?_⟩
    filter_upwards [he] with u hu
    convert hu using 1 <;> simp only [prefixWeight, LambertDigits.Arithmetic.Model.dyadicCount] <;> congr 1 <;> ring
  obtain ⟨C, hC, he⟩ := weightedPrefixErrorBound P κ hdyadic
  refine ⟨C, hC, ?_⟩
  filter_upwards [he] with x hx
  convert hx using 1 <;> simp only [prefixWeight, LambertDigits.Correlation.Natural.natFrequencyReal, prefixCountEqIoc] <;>
    congr 1 <;> ring

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.weightedPrefixErrorBound
#print axioms LambertDigits.Pairs.FixedGap.dyadicPrefixErrorBound
