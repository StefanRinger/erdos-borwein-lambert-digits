import LambertDigits.Transcendence.LinearForms.ValueGapExponent
import LambertDigits.Transcendence.LinearForms.ValueGapNormConclusion
import LambertDigits.Transcendence.LinearForms.ValueGapDenominatorBudget

/-! # The complete algebraic value gap of the CW route

The fixed radical field, its actual finite degree, the actual half-lattice
jet, its integrality after multiplication by the concrete common denominator,
and all house and denominator upper bounds are established in the imported
modules. The original contract is closed here without alteration.
-/

noncomputable section

open LambertDigits.Resonance.Geometry.Converse

namespace LambertDigits.Transcendence.LinearForms

/-- The original algebraic zero-or-lower-bound statement without an open assumption. -/
theorem algebraic_value_gap : algebraicValueGap := by
  intro b a_c ha
  let n := Module.finrank ℚ (cwRootField b)
  let C := cwHalfJetHouseConstant b a_c
  let g : ℝ := (n : ℝ) * (310 * (b.degree : ℝ)) + ((n - 1 : ℕ) : ℝ) * C
  have hn : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < Module.finrank ℚ (cwRootField b) from Module.finrank_pos)
  have hd : (0 : ℝ) < b.degree := by exact_mod_cast b.degree_pos
  have hC : 0 < C := cwHalfJetHouseConstant_pos b a_c ha
  have hg : 0 < g := by dsimp [g]; positivity
  refine ⟨g, hg, 2, le_rfl, ?_⟩
  intro ν hν
  refine ⟨cwSeedHeightThreshold b.degree ν 1, ?_, ?_⟩
  · exact le_max_left _ _
  intro B hthreshold p q hq hheight
  dsimp only
  intro J hJ c hsupport hcoeff r k s hrs hs _hodd
  have hB : 2 ≤ B := (cw_seed_threshold_bounds b.degree ν 1 B hthreshold).1
  have hp : |(p : ℝ)| ≤ B :=
    (le_max_left |(p : ℝ)| (q : ℝ)).trans ((le_max_left _ 2).trans hheight)
  have hqB : (q : ℝ) ≤ B :=
    (le_max_right |(p : ℝ)| (q : ℝ)).trans ((le_max_left _ 2).trans hheight)
  have hsum : r + k ≤ (r + k) * 2 ^ (J + 1) :=
    Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)
  have hr : r ≤ (cwParameters b.degree ν B).T := by omega
  have hk : k ≤ (cwParameters b.degree ν B).T := by omega
  have hden := cwHalfJetDenominator_le_exp b.degree ν B q J
    (Nat.succ_le_of_lt b.degree_pos) hν hB hq hqB hJ
  have hhouse := cwHalfJetAlgebraic_house_le_exp b ν B a_c hν hthreshold
    p q J r k s c hq hp hr hk hs.le hcoeff hsupport
  have h := cwHalfJet_zero_or_exp_lower_bound b (cwParameters b.degree ν B)
    p q J r k s c hq hr hk (310 * (b.degree : ℝ)) C (cwScale ν 7 B) hden hhouse
  simpa only [g, n, neg_mul] using h

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.algebraic_value_gap
