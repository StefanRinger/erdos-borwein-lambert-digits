/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfDefinitions
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfPhaseGeometry
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCutoff

/-! # The uniform prime-distance bound away from zero and one half

Paper: `lem:half-distance` (Lemma E.15), second displayed line.
The threshold is uniform in the active set, the multiplicative function,
the phase, modulus, character and height. The only analytic input is the
already closed prime-block input; the small principal twist reuses its
active-window proof unchanged.
-/
noncomputable section
open Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Correlation.Construction

/-- Paper: lem:half-distance (Lemma E.15), selecting a sharp two-phase window from the
full distance. The value of the multiplicative function at zero is irrelevant. -/
theorem partialWindow_halfAway_lower {g : ℕ → ℂ}
    (hg : LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ a b R : ℝ) (P₀ : Set ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Correlation.Interface.DistanceAtLeast δ (θ - 1 / 2))
    (hbR : b ≤ R)
    (hprime : ∀ p : ℕ, p.Prime → a < (p : ℝ) → (p : ℝ) ≤ b →
      g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1) :
    2 * δ ^ (2 : ℕ) * LambertDigits.Arithmetic.Model.primeWindow a b -
        ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ ≤ LambertDigits.Correlation.Interface.distQ g χ t R := by
  let P := (⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ))
  have hP : P ⊆ (⌊R⌋₊).primesLE := fun p hp =>
    Nat.primesLE_mono (Nat.floor_mono hbR) (Finset.mem_filter.mp hp).1
  have hnorm : ∀ n : ℕ, ‖zeroNormalize g n‖ ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · simp [zeroNormalize, hn]
    · rw [zeroNormalize_positive g (Nat.pos_of_ne_zero hn)]
      exact hg.1 n (Nat.pos_of_ne_zero hn)
  have hconst : ∀ p ∈ P,
      zeroNormalize g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1 := by
    intro p hp
    obtain ⟨hp', hap⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpb, hprimep⟩ := Nat.mem_primesLE.mp hp'
    rw [zeroNormalize_positive g hprimep.pos]
    exact hprime p hprimep hap ((Nat.le_floor_iff' hprimep.ne_zero).mp hpb)
  have hfinite := halfAway_primeDistance_lower χ t θ P P₀ hδ hgap hconst
  change 2 * δ ^ (2 : ℕ) * LambertDigits.Arithmetic.Model.primeWindow a b -
    ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ ≤
      ∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand (zeroNormalize g) χ t p at hfinite
  have hfull := hfinite.trans
    (LambertDigits.PrimeInputs.sum_distance_summand_le_distance_square hnorm χ t R P hP)
  rw [← LambertDigits.Correlation.Natural.dist_q_eq_distance_square, distance_zeroNormalize] at hfull
  exact hfull

/-- Paper: lem:half-distance (Lemma E.15), the quadratic phase deficit on a
window of mass at least `λ/8` gives the required square-root bound. -/
theorem halfAway_sqrtLower_of_block {κ l C m d : ℝ} (hκ : κ ≤ 1) (hl : 0 < l)
    (hmass : l / 8 ≤ m) (hlarge : 8 * C ≤ Real.sqrt l)
    (hd : 2 * (l ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) * m - C ≤ d) :
    (κ / 8) * Real.sqrt l ≤ d := by
  have hprod := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ 2 * (l ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) by positivity)
  have hid := LambertDigits.PrimeInputs.quarter_power_sq_mul hl
  have hκprod := mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg l)
  nlinarith

/-- Paper: lem:half-distance (Lemma E.15), the complete second displayed line
with one threshold uniform in all active sets of the stated Mertens class. -/
theorem halfAwayDistance (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    (κ : ℝ) (hκ : 0 < κ) (hκone : κ ≤ 1) :
    LambertDigits.Correlation.Interface.HalfAwayDistance κ := by
  obtain ⟨C, Xb, _hC, _hXb, hblock⟩ := hblocks
  intro A _hA B _hB
  obtain ⟨Y, _hY, hMertens⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 zero_lt_one
  have hsqrt : Tendsto (fun X : ℝ => Real.sqrt (LambertDigits.Correlation.Interface.lam X)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp LambertDigits.PrimeInputs.lambda_tendsto
  have hevent : ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ,
      LambertDigits.Correlation.Interface.MertensDensity P₀ κ B → ∀ (g : ℕ → ℂ) (θ : ℝ),
        LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g →
        LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ →
        LambertDigits.Correlation.Interface.DistanceAtLeast
          ((1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
        LambertDigits.Correlation.Interface.DistanceAtLeast (LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ)))
          (θ - 1 / 2) →
        LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ))
          (Real.log X ^ (1 / 125 : ℝ)) ((κ / 8) * Real.sqrt (LambertDigits.Correlation.Interface.lam X)) := by
    filter_upwards [eventually_ge_atTop Xb, eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 8,
      LambertDigits.PrimeInputs.eventually_lambda_rpow_le_modulus_bound A,
      LambertDigits.PrimeInputs.block_lower_bound_tendsto.eventually_ge_atTop (max 3 Y),
      LambertDigits.PrimeInputs.mean_lower_bound_tendsto.eventually_ge_atTop (max 3 Y),
      eventually_activeSmallWindow_lower hκ B,
      LambertDigits.Correlation.Logarithmic.eventually_small_phase_error_factor (by norm_num : (0 : ℝ) < 1 / 2),
      hsqrt.eventually_ge_atTop (8 * C)]
      with X hXb hX hlog hl hAQ hBwindow hMwindow hsmall herr hlarge
    intro P₀ hM g θ hg hprime hgap hhalfgap
    change 8 ≤ LambertDigits.Correlation.Interface.lam X at hl
    change LambertDigits.Correlation.Interface.lam X ^ A ≤ LambertDigits.PrimeInputs.modulusBound X at hAQ
    have hXpos : 0 < X := zero_lt_one.trans hX
    have hlpos : 0 < LambertDigits.Correlation.Interface.lam X := by linarith
    have hδ : 0 ≤ LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hlpos.le _
    have hXX : X ≤ X ^ (2 : ℕ) := by nlinarith
    have hQB := LambertDigits.PrimeInputs.modulus_bound_le_block_lower_bound hX hlog
    have hQM := LambertDigits.PrimeInputs.modulus_bound_le_mean_lower_bound hX hlog
    have hBord : LambertDigits.PrimeInputs.blockLowerBound X ≤ X :=
      LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)
    have hMord : LambertDigits.PrimeInputs.meanLowerBound X ≤ X ^ (2 : ℕ) :=
      (LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)).trans hXX
    have hupper : LambertDigits.PrimeInputs.smallUpperBound X ≤ X ^ (2 : ℕ) :=
      (LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)).trans hXX
    have hblockprime : ∀ p : ℕ, p.Prime → LambertDigits.PrimeInputs.blockLowerBound X < (p : ℝ) →
        (p : ℝ) ≤ X → g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1 := by
      intro p hp hlo hup
      exact partialPrimeValues_twoPhase hprime hp
        ((hAQ.trans hQB).trans_lt hlo) (hup.trans hXX)
    have hmiddleprime : ∀ p : ℕ, p.Prime → LambertDigits.PrimeInputs.meanLowerBound X < (p : ℝ) →
        (p : ℝ) ≤ X ^ (2 : ℕ) →
          g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1 := by
      intro p hp hlo hup
      exact partialPrimeValues_twoPhase hprime hp ((hAQ.trans hQM).trans_lt hlo) hup
    have hBmass := hMertens _ _ ((le_max_right 3 Y).trans hBwindow) hBord
    have hMmass := hMertens _ _ ((le_max_right 3 Y).trans hMwindow) hMord
    have hBlog : Real.log (Real.log X) -
        Real.log (Real.log (LambertDigits.PrimeInputs.blockLowerBound X)) = LambertDigits.Correlation.Interface.lam X / 4 := by
      rw [LambertDigits.PrimeInputs.blockLowerBound, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX]
      simp only [LambertDigits.Correlation.Interface.lam, LambertDigits.Collision.lambda]
      ring
    have hMlog : Real.log (Real.log (X ^ (2 : ℕ))) -
        Real.log (Real.log (LambertDigits.PrimeInputs.meanLowerBound X)) =
          LambertDigits.Correlation.Interface.lam X / 2 + Real.log 2 := by
      rw [LambertDigits.PrimeInputs.meanLowerBound, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hX).ne']
      simp only [LambertDigits.Correlation.Interface.lam, LambertDigits.Collision.lambda]
      ring
    rw [hBlog] at hBmass
    rw [hMlog] at hMmass
    have hBmassLower : LambertDigits.Correlation.Interface.lam X / 8 ≤
        LambertDigits.Arithmetic.Model.primeWindow (LambertDigits.PrimeInputs.blockLowerBound X) X := by
      have hh := (abs_le.mp hBmass).1
      linarith
    have hMmassLower : LambertDigits.Correlation.Interface.lam X / 8 ≤
        LambertDigits.Arithmetic.Model.primeWindow (LambertDigits.PrimeInputs.meanLowerBound X) (X ^ (2 : ℕ)) := by
      have hh := (abs_le.mp hMmass).1
      have hlogtwo : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      linarith
    intro q hq hqQ χ t ht
    have hinput := hblock X hXb q hq hqQ χ t ht
    by_cases hlong : χ ≠ 1 ∨ 10 * LambertDigits.Correlation.Interface.lam X ≤ |t|
    · have htwist := hinput.1 hlong
      rw [norm_primeTwistBlockSum] at htwist
      have hd := partialWindow_halfAway_lower hg χ t θ
        (LambertDigits.PrimeInputs.blockLowerBound X) X (X ^ (2 : ℕ)) P₀
        hδ hhalfgap hXX hblockprime
      change ‖LambertDigits.PrimeInputs.primeBlockSum χ t (LambertDigits.PrimeInputs.blockLowerBound X) X‖ ≤ C at htwist
      apply halfAway_sqrtLower_of_block hκone hlpos hBmassLower hlarge
      norm_num only [neg_div] at hd ⊢
      linarith
    · have hprincipal : χ = 1 := by
        by_contra hne
        exact hlong (Or.inl hne)
      have hheight : |t| < 10 * LambertDigits.Correlation.Interface.lam X :=
        lt_of_not_ge (fun hh => hlong (Or.inr hh))
      subst χ
      by_cases hlow : |t| ≤ (Real.log X) ^ (-1 / 2 : ℝ)
      · exact partialPrincipalSmallTwist_half hg hprime hgap hX hlpos hq hqQ hAQ
          hupper (hsmall P₀ hM) herr hlow
      · have htwist := hinput.2 rfl (le_of_lt (lt_of_not_ge hlow)) hheight
        rw [norm_primeTwistBlockSum] at htwist
        have hd := partialWindow_halfAway_lower hg (1 : DirichletCharacter ℂ q) t θ
          (LambertDigits.PrimeInputs.meanLowerBound X) (X ^ (2 : ℕ)) (X ^ (2 : ℕ)) P₀
          hδ hhalfgap le_rfl hmiddleprime
        change ‖LambertDigits.PrimeInputs.primeBlockSum (1 : DirichletCharacter ℂ q) t
          (LambertDigits.PrimeInputs.meanLowerBound X) (X ^ (2 : ℕ))‖ ≤ C at htwist
        apply halfAway_sqrtLower_of_block hκone hlpos hMmassLower hlarge
        norm_num only [neg_div] at hd ⊢
        linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hevent
  refine ⟨max (Real.exp (Real.exp 1)) X₀, le_max_left _ _, ?_⟩
  intro X hX
  exact hX₀ X ((le_max_right _ _).trans hX)

#check @halfAwayDistance
#print axioms halfAwayDistance

#check @partialWindow_halfAway_lower
#print axioms partialWindow_halfAway_lower
#check @halfAway_sqrtLower_of_block
#print axioms halfAway_sqrtLower_of_block
end LambertDigits.Correlation.Construction
