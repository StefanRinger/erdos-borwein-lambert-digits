/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.SmallPrincipal
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PrimeBlockInput
import LambertDigits.Correlation.Logarithmic.PrimeDistanceHalf

/-!
# The partial prime-distance input with the half-sized cutoff

Paper: `as:half-cutoff` (Lemma E.13).

The threshold is chosen before the active set, the multiplicative function,
the phase, the modulus, the character and the height. The two non-small
cases use the complete twist block and the active Mertens imbalance. The
small principal case uses the active mass and the half-sized phase cutoff.
-/

noncomputable section

open Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Correlation.Construction

/-- Paper: as:half-cutoff (Lemma E.13), the partial prime prescription in
the two-phase form consumed by finite block geometry. -/
theorem partialPrimeValues_twoPhase {P₀ : Set ℕ} {A X θ : ℝ} {g : ℕ → ℂ}
    (hprime : LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ) {p : ℕ}
    (hp : p.Prime) (hlo : LambertDigits.Correlation.Interface.lam X ^ A < (p : ℝ))
    (hhi : (p : ℝ) ≤ X ^ (2 : ℕ)) :
    g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1 := by
  rw [hprime p hp hlo hhi]
  by_cases hp₀ : p ∈ P₀
  · simp only [hp₀, ↓reduceIte]
  · simp [hp₀, LambertDigits.Correlation.Interface.ePhase]

/-- Paper: as:half-cutoff (Lemma E.13), any fixed positive imbalance
eventually dominates the required square-root distance. -/
theorem eventually_linearBias_dominates_sqrt {δ : ℝ} (hδ : 0 < δ) (κ E : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      (κ / 8) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
        δ * (LambertDigits.Correlation.Interface.lam X / 4) - E := by
  have hsqrt : Tendsto (fun X : ℝ => Real.sqrt (LambertDigits.Correlation.Interface.lam X)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp LambertDigits.PrimeInputs.lambda_tendsto
  filter_upwards [LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 0,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (8 * E / δ),
    hsqrt.eventually_ge_atTop (κ / δ)] with X hl hE hr
  change 0 ≤ LambertDigits.Correlation.Interface.lam X at hl
  change 8 * E / δ ≤ LambertDigits.Correlation.Interface.lam X at hE
  have hEr := (div_le_iff₀ hδ).mp hE
  have hr' := (div_le_iff₀ hδ).mp hr
  have hprod := mul_le_mul_of_nonneg_right hr' (Real.sqrt_nonneg (LambertDigits.Correlation.Interface.lam X))
  have hsquare : Real.sqrt (LambertDigits.Correlation.Interface.lam X) * δ * Real.sqrt (LambertDigits.Correlation.Interface.lam X) =
      δ * LambertDigits.Correlation.Interface.lam X := by
    calc
      _ = δ * (Real.sqrt (LambertDigits.Correlation.Interface.lam X)) ^ (2 : ℕ) := by ring
      _ = _ := by rw [Real.sq_sqrt hl]
  rw [hsquare] at hprod
  nlinarith

/-- Paper: as:half-cutoff (Lemma E.13), the partial prime-distance input
with the exact coefficient `κ / 8` and the half-sized frequency cutoff. -/
theorem partialPrimeDistance (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    (κ : ℝ) (hκ : 0 < κ) (_hκ_one : κ ≤ 1) (hhalf : κ ≠ 1 / 2) :
    LambertDigits.Correlation.Interface.PartialPrimeDistance κ := by
  obtain ⟨C, Xb, _hC, _hXb, hblock⟩ := hblocks
  intro A _hA B _hB
  obtain ⟨Y, _hY, hMertens⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 zero_lt_one
  have hbias : 0 < |1 - 2 * κ| := by
    apply abs_pos.mpr
    intro hzero
    apply hhalf
    linarith
  have hevent : ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ,
      LambertDigits.Correlation.Interface.MertensDensity P₀ κ B → ∀ (g : ℕ → ℂ) (θ : ℝ),
        LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g →
        LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ →
        LambertDigits.Correlation.Interface.DistanceAtLeast
          ((1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
        LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ))
          (Real.log X ^ (1 / 125 : ℝ)) ((κ / 8) * Real.sqrt (LambertDigits.Correlation.Interface.lam X)) := by
    filter_upwards [eventually_ge_atTop Xb, eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1,
      LambertDigits.PrimeInputs.eventually_lambda_rpow_le_modulus_bound A,
      LambertDigits.PrimeInputs.block_lower_bound_tendsto.eventually_ge_atTop (max 3 Y),
      LambertDigits.PrimeInputs.mean_lower_bound_tendsto.eventually_ge_atTop (max 3 Y),
      eventually_activeSmallWindow_lower hκ B,
      LambertDigits.Correlation.Logarithmic.eventually_small_phase_error_factor (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_linearBias_dominates_sqrt hbias κ (1 + 4 * B + C)]
      with X hXb hX hlog hl hAQ hBwindow hMwindow hsmall herr hlarge
    intro P₀ hM g θ hg hprime hgap
    change 1 ≤ LambertDigits.Correlation.Interface.lam X at hl
    change LambertDigits.Correlation.Interface.lam X ^ A ≤ LambertDigits.PrimeInputs.modulusBound X at hAQ
    have hXpos : 0 < X := zero_lt_one.trans hX
    have hlpos : 0 < LambertDigits.Correlation.Interface.lam X := zero_lt_one.trans_le hl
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
    have hBlower : 3 ≤ LambertDigits.PrimeInputs.blockLowerBound X :=
      (le_max_left 3 Y).trans hBwindow
    have hMlower : 3 ≤ LambertDigits.PrimeInputs.meanLowerBound X :=
      (le_max_left 3 Y).trans hMwindow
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
    intro q hq hqQ χ t ht
    have hinput := hblock X hXb q hq hqQ χ t ht
    by_cases hlong : χ ≠ 1 ∨ 10 * LambertDigits.Correlation.Interface.lam X ≤ |t|
    · have htwist := hinput.1 hlong
      rw [norm_primeTwistBlockSum] at htwist
      have hd := partialWindow_distance_mertens_lower hg χ t θ hM hBlower
        hBord hXX hblockprime hBmass htwist
      rw [hBlog] at hd
      exact hlarge.trans hd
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
        have hd := partialWindow_distance_mertens_lower hg
          (1 : DirichletCharacter ℂ q) t θ hM hMlower hMord le_rfl
          hmiddleprime hMmass htwist
        rw [hMlog] at hd
        have hlogtwo : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
        have hcompare : LambertDigits.Correlation.Interface.lam X / 4 ≤ LambertDigits.Correlation.Interface.lam X / 2 + Real.log 2 := by
          linarith
        have hscaled := mul_le_mul_of_nonneg_left hcompare (abs_nonneg (1 - 2 * κ))
        linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hevent
  refine ⟨max (Real.exp (Real.exp 1)) X₀, le_max_left _ _, ?_⟩
  intro X hX
  exact hX₀ X ((le_max_right _ _).trans hX)

#print axioms partialPrimeValues_twoPhase
#print axioms eventually_linearBias_dominates_sqrt
#print axioms partialPrimeDistance

end LambertDigits.Correlation.Construction
