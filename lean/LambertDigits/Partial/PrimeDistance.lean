import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCutoff
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfDensityBounds

/-! # The two explicit prime-distance constants

The full-cutoff proof uses the three-case argument with the
arbitrary-prefactor small-principal estimate at `ρ = 1`.
-/

noncomputable section
open Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Partial
open LambertDigits.Correlation.Construction

/-- Paper: prop:partial-import (Proposition C.1), the original cutoff and κ/2. -/
def FullCutoffPrimeDistance (κ : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
    ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ,
        LambertDigits.Correlation.Interface.MertensDensity P₀ κ B → ∀ (g : ℕ → ℂ) (θ : ℝ),
          LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g →
          LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ →
          LambertDigits.Correlation.Interface.DistanceAtLeast (LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
          LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ))
            (Real.log X ^ (1 / 125 : ℝ)) ((κ / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X))

/-- Paper: prop:partial-import (Proposition C.1), full cutoff with the literal κ/2 constant. -/
theorem partialPrimeDistanceFullCutoff (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    (κ : ℝ) (hκ : 0 < κ) (_hκ_one : κ ≤ 1) (hhalf : κ ≠ 1 / 2) :
    FullCutoffPrimeDistance κ := by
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
          (LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
        LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ))
          (Real.log X ^ (1 / 125 : ℝ)) ((κ / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X)) := by
    filter_upwards [eventually_ge_atTop Xb, eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1,
      LambertDigits.PrimeInputs.eventually_lambda_rpow_le_modulus_bound A,
      LambertDigits.PrimeInputs.block_lower_bound_tendsto.eventually_ge_atTop (max 3 Y),
      LambertDigits.PrimeInputs.mean_lower_bound_tendsto.eventually_ge_atTop (max 3 Y),
      eventually_activeSmallWindow_lower hκ B,
      LambertDigits.Correlation.Logarithmic.eventually_small_phase_error_factor (by norm_num : (0 : ℝ) < 1),
      eventually_linearBias_dominates_sqrt hbias (4 * κ) (1 + 4 * B + C)]
      with X hXb hX hlog hl hAQ hBwindow hMwindow hsmall herr hlarge
    have hlargeFull : (κ / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
        |1 - 2 * κ| * (LambertDigits.Correlation.Interface.lam X / 4) - (1 + 4 * B + C) := by
      convert hlarge using 1 <;> ring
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
      exact hlargeFull.trans hd
    · have hprincipal : χ = 1 := by
        by_contra hne
        exact hlong (Or.inl hne)
      have hheight : |t| < 10 * LambertDigits.Correlation.Interface.lam X :=
        lt_of_not_ge (fun hh => hlong (Or.inr hh))
      subst χ
      by_cases hlow : |t| ≤ (Real.log X) ^ (-1 / 2 : ℝ)
      · simpa only [one_mul, one_pow, mul_one] using
          (partialPrincipalSmallTwist_lower (ρ := 1) (by norm_num) hg hprime
            (by simpa only [one_mul] using hgap) hX hlpos hq hqQ hAQ
            hupper (hsmall P₀ hM) herr hlow)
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

/-- Paper: prop:partial-import (Proposition C.1), the literal κ/8 bound at the half cutoff. -/
theorem partialPrimeDistanceHalfCutoff (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    (κ : ℝ) (hκ : 0 < κ) (hκ_one : κ ≤ 1) (hhalf : κ ≠ 1 / 2) :
    LambertDigits.Correlation.Interface.PartialPrimeDistance κ :=
  LambertDigits.Correlation.Construction.partialPrimeDistance hblocks κ hκ hκ_one hhalf

/-- Paper: prop:partial-import (Proposition C.1), both literal constants
with one common threshold before the active set and the function. -/
theorem partialPrimeDistanceBothCutoffs (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    (κ : ℝ) (hκ : 0 < κ) (hκone : κ ≤ 1) (hhalf : κ ≠ 1 / 2) :
    ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ,
          LambertDigits.Correlation.Interface.MertensDensity P₀ κ B → ∀ (g : ℕ → ℂ) (θ : ℝ),
            LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g →
            LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ →
            (LambertDigits.Correlation.Interface.DistanceAtLeast (LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ))
                (Real.log X ^ (1 / 125 : ℝ)) ((κ / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X))) ∧
            (LambertDigits.Correlation.Interface.DistanceAtLeast ((1 / 2 : ℝ) *
                LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ))
                (Real.log X ^ (1 / 125 : ℝ)) ((κ / 8) * Real.sqrt (LambertDigits.Correlation.Interface.lam X))) := by
  intro A hA B hB
  obtain ⟨Xf,hXf,hf⟩ := partialPrimeDistanceFullCutoff hblocks κ hκ hκone hhalf A hA B hB
  obtain ⟨Xh,hXh,hh⟩ := partialPrimeDistanceHalfCutoff hblocks κ hκ hκone hhalf A hA B hB
  refine ⟨max Xf Xh, hXf.trans (le_max_left _ _), ?_⟩
  intro X hX P₀ hM g θ hg hprime
  exact ⟨hf X ((le_max_left _ _).trans hX) P₀ hM g θ hg hprime,
    hh X ((le_max_right _ _).trans hX) P₀ hM g θ hg hprime⟩

/-- Paper: prop:partial-import (Proposition C.1), conversion to the literal
pretentious-distance infimum, with a nonempty family of twists. -/
theorem distanceInfimumLower {g : ℕ → ℂ} {X M : ℝ}
    (hX : Real.exp (Real.exp 1) ≤ X)
    (h : LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ))
      (Real.log X ^ (1 / 125 : ℝ)) M) :
    M ≤ LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ)) := by
  have hlog : 1 ≤ Real.log X := by
    have he : Real.exp 1 ≤ Real.log X := by
      simpa only [Real.log_exp] using
        Real.log_le_log (Real.exp_pos (Real.exp 1)) hX
    exact (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans he
  have hQ : 1 ≤ Real.log X ^ (1 / 125 : ℝ) :=
    Real.one_le_rpow hlog (by norm_num)
  apply LambertDigits.PrimeInputs.le_M (sq_nonneg X) hQ
  intro q hq hqQ χ t ht
  rw [← LambertDigits.Correlation.Natural.dist_q_eq_distance_square]
  exact h q hq hqQ χ t ht

/-- Paper: prop:partial-import (Proposition C.1), both displayed constants
for the literal infimum M, uniformly in all prescribed data. -/
theorem partialPrimeDistanceInfimum (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    (κ : ℝ) (hκ : 0 < κ) (hκone : κ ≤ 1) (hhalf : κ ≠ 1 / 2) :
    ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ,
          LambertDigits.Correlation.Interface.MertensDensity P₀ κ B → ∀ (g : ℕ → ℂ) (θ : ℝ),
            LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g →
            LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ →
            (LambertDigits.Correlation.Interface.DistanceAtLeast (LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              (κ / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
                LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))) ∧
            (LambertDigits.Correlation.Interface.DistanceAtLeast ((1 / 2 : ℝ) *
                LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              (κ / 8) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
                LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))) := by
  intro A hA B hB
  obtain ⟨X₀,hX₀,hbound⟩ :=
    partialPrimeDistanceBothCutoffs hblocks κ hκ hκone hhalf A hA B hB
  refine ⟨X₀,hX₀,?_⟩
  intro X hXX P₀ hM g θ hg hprime
  have hb := hbound X hXX P₀ hM g θ hg hprime
  exact ⟨fun hgap => distanceInfimumLower (hX₀.trans hXX) (hb.1 hgap),
    fun hgap => distanceInfimumLower (hX₀.trans hXX) (hb.2 hgap)⟩

/-- Paper: prop:partial-import (Proposition C.1), the literal statement
without a separate upper-density hypothesis: Mertens density forces κ≤1. -/
theorem partialPrimeDistanceInfimumPositiveDensity (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    (κ : ℝ) (hκ : 0 < κ) (hhalf : κ ≠ 1 / 2) :
    ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ,
          LambertDigits.Correlation.Interface.MertensDensity P₀ κ B → ∀ (g : ℕ → ℂ) (θ : ℝ),
            LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g →
            LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ →
            (LambertDigits.Correlation.Interface.DistanceAtLeast (LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              (κ / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
                LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))) ∧
            (LambertDigits.Correlation.Interface.DistanceAtLeast ((1 / 2 : ℝ) *
                LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              (κ / 8) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
                LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))) := by
  by_cases hκone : κ ≤ 1
  · exact partialPrimeDistanceInfimum hblocks κ hκ hκone hhalf
  · intro A hA B hB
    refine ⟨Real.exp (Real.exp 1), le_rfl, ?_⟩
    intro X hXX P₀ hM
    exact (hκone (LambertDigits.Correlation.Construction.mertensDensity_le_one hM)).elim

/-- Paper: prop:partial-import (Proposition C.1), the uniform correlation
family with no separately assumed upper bound on the positive density. -/
theorem partialImportUniformPositiveDensity (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform) :
    ∃ C : ℝ, 0 < C ∧
      ∀ κ : ℝ, 0 < κ → κ ≠ (1 / 2 : ℝ) → LambertDigits.Correlation.Interface.PartialCorrelationBound C κ := by
  obtain ⟨C,hC,hsource⟩ := hAS
  refine ⟨C,hC,?_⟩
  intro κ hκ hhalf
  by_cases hκone : κ ≤ 1
  · exact hsource κ hκ hκone hhalf
  · refine ⟨1,by norm_num,?_⟩
    intro A hA B hB
    refine ⟨Real.exp (Real.exp 1),le_rfl,?_⟩
    intro X hXX P₀ hM
    exact (hκone (LambertDigits.Correlation.Construction.mertensDensity_le_one hM)).elim

end LambertDigits.Partial
