import LambertDigits.NumberFields.Binary.Distance.HalfSquareWindow
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCutoff

/-! # The complete doubled-height branch near the half frequency

Overflow of the doubled height
is handled at outer parameter X²; the selected long block still ends
at the original prescribed prime endpoint X².
-/
noncomputable section
open Filter LambertDigits.Correlation.Construction LambertDigits.Correlation.Interface
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Binary.Distance

/-- Absorbing the quadratic phase error gives exactly lambda/40.
-/
theorem half_square_absorb (M : ℕ) {l m D C : ℝ} (hl : 0 < l)
    (hmlo : l/4-1 ≤ m) (hmhi : m ≤ l)
    (hlarge : 16 * Real.pi ^ (2 : ℕ) * (M : ℝ) ^ 2 * Real.sqrt l ≤ l/20-(C+1))
    (hd : m-C ≤ 8*D + 16 * Real.pi ^ (2 : ℕ) * (M : ℝ) ^ 2 * (l ^ (-(1/4 : ℝ))) ^ (2 : ℕ) * m) :
    l/40 ≤ D := by
  have hprod := mul_le_mul_of_nonneg_left hmhi
    (show 0 ≤ 16 * Real.pi ^ (2 : ℕ) * (M : ℝ) ^ 2 * (l ^ (-(1/4 : ℝ))) ^ (2 : ℕ) by positivity)
  have heq : 16 * Real.pi ^ (2 : ℕ) * (M : ℝ) ^ 2 * (l ^ (-(1/4 : ℝ))) ^ (2 : ℕ) * l =
      16 * Real.pi ^ (2 : ℕ) * (M : ℝ) ^ 2 * Real.sqrt l := by
    rw [mul_assoc, show (l ^ (-(1/4 : ℝ))) ^ (2 : ℕ) * l = Real.sqrt l by
      simpa only [neg_div] using LambertDigits.PrimeInputs.quarter_power_sq_mul hl]
  rw [heq] at hprod
  linarith

/-- The nonreal or non-tiny doubled twist has a linear distance saving.
All thresholds precede the multiplicative function, phase and character. -/
theorem half_near_large_twists {M : ℕ} (d : ExponentPrimeData M) (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
      (∀ n : ℕ, ‖g n‖ ≤ 1) → d.PrimeValues A X g θ →
      PhaseDistanceAtMost (lam X ^ (-(1/4 : ℝ))) (θ - 1/2) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ (1/125 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ (2 : ℕ) →
      (χ ^ (2 : ℕ) ≠ 1 ∨ Real.log X ^ (-1/2 : ℝ) ≤ |2*t|) →
        lam X / 40 ≤ LambertDigits.PrimeInputs.distanceSquare g χ t (X ^ (2 : ℕ)) := by
  obtain ⟨C, Xb, hC, hXb, hblock⟩ := LambertDigits.Correlation.Construction.primeBlockInput
  obtain ⟨Y, hY, hMertens⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 zero_lt_one
  have hpow : Tendsto (fun X : ℝ => X ^ (2 : ℕ)) atTop atTop :=
    tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  have hlarge := eventually_linearBias_dominates_sqrt
    (by norm_num : (0 : ℝ) < 1/5) (128 * Real.pi ^ (2 : ℕ) * (M : ℝ) ^ 2) (C+1)
  filter_upwards [eventually_ge_atTop Xb, eventually_ge_atTop (20 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 8,
    LambertDigits.PrimeInputs.eventually_lambda_rpow_le_modulus_bound A,
    LambertDigits.PrimeInputs.block_lower_bound_tendsto.eventually_ge_atTop Y,
    LambertDigits.PrimeInputs.mean_lower_bound_tendsto.eventually_ge_atTop Y,
    (LambertDigits.PrimeInputs.block_lower_bound_tendsto.comp hpow).eventually_ge_atTop Y,
    hlarge]
    with X hXbX hX20 hlog hl hAQ hBwindow hMwindow hBigwindow herr
  intro g θ hg hprime hnear q hq hqQ χ t ht hD1
  dsimp only [Function.comp_apply] at hBigwindow
  have hX : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hlpos : 0 < lam X := by change 8 ≤ lam X at hl; linarith
  have hXX : X ≤ X ^ (2 : ℕ) := by nlinarith
  have hX2 : 1 < X ^ (2 : ℕ) := by nlinarith
  have hlog2 : 1 ≤ Real.log (X ^ (2 : ℕ)) := by rw [Real.log_pow]; norm_num; linarith
  have hl2 : lam (X ^ (2 : ℕ)) = lam X + Real.log 2 := by
    unfold lam
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hX).ne']
    ring
  have hlogtwo0 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogtwo1 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hQQ : LambertDigits.PrimeInputs.modulusBound X ≤ LambertDigits.PrimeInputs.modulusBound (X ^ (2 : ℕ)) := by
    exact Real.rpow_le_rpow (Real.log_pos hX).le
      (Real.log_le_log hXpos hXX) (by norm_num)
  have hQB := LambertDigits.PrimeInputs.modulus_bound_le_block_lower_bound hX hlog
  have hQM := LambertDigits.PrimeInputs.modulus_bound_le_mean_lower_bound hX hlog
  have hQBig := LambertDigits.PrimeInputs.modulus_bound_le_block_lower_bound hX2 hlog2
  have hBord : LambertDigits.PrimeInputs.blockLowerBound X ≤ X :=
    LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)
  have hMord : LambertDigits.PrimeInputs.meanLowerBound X ≤ X ^ (2 : ℕ) :=
    (LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)).trans hXX
  have hBigord : LambertDigits.PrimeInputs.blockLowerBound (X ^ (2 : ℕ)) ≤ X ^ (2 : ℕ) :=
    LambertDigits.PrimeInputs.exp_log_rpow_le_self (by positivity) hlog2 (by norm_num)
  have hBmass := hMertens _ _ hBwindow hBord
  have hMmass := hMertens _ _ hMwindow hMord
  have hBigmass := hMertens _ _ hBigwindow hBigord
  have hBlog : Real.log (Real.log X) -
      Real.log (Real.log (LambertDigits.PrimeInputs.blockLowerBound X)) = lam X / 4 := by
    rw [LambertDigits.PrimeInputs.blockLowerBound, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX]
    simp only [lam, LambertDigits.Collision.lambda]
    ring
  have hMlog : Real.log (Real.log (X ^ (2 : ℕ))) -
      Real.log (Real.log (LambertDigits.PrimeInputs.meanLowerBound X)) = lam X/2 + Real.log 2 := by
    rw [LambertDigits.PrimeInputs.meanLowerBound, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX]
    change lam (X ^ (2 : ℕ)) - (1/2 : ℝ) * lam X = _
    rw [hl2]
    ring
  have hBiglog : Real.log (Real.log (X ^ (2 : ℕ))) -
      Real.log (Real.log (LambertDigits.PrimeInputs.blockLowerBound (X ^ (2 : ℕ)))) =
        (lam X + Real.log 2)/4 := by
    rw [LambertDigits.PrimeInputs.blockLowerBound, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX2]
    change lam (X ^ (2 : ℕ)) - (3/4 : ℝ) * lam (X ^ (2 : ℕ)) = _
    rw [hl2]
    ring
  rw [hBlog] at hBmass
  rw [hMlog] at hMmass
  rw [hBiglog] at hBigmass
  have herr' : 16 * Real.pi ^ (2 : ℕ) * (M : ℝ) ^ 2 * Real.sqrt (lam X) ≤ lam X/20-(C+1) := by
    convert herr using 1 <;> ring
  have hget (U V : ℝ) (hQU : LambertDigits.PrimeInputs.modulusBound X ≤ U) (hVR : V ≤ X ^ (2 : ℕ))
      (hlo : lam X/4-1 ≤ LambertDigits.Arithmetic.Model.primeWindow U V)
      (hhi : LambertDigits.Arithmetic.Model.primeWindow U V ≤ lam X)
      (hTW : ‖LambertDigits.PrimeInputs.primeBlockSum (χ ^ (2 : ℕ)) (2*t) U V‖ ≤ C) :
      lam X/40 ≤ LambertDigits.PrimeInputs.distanceSquare g χ t (X ^ (2 : ℕ)) := by
    have hd := half_square_window_lower d hg χ t θ (lam X ^ (-(1/4 : ℝ))) U V
      (X ^ (2 : ℕ)) hq (hqQ.trans hQU) hVR hnear (fun p hp hpU hpV =>
        hprime p hp ((hAQ.trans hQU).trans_lt hpU) (hpV.trans hVR))
    exact half_square_absorb M hlpos hlo hhi herr' (by linarith)
  by_cases hbase : |2*t| ≤ X ^ (2 : ℕ)
  · have hinput := hblock X hXbX q hq hqQ (χ ^ (2 : ℕ)) (2*t) hbase
    by_cases hlong : χ ^ (2 : ℕ) ≠ 1 ∨ 10 * lam X ≤ |2*t|
    · have hTW := hinput.1 hlong
      rw [norm_primeTwistBlockSum] at hTW
      apply hget (LambertDigits.PrimeInputs.blockLowerBound X) X hQB hXX
      · linarith [(abs_le.mp hBmass).1]
      · change 8 ≤ lam X at hl
        linarith [(abs_le.mp hBmass).2]
      · exact hTW
    · have hsquare : χ ^ (2 : ℕ) = 1 := by
        by_contra hn
        exact hlong (Or.inl hn)
      have hshort : |2*t| < 10 * lam X := lt_of_not_ge (fun hh => hlong (Or.inr hh))
      have hnotSmall : Real.log X ^ (-1/2 : ℝ) ≤ |2*t| := by
        rcases hD1 with hne | hh
        · exact False.elim (hne hsquare)
        · exact hh
      have hTW := hinput.2 hsquare hnotSmall hshort
      rw [norm_primeTwistBlockSum] at hTW
      apply hget (LambertDigits.PrimeInputs.meanLowerBound X) (X ^ (2 : ℕ)) hQM le_rfl
      · change 8 ≤ lam X at hl
        linarith [(abs_le.mp hMmass).1]
      · change 8 ≤ lam X at hl
        linarith [(abs_le.mp hMmass).2]
      · exact hTW
  · have ht2 : |2*t| ≤ (X ^ (2 : ℕ)) ^ (2 : ℕ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (X ^ (2 : ℕ) - 1)]
    have hLamX : lam X ≤ X :=
      (Real.log_le_self (Real.log_pos hX).le).trans (Real.log_le_self hXpos.le)
    have hbigheight : 10 * lam (X ^ (2 : ℕ)) ≤ |2*t| := by
      rw [hl2]
      have hh : X ^ (2 : ℕ) < |2*t| := lt_of_not_ge hbase
      nlinarith
    have hTW := (hblock (X ^ (2 : ℕ)) (hXbX.trans hXX) q hq (hqQ.trans hQQ)
      (χ ^ (2 : ℕ)) (2*t) ht2).1 (Or.inr hbigheight)
    rw [norm_primeTwistBlockSum] at hTW
    apply hget (LambertDigits.PrimeInputs.blockLowerBound (X ^ (2 : ℕ))) (X ^ (2 : ℕ))
      (hQQ.trans hQBig) le_rfl
    · linarith [(abs_le.mp hBigmass).1]
    · change 8 ≤ lam X at hl
      linarith [(abs_le.mp hBigmass).2]
    · exact hTW

#print axioms half_near_large_twists
end LambertDigits.NumberFields.Binary.Distance
