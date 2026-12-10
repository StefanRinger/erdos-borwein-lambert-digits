import LambertDigits.Profiles.Adaptive.SharpnessChosenSchedule
import LambertDigits.Profiles.Adaptive.SharpnessSourceComparison
import LambertDigits.Profiles.Adaptive.SharpnessDiagonalWeyl
import LambertDigits.Profiles.Adaptive.SharpnessConstructionGeometry

/-! # Actual nonnormality of the single chosen smooth profile -/

noncomputable section
open Real Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34). A single
vanishing stage error controls every base and both factor-counting functions.
-/
def sharpnessStageError (k : ℕ) : ℝ :=
  2 * Sharpness.midpointStageError k + (5+8*Real.pi)/((k : ℝ)+1)

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessStageErrorTendsto : Tendsto sharpnessStageError atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
    by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).comp
          (tendsto_add_atTop_nat 1)
  have h := (Sharpness.midpointStageErrorTendsto.const_mul 2).add
    (ht.const_div_atTop (5+8*Real.pi))
  change Tendsto (fun k => sharpnessStageError k) atTop (𝓝 0)
  simpa only [sharpnessStageError, mul_zero, zero_add] using h

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual
amplification is paid for by the first twice-as-long coefficient agreement.
-/
theorem sharpnessAmplifiedShortTail {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    (B : ℝ)^(k+1)/(B : ℝ)^(2*(k+1)) ≤ 1/((k : ℝ)+1) := by
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hp : ∀ k : ℕ, (k : ℝ)+1 ≤ (B : ℝ)^(k+1) := by
    intro k
    induction k with
    | zero => norm_num; linarith
    | succ k ih =>
      rw [Nat.cast_succ, show k+1+1=(k+1)+1 by omega, pow_succ]
      have hk : (0 : ℝ) ≤ k := by positivity
      nlinarith
  rw [show 2*(k+1)=(k+1)+(k+1) by omega, pow_add (B : ℝ) (k+1) (k+1), div_mul_eq_div_div,
    div_self (by positivity : (B : ℝ)^(k+1) ≠ 0)]
  exact one_div_le_one_div_of_le (by positivity) (hp k)

/-- Paper: rem:profile-window-sharpness (Remark F.34). Every true
chosen stage preserves its fixed reference gap up to one explicit vanishing
error. All source events, coefficients, tails and finite shifts are actual.
-/
theorem sharpnessChosenStageNormLower (lower : ℕ → ℕ) (k : ℕ) :
    sharpnessReferenceGap (sharpnessStageBaseLower k) (sharpnessStageCountValid k) -
      sharpnessStageError k ≤
      ‖(Window.sourceSample (sharpnessChosenSamples lower k)
        (by linarith [(sharpnessChosenGood lower k).scaleLarge])).complexMean
        (fun n => phaseChar ((sharpnessStageBase k : ℝ)^n *
          profileSeries (sharpnessStageBase k) (sharpnessStageCount k)
            (sharpnessCoefficients (sharpnessChosenIntegers lower) (sharpnessChosenRadii lower)
              (sharpnessChosenRadiusPositive lower))))‖ := by
  let B := sharpnessStageBase k
  let f := sharpnessStageCount k
  let Y := sharpnessChosenSamples lower k
  let A := sharpnessChosenIntegers lower
  let δ := sharpnessChosenRadii lower
  let E := Window.commonEvent B f 1 Y
  have hB : 2 ≤ B := sharpnessStageBaseLower k
  have hf : IsFactorCount f := sharpnessStageCountValid k
  have hg := sharpnessChosenGood lower k
  have hY : 10 ≤ Y := hg.scaleLarge
  have hY2 : 2 ≤ Y := by linarith
  let S := Window.sourceSample Y hY2
  have hd : ∀ n, 0 < δ n := sharpnessChosenRadiusPositive lower
  have hs : ∀ n, δ n < 1/2 := fun n => by linarith [sharpnessChosenRadiusSmall lower n]
  have hA : ∀ n, 1 ≤ A n := sharpnessChosenMassPositive lower
  have ha : (1 : ℤ) ≤ (B : ℤ)^(k+1) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
  have hsource : ∀ n ∈ S.s, E n → ∀ j, 1 ≤ j → j ≤ Window.length B Y →
      (sharpnessChosenStarts lower k : ℝ) ≤ 4*sqrt (f (n+j) : ℝ) ∧
        4*sqrt (f (n+j) : ℝ) < sharpnessChosenStarts lower (k+1) := by
    intro n _ hn j hj hjK
    let jj : LambertDigits.Arithmetic.Model.ModelImport.Offset (Window.offsets B Y) :=
      ⟨j, Finset.mem_Icc.mpr ⟨hj,hjK⟩⟩
    have hb := hg.sourceStage n hn jj
    exact ⟨hb.1, hb.2.trans (sharpnessChosenBandUpper lower k)⟩
  have hcomp := sharpnessStageComparison S E A δ hd hs hA
    (by norm_num : (0 : ℝ) ≤ 2) (sharpnessChosenMassUpper lower) ha
    (fun i hl hu => sharpnessChosenMassOnStage lower hl hu)
    (fun i hl hu => sharpnessChosenRadiusOnStage lower hl hu)
    hf hB hg.windowLong hsource
  simp only [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity : 0 ≤ (B : ℝ)^(k+1))]
    at hcomp
  have hψ : ∀ h, |(sharpnessCoefficients A δ hd h : ℝ)| ≤ 36*(2 : ℝ)^h := by
    have h := sharpnessCoefficientsExponentialBound A δ hd hs hA
      (by norm_num : (0 : ℝ) ≤ 2) (sharpnessChosenMassUpper lower)
    norm_num at h
    exact h
  have hψtail : S.mean (fun n => |Window.profileTail B f (sharpnessCoefficients A δ hd) n
      (Window.length B Y)|) ≤ 1/((k : ℝ)+1) :=
    (uniformProfileTailSampleBound hf (by norm_num : (0 : ℝ) ≤ 36) hψ hB hY).trans hg.constructedTail
  have hptail := mul_le_mul_of_nonneg_left
    (uniformProfileTailSampleBound hf sharpnessReferenceGrowthSpec.1.le
      sharpnessReferenceGrowthSpec.2 hB hY) (show 0 ≤ (B : ℝ)^(k+1) by positivity)
  have hptail' : (B : ℝ)^(k+1) * S.mean
      (fun n => |Window.profileTail B f sharpnessReference n (Window.length B Y)|) ≤
      1/((k : ℝ)+1) := by
    have hr := hg.referenceTail
    simp only [sharpnessStageAmplitude, Nat.cast_pow] at hr
    exact hptail.trans hr
  have hcenter : |(sharpnessStageCenter A (sharpnessChosenStarts lower k)
      ((B : ℤ)^(k+1)) : ℝ)|/(B : ℝ)^(Window.length B Y) ≤ 1/((k : ℝ)+1) := by
    dsimp only [A, B]
    rw [sharpnessChosenCenter]
    exact hg.centerTail
  have hgood := hg.goodLoss
  have hnear := sharpnessAmplifiedShortTail hB k
  have hphase (n : ℕ) : phaseChar (profileOrbit B f (sharpnessCoefficients A δ hd) n) =
      phaseChar ((B : ℝ)^n * profileSeries B f (sharpnessCoefficients A δ hd)) := by
    simpa only [Int.cast_one, one_mul] using
      profileOrbitPhaseOfGrowth hf (by norm_num : (0 : ℝ) ≤ 36) hψ hB 1 n
  simp_rw [hphase] at hcomp
  have hshift := sharpnessReferenceOrbitNormShiftLe hf hB hY2 (k+1)
  have hshift' :
      |‖S.complexMean (fun n => phaseChar ((B : ℝ)^(k+1)*profileOrbit B f sharpnessReference n))‖ -
        ‖S.complexMean (fun n => phaseChar ((B : ℝ)^n*profileSeries B f sharpnessReference))‖| ≤
        1/((k : ℝ)+1) := by
    have horbit := hg.orbitShift
    simp only [Nat.cast_add, Nat.cast_one] at hshift
    exact hshift.trans horbit
  have href := hg.referenceLower
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcompLo := (abs_le.mp hcomp).1
  have hshiftLo := (abs_le.mp hshift').1
  have htailSum := add_le_add (add_le_add (add_le_add hnear hψtail) hptail') hcenter
  have htailCost := mul_le_mul_of_nonneg_left htailSum
    (show 0 ≤ 2*Real.pi by positivity)
  have hgoodCost := mul_le_mul_of_nonneg_left hgood (by norm_num : (0 : ℝ) ≤ 2)
  change _ - sharpnessStageError k ≤
    ‖S.complexMean (fun n => phaseChar ((B : ℝ)^n*profileSeries B f (sharpnessCoefficients A δ hd)))‖
  unfold sharpnessStageError
  dsimp only [S, E, B, f, Y, A, δ] at hcompLo htailCost hgoodCost hshiftLo href ⊢
  ring_nf at hcompLo htailCost hgoodCost hshiftLo href ⊢
  linarith only [hcompLo, htailCost, hgoodCost, hshiftLo, href]

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessChosenStageNormLower
