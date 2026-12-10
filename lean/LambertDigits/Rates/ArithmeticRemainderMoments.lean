import LambertDigits.Rates.ArithmeticVarianceBoundary
import LambertDigits.Rates.ArithmeticVarianceCenter
import LambertDigits.Normality.Divergence.Exponential.OutsideWindow
import LambertDigits.Rates.ErdosNumerics

/-! Literal optimized common-remainder moments and their quantitative entropy budgets. -/
namespace LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential APMoments
open scoped Classical Topology
noncomputable section
variable {a : ℕ} (d : MStarDataDiv a)

theorem repeatedMoment_tendsto_zero_optimized :
    Tendsto (fun Y => repeatedMomentBound (N d Y) (Q d Y) (D d Y) (3*N d Y)) atTop (𝓝 0) := by
  have hD : Tendsto (fun Y => (D d Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (D_tendsto d)
  have hh := (tendsto_inv_atTop_zero.comp hD).const_mul 2
  simp only [mul_zero, Function.comp_def] at hh
  apply squeeze_zero' (Eventually.of_forall fun Y => by unfold repeatedMomentBound; positivity)
    (by simpa only [div_eq_mul_inv] using repeatedMoment_le_two_div_eventually d) hh

theorem repeatedBoundary_tendsto_zero : Tendsto (repeatedBoundary d) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun Y => by unfold repeatedBoundary; positivity) _
    (repeatedMoment_tendsto_zero_optimized d)
  exact Eventually.of_forall fun Y => by
    change repeatedBoundary d Y ≤ 1/(D d Y:ℝ)+repeatedBoundary d Y
    exact le_add_of_nonneg_left (by positivity)

theorem smallResidualMoment_le_two_eventually :
    ∀ᶠ Y in atTop, smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y) ≤ 2 := by
  filter_upwards [(repeatedBoundary_tendsto_zero d).eventually_le_const (by norm_num : (0:ℝ)<1),
    (N_tendsto d).eventually_ge_atTop 1] with Y hb hn
  have hs : (1:ℝ)≤Nat.sqrt (3*N d Y) := by
    have hn' : 1≤N d Y := by exact_mod_cast hn
    exact_mod_cast (show 1≤Nat.sqrt (3*N d Y) by
      apply Nat.le_sqrt.mpr; omega)
  have hnum := mul_le_mul_of_nonneg_right hs
    (show 0≤4*(Q d Y:ℝ)*(Nat.log 2 (3*N d Y):ℝ) by positivity)
  have hdiv := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg (N d Y): (0:ℝ)≤N d Y)
  unfold smallResidualMomentBound
  unfold repeatedBoundary at hb
  ring_nf at hdiv hb ⊢
  linarith

theorem outsideMoment_sharp_eventually :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y in atTop,
      outsideMomentBound (D d Y) (w d Y) (z d Y) (N d Y) (Q d Y) (3*N d Y)+1 ≤
        5*nu d Y+C := by
  obtain ⟨C,hC,hlo⟩ := lower_prime_window_sharp_eventually d
  refine ⟨C+5, by linarith, ?_⟩
  filter_upwards [hlo,full_upper_window_le_eventually d,
    (repeatedBoundary_tendsto_zero d).eventually_le_const (by norm_num : (0:ℝ)<1),
    (N_tendsto d).eventually_ge_atTop 1] with Y hlo hhi hb hn
  have hn' : 1≤N d Y := by exact_mod_cast hn
  have hl : (1:ℝ)≤Nat.log 2 (3*N d Y) := by
    exact_mod_cast Nat.log_pos (by decide : 1<2) (by omega : 2≤3*N d Y)
  have hsmall : 4*(Q d Y:ℝ)*(Nat.sqrt (3*N d Y):ℝ)/N d Y ≤ repeatedBoundary d Y := by
    unfold repeatedBoundary
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hl
      (show 0≤4*(Q d Y:ℝ)*(Nat.sqrt (3*N d Y):ℝ) by positivity)
    simpa only [mul_one] using hh
  have hupper := OutsideWindow.primeReciprocalSum_floor_le_primeWindow (z d Y) (3*N d Y)
  unfold outsideMomentBound
  linarith

theorem largeRecordEntropy_sharp_eventually :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y in atTop,
      largeRecordEntropyBudget d (N d Y) (Q d Y) (D d Y) (3*N d Y) (w d Y) (z d Y) ≤
        log (5*nu d Y+C)+2 := by
  obtain ⟨C,hC,hout⟩ := outsideMoment_sharp_eventually d
  refine ⟨C,hC,?_⟩
  have he := (natMeanEntropyBound_tendsto_zero (repeatedMoment_tendsto_zero_optimized d)).add
    ((repeatedMoment_tendsto_zero_optimized d).mul_const (log (8*d.majorantBase^2:ℕ)))
  simp only [zero_mul,zero_add] at he
  filter_upwards [hout,he.eventually_le_const (by norm_num : (0:ℝ)<1)] with Y ho he
  have hp := outsideMomentBound_pos (D d Y) (w d Y) (z d Y) (N d Y) (Q d Y) (3*N d Y)
  have hh := log_le_log (by linarith : 0<outsideMomentBound (D d Y) (w d Y) (z d Y)
    (N d Y) (Q d Y) (3*N d Y)+1) ho
  unfold largeRecordEntropyBudget
  linarith

theorem smallResidualEntropy_le_three_eventually :
    ∀ᶠ Y in atTop,
      natMeanEntropyBound (smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y)) ≤ 3 := by
  filter_upwards [smallResidualMoment_le_two_eventually d] with Y hy
  have hp := smallResidualMomentBound_pos (N d Y) (Q d Y) (3*N d Y)
  have h := natMeanEntropyBound_le_log_add_one hp
  have hl := log_le_log (by linarith : 0<smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y)+1)
    (by linarith : smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y)+1≤3)
  linarith [LambertDigits.Rates.erdos_log_three_upper]

end
end LambertDigits.Rates.Arithmetic
