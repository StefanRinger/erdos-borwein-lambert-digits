/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIGeometry
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTInputsTheorem



namespace LambertDigits.Correlation.Construction

open Filter
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Topology

noncomputable section

/-- The global short-interval statement used here. The constants b,B₀
are chosen before A; A₀ is the previously fixed absolute parameter
from PropP. The first conjunct also supplies its free-scale condition. -/
def ShortIntervalInput : Prop :=
  ∀ A₀ : ℝ, 1000 ≤ A₀ →
    ∃ b B₀ : ℝ, 0 < b ∧ 1 ≤ B₀ ∧
      ∀ A : ℝ, 1 ≤ A → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
        (siScale b X) ^ A₀ ≤ Real.log X / 3 ∧
        ∀ (f : ℕ → ℂ) (ϑ : ℝ),
          LambertDigits.Correlation.Interface.UnitBoundedMultiplicative f →
          LambertDigits.Correlation.Interface.FullyActive A X f ϑ →
          LambertDigits.Correlation.Interface.DistanceAtLeast
            ((1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) ϑ →
          ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
          ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
            ShortIntervalCondition B₀ (siScale b X) x η f

theorem shortIntervalInput_of_mrt (hprim : LambertDigits.Correlation.Interface.PrimeDistanceInput) : ShortIntervalInput := by
  obtain ⟨c₁, hc₁, hprime⟩ := hprim (1 / 2) (by norm_num)
  obtain ⟨K, hK, hcut⟩ := squaredDistance_cutoff_loss_five
  obtain ⟨C, hC, hraw⟩ := originalShortIntervalSum_of_mrt mrtShortExponentialInput
  intro A₀ hA₀
  let b : ℝ := c₁ / 80
  let B₀ : ℝ := max 1 (6 * C)
  have hb : 0 < b := by dsimp [b]; positivity
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  refine ⟨b, B₀, hb, hB₀, ?_⟩
  intro A hA
  obtain ⟨Xprime, hXprime⟩ := hprime A hA
  have hL := tendsto_siScale hb
  have hdistlarge := (tendsto_sqrt_lam.const_mul_atTop hc₁).eventually
    (eventually_ge_atTop (2 * K))
  have hall : ∀ᶠ X : ℝ in atTop,
      Xprime ≤ X ∧ ShortIntervalRange X (siScale b X) ∧
      (siScale b X) ^ A₀ ≤ Real.log X / 3 ∧
      (∀ Z D : ℕ,
        (1 / 2 : ℝ) * Real.exp ((siScale b X) ^ (199 / 200 : ℝ)) ≤ D →
        (D : ℝ) ≤ Real.exp (2 * siScale b X) →
        Real.exp ((1 / 2 : ℝ) * (siScale b X) ^ (1000 : ℝ)) ≤ Z →
        mrtShortError Z D ≤ 2 * (siScale b X) ^ (-4 / 5 : ℝ)) ∧
      2 * K ≤ c₁ * Real.sqrt (LambertDigits.Correlation.Interface.lam X) := by
    filter_upwards [eventually_ge_atTop Xprime, shortIntervalRange_eventually hb,
      siScale_power_le_third_log b A₀,
      hL.eventually eventually_mrtShortError_cutoffs, hdistlarge]
      with X hXp hgeom hscale herr hdist
    exact ⟨hXp, hgeom, hscale, herr, hdist⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hall
  refine ⟨X₀, ?_⟩
  intro X hXX₀
  obtain ⟨hXp, hgeom, hscale, herrScale, hdistlarge⟩ := hX₀ X hXX₀
  refine ⟨hscale, ?_⟩
  intro f ϑ hf hactive haway x hxlo hxhi η hηlo hηhi
  intro D hDlo hDhi Y hYlo hYhi α
  obtain ⟨hY, hD, hDY, hZ, hZN, hNZpow, hZlarge, hQ⟩ :=
    hgeom.window hxlo hxhi hηhi hDlo hDhi hYlo hYhi
  have hfmult := unitBoundedMultiplicative_multiplicative hf
  have hfbounded := unitBoundedMultiplicative_oneBounded hf
  let M : ℝ := c₁ * Real.sqrt (LambertDigits.Correlation.Interface.lam X) - K
  have hM : 20 * Real.log (siScale b X) ≤ M := by
    rw [siScale, Real.log_exp]
    dsimp [M, b]
    have hsqrt := Real.sqrt_nonneg (LambertDigits.Correlation.Interface.lam X)
    have hprod := mul_nonneg hc₁.le hsqrt
    nlinarith
  have hMRTdist : MRTDistanceLowerBound f (⌊Y⌋₊ + 1) D M := by
    intro q hq hqcut χ t ht
    have htwist : OneBounded (characterTwist χ t) := by
      intro n _
      exact characterTwist_norm_le_one χ t n
    have hZNreal : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊X ^ (2 : ℕ)⌋₊ : ℝ) := by
      exact_mod_cast hZN
    have htX : |t| ≤ X ^ (2 : ℕ) :=
      ht.trans (hZNreal.trans (Nat.floor_le (sq_nonneg X)))
    have hqX : (q : ℝ) ≤ Real.log X ^ (1 / 125 : ℝ) := hqcut.trans hQ
    have horiginal := hXprime X hXp f ϑ hf hactive haway q (by omega) hqX χ t htX
    rw [distQ_eq_squaredDistance] at horiginal
    have htrunc := hcut f (characterTwist χ t) hfbounded htwist
      (⌊Y⌋₊ + 1) ⌊X ^ (2 : ℕ)⌋₊ hZ hZN hNZpow
    dsimp [M]
    linarith
  have hbound := hraw f hfmult hfbounded D Y M hD hDY hMRTdist α
  have hshortError : mrtShortError (⌊Y⌋₊ + 1) D ≤
      2 * (siScale b X) ^ (-4 / 5 : ℝ) := by
    apply herrScale (⌊Y⌋₊ + 1) D
    · simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hDlo
    · exact hDhi
    · exact hZlarge
  have htotalError : Real.exp (-M / 20) + mrtShortError (⌊Y⌋₊ + 1) D ≤
      3 * (siScale b X) ^ (-4 / 5 : ℝ) := by
    have he := si_distance_exponential hgeom.L_one hM
    linarith
  have hpow0 : 0 ≤ (siScale b X) ^ (-4 / 5 : ℝ) :=
    Real.rpow_nonneg (by linarith [hgeom.L_one]) _
  have hbound' := originalShortIntervalSum_of_mrt_error hC.le hY hbound htotalError
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hpow0)
  have hCB : 2 * C * 3 ≤ B₀ := by
    dsimp [B₀]
    linarith [le_max_right (1 : ℝ) (6 * C)]
  have hY0 : 0 ≤ Y := by linarith
  exact hbound'.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB hY0)
        (Nat.cast_nonneg D)) hpow0)

end
end LambertDigits.Correlation.Construction
