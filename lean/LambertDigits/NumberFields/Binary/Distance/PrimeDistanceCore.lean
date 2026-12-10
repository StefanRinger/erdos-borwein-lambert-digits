import LambertDigits.NumberFields.Binary.Distance.PrimeWindows
import LambertDigits.NumberFields.Binary.Distance.Scales
import LambertDigits.NumberFields.Binary.Distance.Conditions
import LambertDigits.Correlation.Interface.PartiallyActive
import LambertDigits.Correlation.Natural.Definitions

/-! # The uniform multivalue prime distance

the actual finite class Mertens laws, the two
proved finite-polynomial inequalities and the existing closed prime
block estimates yield the square-root lower bound for all twists.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary.Distance
namespace PhaseBounds
variable {m k : ℕ} {d : ExponentPrimeData m} (b : PhaseBounds d k)

/-- An explicit positive coefficient common to all three twist ranges. -/
def distanceConstant : ℝ := min (b.normConstant ^ 2 / 256) (b.lossConstant / 32)

theorem distanceConstant_pos : 0 < b.distanceConstant := by
  unfold distanceConstant
  have hP := b.norm_pos
  have hF := b.loss_pos
  exact lt_min (by positivity) (by positivity)

/-- The uniform actual distance bound, before the final field specialization. -/
theorem distance_eventually_of_blocks (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    (hblockNorm : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (t U V : ℝ),
      ‖LambertDigits.Correlation.Interface.primeTwistBlockSum χ t U V‖ = ‖LambertDigits.PrimeInputs.primeBlockSum χ t U V‖)
    (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
      (∀ n : ℕ, ‖g n‖ ≤ 1) → d.PrimeValues A X g θ →
      LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) ((k : ℝ) * θ) →
      LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
        (b.distanceConstant * Real.sqrt (LambertDigits.Collision.lambda X)) := by
  have hPpos := b.norm_pos
  have hFpos := b.loss_pos
  obtain ⟨C, Xb, hC, _hXb, hblock⟩ := hblocks
  obtain ⟨E, R, Y, hE, hR, hY, hwin⟩ := d.exists_window_bounds
  filter_upwards [eventually_ge_atTop Xb, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (max 1 (8 * R)),
    LambertDigits.PrimeInputs.eventually_lambda_rpow_le_modulus_bound A,
    LambertDigits.PrimeInputs.modulus_bound_tendsto.eventually_ge_atTop Y,
    LambertDigits.PrimeInputs.block_lower_bound_tendsto.eventually_ge_atTop Y,
    LambertDigits.PrimeInputs.mean_lower_bound_tendsto.eventually_ge_atTop Y,
    eventually_small_log_length_lower,
    eventually_small_phase_error_scaled b.lossConstant b.loss_pos,
    eventually_quarter_gap_absorbs b.normConstant E C b.norm_pos,
    eventually_quarter_gap_le_one] with X hXb hX hlog hl hAQ hQY hBY hMY hslen herr habs hδ
  intro g θ hg hprime hgap
  let l : ℝ := LambertDigits.Collision.lambda X
  let δ : ℝ := l ^ (-1 / 4 : ℝ)
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
  have hlpos : 0 < l := zero_lt_one.trans_le hl1
  have hRl : R ≤ l / 8 := by
    have h := (le_max_right _ _).trans hl
    dsimp only [l]
    linarith
  have hδ0 : 0 ≤ δ := hδ.1
  have hδ1 : δ ≤ 1 := hδ.2
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hXX : X ≤ X ^ (2 : ℕ) := by nlinarith
  have hQB := LambertDigits.PrimeInputs.modulus_bound_le_block_lower_bound hX hlog
  have hQM := LambertDigits.PrimeInputs.modulus_bound_le_mean_lower_bound hX hlog
  have hBord : LambertDigits.PrimeInputs.blockLowerBound X ≤ X :=
    LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)
  have hMord : LambertDigits.PrimeInputs.meanLowerBound X ≤ X ^ (2 : ℕ) :=
    (LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)).trans hXX
  have hSord : LambertDigits.PrimeInputs.modulusBound X ≤ LambertDigits.PrimeInputs.smallUpperBound X :=
    LambertDigits.PrimeInputs.modulus_bound_le_small_upper_bound hX hlpos.le
  have hSup : LambertDigits.PrimeInputs.smallUpperBound X ≤ X ^ (2 : ℕ) :=
    (LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)).trans hXX
  have hident : δ ^ (2 : ℕ) * l = Real.sqrt l := LambertDigits.PrimeInputs.quarter_power_sq_mul hlpos
  intro q hq hqQ χ t ht
  rw [LambertDigits.Correlation.Natural.dist_q_eq_distance_square]
  have hlarge (a u : ℝ) (ha : Y ≤ a) (hau : a ≤ u)
      (hcut : l ^ A ≤ a) (hu : u ≤ X ^ (2 : ℕ))
      (hlen : l / 4 ≤ Real.log (Real.log u) - Real.log (Real.log a))
      (htwist : ‖LambertDigits.PrimeInputs.primeBlockSum χ t a u‖ ≤ C) :
      b.distanceConstant * Real.sqrt l ≤ LambertDigits.PrimeInputs.distanceSquare g χ t (X ^ (2 : ℕ)) := by
    let L : ℝ := Real.log (Real.log u) - Real.log (Real.log a)
    have hRL : R ≤ L := hRl.trans ((by linarith : l / 8 ≤ l / 4).trans hlen)
    have hL : 0 < L := zero_lt_one.trans_le (hR.trans hRL)
    obtain ⟨hclass, hmass, herror⟩ := hwin a u ha hau hRL
    obtain ⟨hEa, hCa⟩ := habs L hlen
    have hphase := b.norm_lower δ θ hδ0 hδ1 hgap
    have hd := d.prime_window_distance_lower hg χ t θ a u (X ^ (2 : ℕ))
      b.normConstant δ L E C b.norm_pos hδ0 hL hE hC.le hu
      (fun p hp hlo hup => hprime p hp (hcut.trans_lt hlo) (hup.trans hu))
      hmass hphase (herror θ) hEa hCa htwist
    have hc : b.distanceConstant ≤ b.normConstant ^ 2 / 256 := min_le_left _ _
    calc
      b.distanceConstant * Real.sqrt l ≤ (b.normConstant ^ 2 / 256) * Real.sqrt l :=
        mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
      _ = (b.normConstant ^ 2 / 64) * δ ^ 2 * (l / 4) := by rw [← hident]; ring
      _ ≤ (b.normConstant ^ 2 / 64) * δ ^ 2 * L :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ ≤ _ := hd
  have hinput := hblock X hXb q hq hqQ χ t ht
  by_cases hlong : χ ≠ 1 ∨ 10 * LambertDigits.Collision.lambda X ≤ |t|
  · have htwist := hinput.1 hlong
    rw [hblockNorm] at htwist
    apply hlarge (LambertDigits.PrimeInputs.blockLowerBound X) X hBY hBord (hAQ.trans hQB) hXX
    · rw [long_log_length hX]
    · exact htwist
  · have hprincipal : χ = 1 := by
      by_contra hn
      exact hlong (Or.inl hn)
    have hheight : |t| < 10 * LambertDigits.Collision.lambda X :=
      lt_of_not_ge (fun hh => hlong (Or.inr hh))
    subst χ
    by_cases hsmall : |t| ≤ (Real.log X) ^ (-1 / 2 : ℝ)
    · let L : ℝ := Real.log (Real.log (LambertDigits.PrimeInputs.smallUpperBound X)) -
        Real.log (Real.log (LambertDigits.PrimeInputs.modulusBound X))
      have hRL : R ≤ L := hRl.trans hslen
      have hL : 0 < L := zero_lt_one.trans_le (hR.trans hRL)
      obtain ⟨hclass, hmass, herror⟩ :=
        hwin (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X) hQY hSord hRL
      have hphase := b.loss_lower δ θ hδ0 hgap
      have heps : 0 ≤ (Real.log X) ^ (-1 / 4 : ℝ) :=
        Real.rpow_nonneg (zero_le_one.trans hlog) _
      have hd := d.principal_window_distance_lower hg hq t θ
        (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X) (X ^ (2 : ℕ))
        b.lossConstant δ L ((Real.log X) ^ (-1 / 4 : ℝ)) hL.le heps hSup hqQ
        (fun p hp hlo hup => hprime p hp (hAQ.trans_lt hlo) (hup.trans hSup))
        (fun p hp _ hup => LambertDigits.PrimeInputs.small_height_phase_bound hX hp hsmall hup)
        hmass hclass hphase herr
      have hc : b.distanceConstant ≤ b.lossConstant / 32 := min_le_right _ _
      calc
        b.distanceConstant * Real.sqrt l ≤ (b.lossConstant / 32) * Real.sqrt l :=
          mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
        _ = (b.lossConstant / 4) * δ ^ 2 * (l / 8) := by rw [← hident]; ring
        _ ≤ (b.lossConstant / 4) * δ ^ 2 * L :=
          mul_le_mul_of_nonneg_left hslen (by positivity)
        _ ≤ _ := hd
    · have htwist := hinput.2 rfl (le_of_lt (lt_of_not_ge hsmall)) hheight
      rw [hblockNorm] at htwist
      apply hlarge (LambertDigits.PrimeInputs.meanLowerBound X) (X ^ (2 : ℕ)) hMY hMord
        (hAQ.trans hQM) le_rfl
      · rw [medium_log_length hX]
        have hlogtwo : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
        dsimp only [l] at hlpos ⊢
        linarith
      · exact htwist

end PhaseBounds
end LambertDigits.NumberFields.Binary.Distance
