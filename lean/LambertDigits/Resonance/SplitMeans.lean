import LambertDigits.Resonance.Profile
import LambertDigits.MultiValue.Model.WindowMass
import LambertDigits.Normality.Divergence.Exponential.ActiveParameters

/-! # Lower bounds on the two actual window means -/

noncomputable section
open Filter
open scoped Classical Topology

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open LambertDigits.Resonance.ZeroBlocks

theorem windowLoss_half_power {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, d.windowLoss Y ≤ d.activeMass Y ^ δ / 2 := by
  obtain ⟨C,_,herror⟩ := d.majorantModel.activeWindowMass_error_log
  have hlog := d.activeMass_tendsto_atTop.eventually
    ((isLittleO_log_rpow_atTop hδ).bound (by norm_num : (0 : ℝ) < 1 / 64))
  have hlarge := ((tendsto_rpow_atTop hδ).comp d.activeMass_tendsto_atTop).eventually_ge_atTop
    (4 * C)
  filter_upwards [herror, hlog, hlarge] with Y he hl hc
  change |d.activeWindowMass Y - d.activeMass Y| ≤ 16 * Real.log (d.activeMass Y) + C at he
  change 4 * C ≤ d.activeMass Y ^ δ at hc
  have hmass : 1 ≤ d.activeMass Y := le_trans (by norm_num) (d.activeMass_ge_two Y)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hmass),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hmass) δ)] at hl
  unfold MultiValueData.windowLoss
  linarith [(abs_le.mp he).1]

theorem split_compl {a : Fin 2 → ℕ} (d : MultiValueData a) :
    d.P₀ \ d.P 0 = d.P 1 := by
  ext p
  constructor
  · rintro ⟨⟨i,hi⟩,h⟩
    fin_cases i
    · exact (h hi).elim
    · exact hi
  · intro hp
    exact ⟨⟨1,hp⟩, fun h => absurd (d.class_unique h hp) (by decide)⟩

theorem splitMeans {a : Fin 2 → ℕ} (d : MultiValueData a)
    {δ : ℝ} (hδ : 0 < δ) (hm : SplitMass d.P₀ (d.P 0) δ) :
    ∀ᶠ Y : ℕ in atTop,
      (lambda d.majorantModel Y) ^ δ / 2 ≤
        min (d.classWindowMass (Y : ℝ) 0) (d.classWindowMass (Y : ℝ) 1) := by
  have h (b : Fin 2) := d.eventually_combined_classMass_le_window_add_loss {b}
  simp only [Finset.sum_singleton] at h
  unfold SplitMass at hm
  rw [split_compl d] at hm
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (p := fun Y => d.activeMass Y ^ δ / 2 ≤ min (d.classWindowMass Y 0) (d.classWindowMass Y 1))
  filter_upwards [hm, h 0, h 1, windowLoss_half_power d hδ] with Y hY h0 h1 hL
  change d.activeMass Y ^ δ ≤ d.classMass 0 Y ∧ d.activeMass Y ^ δ ≤ d.classMass 1 Y at hY
  exact le_min (by linarith [hY.1]) (by linarith [hY.2])

end LambertDigits.Resonance.Lattice
