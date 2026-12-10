import LambertDigits.Resonance.ColourBands
import LambertDigits.Resonance.ColourLimits
import LambertDigits.Resonance.ColourModel
import LambertDigits.Resonance.CoverageHits

/-! # Uniform coverage probabilities for a class of positive lower mass -/

noncomputable section
open Filter Finset Real
open scoped Topology
namespace LambertDigits.Resonance.Lattice.Colour
open LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters

variable (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) {r : ℕ} {κ : ℝ}
local notation "S" => scales d r κ

theorem hits (h : (S).Valid d) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hshare : ∀ᶠ Y : ℕ in atTop, κ * mu d.majorantModel Y ≤ d.classWindowMass (Y : ℝ) 0) :
    ∀ᶠ Y in atTop, ((S).grid d Y).Hits (d.classWindowMass Y) ((S).colourModel d Y)
      ((S).colourReserve d Y) ((S).t * (S).concentration) := by
  have hmass := (mu_tendsto d.majorantModel).eventually (colourStripHits κ hk hk')
  filter_upwards [h.eventually_good, hmass, hshare] with Y hy hm h₀
  have hsum := d.sum_classWindowMass Y
  rw [Fin.sum_univ_two] at hsum
  have hconst : (S).t * (S).concentration = stripConstant 1 (κ / 100 / 2) := by
    unfold Scales.concentration
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr h.ht : (0 : ℝ) < (S).t).ne']
    rfl
  rw [hconst]
  let P := (S).grid d Y
  have hM : P.M = mu d.majorantModel Y + (Scales.vbar d Y : ℝ) := by
    change ((1 : ℕ) : ℝ) * _ = _
    rw [Nat.cast_one, one_mul]
  have hH : (P.H : ℝ) ≤ κ / 100 * sqrt (mu d.majorantModel Y) :=
    Nat.floor_le (by positivity : 0 ≤ κ / 100 * sqrt (mu d.majorantModel Y))
  have hL : 8 * (P.L₀ : ℝ) ≤ P.H := by
    change 8 * (L0 d.majorantModel Y : ℝ) ≤ (S).H d Y
    have h1 : (S).t = 1 := rfl
    simpa only [h1, Nat.cast_one, mul_one] using hy.hL
  intro u j hj hj'
  rw [hM] at hj hj'
  obtain ⟨hb, hr⟩ := hm _ _ _ P.k P.r j P.L₀ _ h₀ (d.classWindowMass_nonneg Y 1)
    hsum hy.hlo hH hj hj' hy.htL hL hy.valid.hk.le
  refine ⟨fun i hi => hb i ?_, hr⟩
  have hh := P.block_le hy.valid hi
  have ht : P.t = 1 := rfl
  norm_num only [Grid.step, Grid.width, ht, Nat.cast_add, Nat.cast_one] at hh
  exact hh

#print axioms hits
end LambertDigits.Resonance.Lattice.Colour
