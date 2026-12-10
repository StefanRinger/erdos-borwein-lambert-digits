import LambertDigits.Resonance.CoverageScore

/-! # The normalized information gain from complete cells -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Grid
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential

variable (P : Grid)

def fraction (L : ℕ) : ℝ :=
  ((P.cells L).card : ℝ) * P.blocks * P.step / (P.r * (L : ℝ))

def loss (c ρ : ℝ) := fullCoverageModelLoss P.r c ρ P.H P.L₀

def cost (ρ pout : ℝ) := (1 + (P.blocks : ℝ) / P.threshold) * ρ * pout

def lower (L : ℕ) (c α ρ pout : ℝ) : ℝ :=
  P.fraction L * (1 - P.loss c ρ) - fullCoverageMaskLoss α pout ρ P.step / P.r

theorem normalized {L : ℕ} {c α ρ pout : ℝ} (h : P.Valid) (hL : 0 < L)
    (hρ : 0 < ρ) (hα : 0 < α) (hp : 0 ≤ pout) (hτ : P.threshold = α * ρ * P.H) :
    P.lower L c α ρ pout ≤
      (((P.cells L).card : ℝ) * ((P.blocks : ℝ) * (1 - P.loss c ρ)) -
        P.cost ρ pout * L) * P.step / (P.r * (L : ℝ)) := by
  have hr : (0 : ℝ) < P.r := Nat.cast_pos.mpr h.hr
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hm : P.cost ρ pout * P.step ≤ fullCoverageMaskLoss α pout ρ P.step := by
    unfold cost
    rw [hτ]
    exact full_mask_cost_le hα hp hρ (Nat.cast_pos.mpr h.hH) (P.blocks_le h)
  unfold lower fraction
  refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_right hm hr.le) _) ?_
  exact le_of_eq (by field_simp)

theorem normalized_score {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a}
    (C : ModelData d) (Y : ℕ) (h : P.Valid) (hL : 0 < C.L Y)
    (hD : 0 < Fintype.card (C.Dilation Y))
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    {b : ℕ} (hb : 2 ≤ b)
    (hθ : 0 < C.theta Y) (hθ' : C.theta Y < 1)
    {c α ρ pout : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hp : 0 ≤ pout)
    (hτ : P.threshold = α * ρ * P.H)
    (hcount : (Fintype.card (C.Dilation Y) : ℝ) *
      (((P.cells (C.L Y)).card : ℝ) * ((P.blocks : ℝ) * (1 - P.loss c ρ)) -
        P.cost ρ pout * C.L Y) ≤ ∑ r, rowAverage C Y r) :
    P.lower (C.L Y) c α ρ pout * (log (1 / C.theta Y) / (P.step * log b)) ≤
      C.meanScore Y / C.capacity (b ^ P.r) Y := by
  have hstep := P.step_pos h
  have hlogb : 0 < log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b from hb))
  have hlogθ := Real.log_pos ((one_lt_div hθ).mpr hθ')
  have hr : (0 : ℝ) < P.r := Nat.cast_pos.mpr h.hr
  have hL' : (0 : ℝ) < C.L Y := Nat.cast_pos.mpr hL
  have hD' : (0 : ℝ) < Fintype.card (C.Dilation Y) := Nat.cast_pos.mpr hD
  have hgain : 0 ≤ log (1 / C.theta Y) / (P.step * log b) := by positivity
  rw [score_eq C Y hQ hN, ModelData.capacity, Nat.cast_pow, Real.log_pow,
    ← show Fintype.card (C.Dilation Y) = (Ioc (C.D Y / 2) (C.D Y)).card from Fintype.card_coe _]
  apply le_trans (mul_le_mul_of_nonneg_right (P.normalized h hL hρ hα hp hτ) hgain)
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcount hlogθ.le) (by positivity))
  exact le_of_eq (by field_simp)

end LambertDigits.Resonance.Lattice.Grid
