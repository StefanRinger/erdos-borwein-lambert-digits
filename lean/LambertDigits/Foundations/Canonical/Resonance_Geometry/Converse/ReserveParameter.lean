import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowLengths
import LambertDigits.Resonance.Geometry.Converse.PoissonMasses

/-! One fixed reserve constant, shared by the atom and coverage proofs. -/

noncomputable section
open Real LambertDigits.Resonance.ZeroBlocks

namespace LambertDigits.Resonance.Geometry.Converse

def paperReserveConstant (angle : ℝ) : ℝ := centralPoissonConstant/(32*(1+angle))

theorem paperReserveConstant_pos {angle : ℝ} (hangle : 0 < angle) :
    0 < paperReserveConstant angle := by
  exact div_pos centralPoissonConstant_pos (by positivity)

theorem paperReserveConstant_small {angle : ℝ} (hangle : 0 < angle) :
    4*paperReserveConstant angle ≤ centralPoissonConstant/(4*angle) := by
  unfold paperReserveConstant
  have hc := centralPoissonConstant_pos
  have he : 4*(centralPoissonConstant/(32*(1+angle))) =
      centralPoissonConstant/(8*(1+angle)) := by
    have ha1 : 1+angle ≠ 0 := ne_of_gt (by linarith)
    field_simp
    norm_num
  rw [he]
  apply div_le_div_of_nonneg_left hc.le (by positivity)
  linarith

theorem reserveThreshold_mean_bound {angle rho H K N : ℝ}
    (hangle : 0 < angle) (hrho : 0 ≤ rho) (hH : 0 ≤ H)
    (hK : H/(2*angle) ≤ K) (hN : rho*K/2 ≤ N) :
    4*(paperReserveConstant angle*rho*H) ≤ N*centralPoissonConstant := by
  have hmul := mul_le_mul_of_nonneg_right (paperReserveConstant_small hangle)
    (mul_nonneg hrho hH)
  have hk := mul_le_mul_of_nonneg_left hK hrho
  have hN' : rho*H/(4*angle) ≤ N := by
    calc
      _ = (rho*(H/(2*angle)))/2 := by ring
      _ ≤ (rho*K)/2 := div_le_div_of_nonneg_right hk (by norm_num)
      _ ≤ N := hN
  have hh := mul_le_mul_of_nonneg_right hN' centralPoissonConstant_pos.le
  calc
    _ = (4*paperReserveConstant angle)*(rho*H) := by ring
    _ ≤ (centralPoissonConstant/(4*angle))*(rho*H) := hmul
    _ = (rho*H/(4*angle))*centralPoissonConstant := by ring
    _ ≤ _ := hh

namespace ExponentialParameters
def reserveThreshold {a : ℕ} (d : MStarData a) (angle : ℝ) (Y : ℕ) : ℝ :=
  paperReserveConstant angle*varrho Y*(cellH d Y : ℝ)

theorem reserveThreshold_pos {a : ℕ} (d : MStarData a) {angle : ℝ}
    (hangle : 0 < angle) {Y : ℕ} (hH : 0 < cellH d Y) :
    0 < reserveThreshold d angle Y := by
  exact mul_pos (mul_pos (paperReserveConstant_pos hangle) (varrho_pos Y))
    (Nat.cast_pos.mpr hH)
end ExponentialParameters

#print axioms reserveThreshold_mean_bound

end LambertDigits.Resonance.Geometry.Converse
