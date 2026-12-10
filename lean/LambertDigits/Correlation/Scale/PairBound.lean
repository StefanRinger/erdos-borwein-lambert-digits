module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Correlation.Scale

theorem pair_error {l : Filter ℝ} {P Q I J M : ℝ → ℝ} {a b : ℝ}
    (hI : ∀ᶠ Y in l, I Y ≠ 0) (hIJ : ∀ᶠ Y in l, 0 ≤ I Y / J Y)
    (hQ : ∀ᶠ Y in l, Q Y / J Y = a * b)
    (hpair : ∀ᶠ Y in l, P Y / I Y ≤ M Y)
    (hM : Tendsto M l (𝓝 a)) (hRatio : Tendsto (fun Y => I Y / J Y) l (𝓝 b)) :
    Tendsto (fun Y => max 0 ((P Y - Q Y) / J Y)) l (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (0 : ℝ))).max ((hM.mul hRatio).sub_const (a * b))
  simp only [sub_self, max_self] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => le_max_left _ _) _ h
  filter_upwards [hI, hIJ, hQ, hpair] with Y hI hIJ hQ hpair
  apply max_le_max le_rfl
  rw [sub_div, hQ]
  have hprod := mul_le_mul_of_nonneg_right hpair hIJ
  have heq : P Y / I Y * (I Y / J Y) = P Y / J Y := by field_simp
  rw [heq] at hprod
  exact sub_le_sub_right hprod _

#check @pair_error
#print axioms pair_error
end LambertDigits.Correlation.Scale
