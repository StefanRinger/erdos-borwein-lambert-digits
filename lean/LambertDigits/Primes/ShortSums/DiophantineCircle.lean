import LambertDigits.Primes.ShortSums.DiophantineProximity
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Proximity to an integer as a norm on the unit circle -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Primes.ShortSums

theorem unitAddCircle_norm_lt_iff (x δ : ℝ) :
    ‖(x : UnitAddCircle)‖ < δ ↔ ∃ m : ℤ, |x - (m : ℝ)| < δ := by
  rw [UnitAddCircle.norm_eq]
  constructor
  · intro h
    exact ⟨round x, h⟩
  · rintro ⟨m, hm⟩
    exact (round_le x m).trans_lt hm

theorem filter_circle_norm_eq_integer_proximity (K γ δ : ℝ) :
    ((integerWindow K).filter (fun d : ℤ =>
      ‖((γ * (d : ℝ) : ℝ) : UnitAddCircle)‖ < δ)) = integerProximity K γ δ := by
  ext d
  simp only [Finset.mem_filter, integerProximity, unitAddCircle_norm_lt_iff, mul_comm γ]

theorem card_circle_norm_lt_le {K γ δ : ℝ}
    (hK : 0 ≤ K) (hγ : γ ≠ 0) (hδ : 0 < δ) :
    (((integerWindow K).filter (fun d : ℤ =>
      ‖((γ * (d : ℝ) : ℝ) : UnitAddCircle)‖ < δ)).card : ℝ) ≤
      4 * K * δ + 2 * K * |γ| + 4 * δ / |γ| + 2 := by
  rw [filter_circle_norm_eq_integer_proximity]
  exact card_integer_proximity_le_abs hK hγ hδ

#print axioms unitAddCircle_norm_lt_iff
#print axioms card_circle_norm_lt_le

end LambertDigits.Primes.ShortSums
