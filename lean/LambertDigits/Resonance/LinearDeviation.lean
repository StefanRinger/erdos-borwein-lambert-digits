import LambertDigits.Resonance.LinearInterface
import LambertDigits.Resonance.LinearBudget

/-! # The change of the linear factor under any admissible assignment -/

noncomputable section
open Real
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.Geometry.Converse

def factor {b : Fin 2} (o : ℤ) (q : MultiCard b) (v : ℕ) : ℝ :=
  (if h : (0 : Fin 2) = b then ((o + q.pivotHeight : ℤ) : ℝ)
    else (q.otherCounts ⟨0,h⟩ : ℝ)) + v

theorem factor_card {b : Fin 2} (o : ℤ) (z : Fin 2 → ℕ) (v : ℕ) :
    factor o (cardOfCounts b o z) v = (z 0 : ℝ) + v := by
  unfold factor
  split
  · next h => simp [cardOfCounts, ← h]
  · rfl

variable {b : Fin 2} {θ μ : Fin 2 → ℝ} {center : Fin 2 → ℤ}
  {α c H : ℝ} {L : ℕ} {j : ℤ} {q : MultiCard b} {v : ℕ}

theorem factor_deviation
    (hH : 1 ≤ H) (hHμ : H^2 ≤ μ b) (hμ : 1 ≤ μ 0) (hD : μ 0 ≤ D (μ 0) (center 0))
    (hc : InMultiCell (pivot := b) θ μ center α c H j)
    (ht : IsTypicalCard θ μ L H q) (hm : Mark (μ 0) L q)
    (hs : c - 2*H ≤ cardSize θ center q ∧ cardSize θ center q < c + H)
    (hv : |(v : ℝ) - (center 0 : ℝ)| ≤ L) :
    |factor (siteOffset α (center b) j) q v - D (μ 0) (center 0)| ≤
      error (μ 0) L * D (μ 0) (center 0) := by
  let z := (if h : (0 : Fin 2) = b then
    ((siteOffset α (center b) j + q.pivotHeight : ℤ) : ℝ) else (q.otherCounts ⟨0,h⟩ : ℝ))
  have hz : |z - μ 0| ≤ ((L : ℝ)+4) * sqrt (μ 0) := by
    unfold z
    split
    next h =>
      rw [h]
      exact (typical_multi_cell_exponent_abs hH hc ht hs).trans
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hHμ) (by positivity))
    next h =>
      exact (hm h).trans (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
  have hpos := zero_lt_one.trans_le hμ
  calc
    _ = |(z - μ 0) + ((v : ℝ) - (center 0 : ℝ))| := by
      change |z + (v : ℝ) - (μ 0 + (center 0 : ℝ))| = _
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hz hv).trans (by
      have he := mul_le_mul_of_nonneg_left hD (error_nonneg hpos.le L)
      rw [show error (μ 0) L * μ 0 = ((L : ℝ)+4) * sqrt (μ 0) + L from
        div_mul_cancel₀ _ hpos.ne'] at he
      exact he))

theorem factor_range {F E R : ℝ} (hR : 0 < R) (he : E ≤ 1)
    (h : |F - R| ≤ E * R) : 0 ≤ F ∧ F ≤ 2 * R := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  have := mul_le_mul_of_nonneg_right he hR.le
  constructor <;> linarith

end LambertDigits.Resonance.Lattice.Linear
