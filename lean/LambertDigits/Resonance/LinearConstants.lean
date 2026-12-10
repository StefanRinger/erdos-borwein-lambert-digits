import LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters

/-! # A Diophantine exponent adapted to the distinguished prime count -/

noncomputable section
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
open LambertDigits.Resonance.Geometry.Converse

/-- Increasing the exponent preserves the finite-type estimate and leaves
room for the relative error of the linear factor. -/
theorem exists_budget_constants (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ)))
    (p : WindowPivot d) {B : ℕ} (hB : 2 ≤ B)
    (hind : MultiplicativelyIndependent 2 B) {η : ℝ} (_he : 0 < η) :
    ∃ κ c₀ : ℝ, 2 ≤ κ ∧ 0 < c₀ ∧ 2 / η ≤ κ ∧
      (∀ b ∈ d.independentClasses B, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
        c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio 2 B - (n : ℝ) / q|) ∧
      (∀ Y, MultiplicativelyIndependent ((fun _ : Fin 2 => 2) (p.classIndex Y)) B) := by
  obtain ⟨k, c, hk, hc, ht⟩ :=
    LambertDigits.Resonance.Natural.finiteType_of_independent (le_refl 2) hB hind
  refine ⟨max k (2 / η), c, hk.trans (le_max_left _ _), hc, le_max_right _ _, ?_,
    fun _ => hind⟩
  intro _ _ n q hq
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq' (neg_le_neg (le_max_left _ _))) hc.le).trans
    (ht n q hq)

end LambertDigits.Resonance.Lattice.Linear
