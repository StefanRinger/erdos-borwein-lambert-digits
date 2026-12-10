import LambertDigits.Additive.Model.Definitions

/-! # Exact asymptotic lower bounds from natural-number to real scales. -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

theorem prefix_lower_real_of_nat (p : ℕ → Prop) (d : ℝ)
    (hNat : ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, 1 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → (d - ε) * N ≤ (LambertDigits.Arithmetic.Model.prefixCount p (N : ℝ) : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → (d - ε) * x ≤ (LambertDigits.Arithmetic.Model.prefixCount p x : ℝ) := by
  intro ε hε
  by_cases hsmall : d ≤ ε
  · refine ⟨1, le_rfl, ?_⟩
    intro x hx
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsmall)
      (by linarith)).trans (Nat.cast_nonneg _)
  · have hde : ε < d := lt_of_not_ge hsmall
    have hcoeff : 0 ≤ d - ε / 2 := by linarith
    obtain ⟨N0, _hN0, hbound⟩ := hNat (ε / 2) (by positivity)
    refine ⟨max ((N0 : ℝ) + 1) (max 1 (2 * d / ε)),
      (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    intro x hx
    have hxN : (N0 : ℝ) + 1 ≤ x := (le_max_left _ _).trans hx
    have hxd : 2 * d / ε ≤ x :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hN : N0 ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
    have hfloor : x - 1 ≤ (⌊x⌋₊ : ℝ) := by
      have h := Nat.lt_floor_add_one x
      linarith
    have hcount := hbound ⌊x⌋₊ hN
    have heq : LambertDigits.Arithmetic.Model.prefixCount p (⌊x⌋₊ : ℝ) = LambertDigits.Arithmetic.Model.prefixCount p x := by
      unfold LambertDigits.Arithmetic.Model.prefixCount
      rw [Nat.floor_natCast]
    rw [heq] at hcount
    have hround := mul_le_mul_of_nonneg_left hfloor hcoeff
    have hscale := (div_le_iff₀ hε).mp hxd
    nlinarith

#print axioms prefix_lower_real_of_nat

end LambertDigits.Additive.Model
