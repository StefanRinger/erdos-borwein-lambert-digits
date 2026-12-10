import LambertDigits.Resonance.LinearDeviation

/-! # Enlarging the mantissa interval to absorb a linear factor -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Linear

/-- Divide by the reference factor and the exponential size before applying
the unperturbed mantissa bound. -/
theorem interval_count {α : Type*} [Fintype α] (ρ F : α → ℝ)
    {A R U E W K d : ℝ} (ha : 0 < A) (hr : 0 < R)
    (hrho : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ U)
    (hF : ∀ i, |F i - R| ≤ E * R)
    (hw : d / (A * R) + 2 * U * E ≤ W)
    (hc : ∀ u v : ℝ, v - u ≤ W →
      ((univ.filter fun i => u ≤ ρ i ∧ ρ i ≤ v).card : ℝ) ≤ K)
    (x : ℝ) :
    ((univ.filter fun i => A * (ρ i * F i) ∈ Set.Icc x (x + d)).card : ℝ) ≤ K := by
  have hden := mul_pos ha hr
  have hv : (x+d)/(A*R) + U*E - (x/(A*R) - U*E) ≤ W := by
    rw [add_div]
    linarith
  refine le_trans ?_ (hc _ _ hv)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
  have h : |A * (ρ i * F i) - A * R * ρ i| ≤ (U*E)*(A*R) := by
    rw [show A * (ρ i * F i) - A * R * ρ i = A * (ρ i * (F i - R)) by ring,
      abs_mul, abs_of_pos ha, abs_mul, abs_of_nonneg (hrho i).1]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (hrho i).2 (hF i) (abs_nonneg _) ((hrho i).1.trans (hrho i).2)) ha.le).trans ?_
    exact le_of_eq (by ring)
  rw [abs_le] at h
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hden, add_mul, mul_comm (ρ i)]
    linarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ hden, sub_mul, mul_comm (ρ i)]
    linarith

theorem expanded_width {I A R U E T K W : ℝ}
    (ha : 0 < A) (hr : 1 ≤ R) (hi : 0 ≤ I)
    (hI : I / A ≤ K)
    (h : K + 2*U*T + 2*U*E ≤ W) :
    (I + 2*R*U*A*T) / (A*R) + 2*U*E ≤ W := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  rw [add_div, show 2*R*U*A*T / (A*R) = 2*U*T by field_simp]
  have hq : I / (A*R) ≤ I / A :=
    div_le_div_of_nonneg_left hi ha (le_mul_of_one_le_right ha.le hr)
  linarith

end LambertDigits.Resonance.Lattice.Linear
