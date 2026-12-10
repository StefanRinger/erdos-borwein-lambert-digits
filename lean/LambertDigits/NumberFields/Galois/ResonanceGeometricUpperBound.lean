import LambertDigits.NumberFields.Galois.ResonanceGeometricGlobalization

/-! # Upper globalization from a contracting recursion

The good intermediate scale may depend on x. Strong induction on floor x
requires neither a continuous selection nor a linear bound on the prefix
count assumed in advance.
-/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.NumberFields.Galois

theorem linear_upper_of_contracting_step
    (N : ℝ → ℝ) (ρ C X₀ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hmono : MonotoneOn N (Set.Ici 0))
    (hstep : ∀ x : ℝ, X₀ ≤ x → ∃ u : ℝ,
      0 ≤ u ∧ u ≤ ρ * x ∧ N x ≤ N u + C * u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x →
      N x ≤ (C * ρ / (1 - ρ)) * x + K := by
  let A := C * ρ / (1 - ρ)
  let X₁ := max (max X₀ 1) (1 - ρ)⁻¹
  let K := max 0 (N X₁)
  have hgap : 0 < 1 - ρ := by linarith
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hC hρ0.le) hgap.le
  have hX₁ : 1 ≤ X₁ := (le_max_right X₀ 1).trans (le_max_left _ _)
  have hX₀ : X₀ ≤ X₁ := (le_max_left X₀ 1).trans (le_max_left _ _)
  have hK : 0 ≤ K := le_max_left _ _
  have hfixed : (A + C) * ρ = A := by
    dsimp only [A]
    field_simp
    ring
  have hbound : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → ⌊x⌋₊ = n → N x ≤ A * x + K := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      by_cases hsmall : x ≤ X₁
      · have hb : N x ≤ K :=
          (hmono hx (show 0 ≤ X₁ by linarith) hsmall).trans (le_max_right _ _)
        exact hb.trans (le_add_of_nonneg_left (mul_nonneg hA hx))
      · have hbig : X₁ ≤ x := le_of_not_ge hsmall
        obtain ⟨u, hu, hux, hrec⟩ := hstep x (hX₀.trans hbig)
        have hinv : (1 - ρ)⁻¹ ≤ x := (le_max_right _ _).trans hbig
        have hgapx : 1 ≤ (1 - ρ) * x := by
          have hm := mul_le_mul_of_nonneg_left hinv hgap.le
          simpa only [mul_inv_cancel₀ hgap.ne'] using hm
        have hux1 : u + 1 ≤ x := by nlinarith
        have huf : ⌊u⌋₊ < n := by
          rw [← hn]
          apply (Nat.floor_lt hu).mpr
          have hf := Nat.lt_floor_add_one x
          linarith
        have hi := ih ⌊u⌋₊ huf u hu rfl
        calc
          N x ≤ N u + C * u := hrec
          _ ≤ (A + C) * u + K := by nlinarith
          _ ≤ (A + C) * (ρ * x) + K := by
            have hm := mul_le_mul_of_nonneg_left hux (add_nonneg hA hC)
            linarith
          _ = A * x + K := by rw [← mul_assoc, hfixed]
  exact ⟨K, hK, fun x hx => hbound ⌊x⌋₊ x hx rfl⟩

/-- The sharp geometric upper coefficient, through all real scales. -/
theorem global_upper_of_contracting_step
    (N : ℝ → ℝ) (ρ C X₀ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hmono : MonotoneOn N (Set.Ici 0))
    (hstep : ∀ x : ℝ, X₀ ≤ x → ∃ u : ℝ,
      0 ≤ u ∧ u ≤ ρ * x ∧ N x ≤ N u + C * u)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, N X ≤ (C * ρ / (1 - ρ) + ε) * X := by
  obtain ⟨K, hK, hbound⟩ := linear_upper_of_contracting_step N ρ C X₀
    hρ0 hρ1 hC hmono hstep
  filter_upwards [eventually_ge_atTop (max 0 (K / ε))] with X hX
  have hX0 : 0 ≤ X := (le_max_left _ _).trans hX
  have hKX : K ≤ X * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hX)
  have hb := hbound X hX0
  nlinarith

#print axioms linear_upper_of_contracting_step
#print axioms global_upper_of_contracting_step
end LambertDigits.NumberFields.Galois
