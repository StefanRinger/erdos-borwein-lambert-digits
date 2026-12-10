import LambertDigits.NumberFields.Binary.TwistedIdeals.BoundaryTransport
import LambertDigits.NumberFields.Binary.TwistedIdeals.IntegerPoints

/-! # Positive-dimension forms of the actual boundary and lattice estimates -/
noncomputable section
open Set Finset MeasureTheory
open scoped Classical NNReal Pointwise
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linear_preimage_boundary_of_pos (hd : 0 < d)
    (e : (Fin d → ℝ) ≃L[ℝ] E) (D : Set E)
    (h : ∃ N : ℕ, ∃ L : ℝ≥0, ∃ f : Fin N → (Fin (d - 1) → ℝ) → E,
      (∀ j, LipschitzOnWith L (f j) (unitBox (d - 1))) ∧
      ∀ y ∈ frontier D, ∃ j x, x ∈ unitBox (d - 1) ∧ f j x = y) :
    ∃ N : ℕ, ∃ L : ℝ≥0, ∃ f : Fin N → (Fin (d - 1) → ℝ) → (Fin d → ℝ),
      (∀ j, LipschitzOnWith L (f j) (unitBox (d - 1))) ∧
      ∀ y ∈ frontier (e ⁻¹' D), ∃ j x, x ∈ unitBox (d - 1) ∧ f j x = y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact linear_preimage_has_lipschitz_boundary e D (by simpa using h)

/-- The uniform estimate in arbitrary positive ambient dimension. -/
theorem scaledIntegerSum_with_main_term_of_pos (hd : 0 < d)
    (D : Set (Fin d → ℝ)) (hD : MeasurableSet D) (hbounded : Bornology.IsBounded D)
    (h : ∃ N : ℕ, ∃ L : ℝ≥0, ∃ f : Fin N → (Fin (d - 1) → ℝ) → (Fin d → ℝ),
      (∀ j, LipschitzOnWith L (f j) (unitBox (d - 1))) ∧
      ∀ y ∈ frontier D, ∃ j x, x ∈ unitBox (d - 1) ∧ f j x = y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M → ∀ R : ℝ, 0 < R →
      ∀ w : (Fin d → ℤ) → ℝ, (∀ x, |w x| ≤ 1) →
      (∀ z r, w (cellPoint M z r) = w (fun i => (r i).val)) →
      |scaledIntegerSum D hbounded R w - residueMean M w * volume.real D * R ^ d| ≤
        C * ((M : ℝ) ^ d + M * R ^ (d - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨N, L, f, hf, hcov⟩ := h
  exact scaledIntegerSum_with_main_term D hD hbounded L f (by simpa using hf) (by simpa using hcov)

end LambertDigits.NumberFields.Binary.TwistedIdeals
