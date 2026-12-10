import LambertDigits.Transcendence.LinearForms.Basis
import Mathlib.Tactic.Ring

/-! # Finite parity slices of the CW coefficients

The three properties treated here are purely combinatorial: support
transition, preservation of the bound, and existence of a nonzero slice. In particular, no algebraic jet equation is assumed or asserted.

All five axiom lists contain only permitted axioms.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

/-- Parity as an element of the index set with exactly two elements. -/
def cwParityIndex (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

/-- The halved index stays within the same original index set. -/
def cwHalfIndex {L : ℕ} (i : Fin (L + 1)) : Fin (L + 1) :=
  ⟨(i : ℕ) / 2, (Nat.div_le_self _ _).trans_lt i.isLt⟩

theorem cwParityIndex_decompose {L : ℕ} (i : Fin (L + 1)) :
    2 * (cwHalfIndex i : ℕ) + (cwParityIndex (i : ℕ) : ℕ) = (i : ℕ) :=
  Nat.div_add_mod _ 2

/-- Outside the original index bounds, the slice is extended by zero. -/
def cwParitySlice (P : CWParameters) (c : CWCoefficients P)
    (ε δ : Fin 2) : CWCoefficients P :=
  fun t i j =>
    if hi : 2 * (i : ℕ) + (ε : ℕ) < P.L + 1 then
      if hj : 2 * (j : ℕ) + (δ : ℕ) < P.L + 1 then
        c t ⟨2 * (i : ℕ) + (ε : ℕ), hi⟩ ⟨2 * (j : ℕ) + (δ : ℕ), hj⟩
      else 0
    else 0

/-- Each individual parity slice already has the stronger support. -/
theorem cwParitySlice_support (P : CWParameters) (J : ℕ)
    (c : CWCoefficients P) (hc : cwSupport P J c) (ε δ : Fin 2) :
    cwSupport P (J + 1) (cwParitySlice P c ε δ) := by
  intro t i j hij
  unfold cwParitySlice
  split_ifs with hi hj
  · apply hc
    rcases hij with hi' | hj'
    · left
      change P.L < (2 * (i : ℕ) + (ε : ℕ)) * 2 ^ J
      calc
        P.L < (i : ℕ) * 2 ^ (J + 1) := hi'
        _ = (2 * (i : ℕ)) * 2 ^ J := by rw [pow_succ]; ring
        _ ≤ (2 * (i : ℕ) + (ε : ℕ)) * 2 ^ J :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · right
      change P.L < (2 * (j : ℕ) + (δ : ℕ)) * 2 ^ J
      calc
        P.L < (j : ℕ) * 2 ^ (J + 1) := hj'
        _ = (2 * (j : ℕ)) * 2 ^ J := by rw [pow_succ]; ring
        _ ≤ (2 * (j : ℕ) + (δ : ℕ)) * 2 ^ J :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · rfl
  · rfl

theorem cwParitySlice_coefficient_bound (P : CWParameters)
    (c : CWCoefficients P) (K : ℝ) (hK : 0 ≤ K)
    (hc : cwCoefficientBound P c K) (ε δ : Fin 2) :
    cwCoefficientBound P (cwParitySlice P c ε δ) K := by
  intro t i j
  unfold cwParitySlice
  split_ifs with hi hj
  · exact hc t ⟨_, hi⟩ ⟨_, hj⟩
  · simpa using hK
  · simpa using hK

/-- The choice by quotient and remainder recovers every original coefficient. -/
theorem cwParitySlice_recovers (P : CWParameters) (c : CWCoefficients P)
    (t : Fin P.R × Fin P.M) (i j : Fin (P.L + 1)) :
    cwParitySlice P c (cwParityIndex (i : ℕ)) (cwParityIndex (j : ℕ))
      t (cwHalfIndex i) (cwHalfIndex j) = c t i j := by
  have hi : 2 * (cwHalfIndex i : ℕ) + (cwParityIndex (i : ℕ) : ℕ) < P.L + 1 := by
    rw [cwParityIndex_decompose]
    exact i.isLt
  have hj : 2 * (cwHalfIndex j : ℕ) + (cwParityIndex (j : ℕ) : ℕ) < P.L + 1 := by
    rw [cwParityIndex_decompose]
    exact j.isLt
  unfold cwParitySlice
  rw [dif_pos hi, dif_pos hj]
  have hi' : (⟨2 * (cwHalfIndex i : ℕ) + (cwParityIndex (i : ℕ) : ℕ), hi⟩ :
      Fin (P.L + 1)) = i := Fin.ext (cwParityIndex_decompose i)
  have hj' : (⟨2 * (cwHalfIndex j : ℕ) + (cwParityIndex (j : ℕ) : ℕ), hj⟩ :
      Fin (P.L + 1)) = j := Fin.ext (cwParityIndex_decompose j)
  rw [hi', hj']

/-- One of the four slices is nonzero; the choice is made before every jet index. -/
theorem cw_exists_nonzero_parity_slice (P : CWParameters) (J : ℕ)
    (c : CWCoefficients P) (K : ℝ)
    (hsupport : cwSupport P J c) (hc : cwNonzero P c)
    (hbound : cwCoefficientBound P c K) :
    ∃ ε δ : Fin 2,
      cwSupport P (J + 1) (cwParitySlice P c ε δ) ∧
      cwNonzero P (cwParitySlice P c ε δ) ∧
      cwCoefficientBound P (cwParitySlice P c ε δ) K := by
  obtain ⟨t, i, j, h⟩ := hc
  have hK : 0 ≤ K := (abs_nonneg (c t i j : ℝ)).trans (hbound t i j)
  refine ⟨cwParityIndex (i : ℕ), cwParityIndex (j : ℕ),
    cwParitySlice_support P J c hsupport _ _, ?_,
    cwParitySlice_coefficient_bound P c K hK hbound _ _⟩
  refine ⟨t, cwHalfIndex i, cwHalfIndex j, ?_⟩
  rw [cwParitySlice_recovers]
  exact h

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwParityIndex_decompose
#print axioms LambertDigits.Transcendence.LinearForms.cwParitySlice_support
#print axioms LambertDigits.Transcendence.LinearForms.cwParitySlice_coefficient_bound
#print axioms LambertDigits.Transcendence.LinearForms.cwParitySlice_recovers
#print axioms LambertDigits.Transcendence.LinearForms.cw_exists_nonzero_parity_slice
