import LambertDigits.Profiles.Adaptive.LocalClass
import LambertDigits.Resonance.Geometry.Converse.Interchange
import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PoissonMatrix
import Mathlib.Order.Interval.Finset.Nat

/-! # Conditional concentration for exact height cards -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Resonance.Lattice
open LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Resonance.Geometry.Converse

/-- Count the arguments in a short interval of profile values.
The initial one accounts for a singleton even at arbitrarily large slope. -/
theorem profileCard {ψ : ℕ → ℤ} {N v : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (h : ProfileClass ψ N c Γ s) (hv : N ≤ v) (hs : 0 < s v)
    (S : Finset ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ n ∈ S, v ≤ n ∧ (n : ℝ) ≤ v + c * Real.sqrt v)
    (hdiam : ∀ m ∈ S, ∀ n ∈ S, variation ψ m n ≤ D) :
    (S.card : ℝ) ≤ 1 + (D + 1) / (s v / Γ) := by
  have hp : 0 < s v / Γ := div_pos hs (by linarith [h.gammaGeOne])
  rcases S.eq_empty_or_nonempty with hem | hne
  · rw [hem, card_empty, Nat.cast_zero]
    positivity
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ S := min'_mem S _
  have hb : b ∈ S := max'_mem S _
  have hab : a ≤ b := min'_le _ _ hb
  have hsize : S.card ≤ b + 1 - a := by
    rw [← Nat.card_Icc]
    exact card_le_card fun n hn => mem_Icc.mpr ⟨min'_le _ _ hn, le_max' _ _ hn⟩
  have hreal : (S.card : ℝ) + a ≤ b + 1 := by
    exact_mod_cast (show S.card + a ≤ b + 1 by omega)
  have hspan : (b : ℝ) - a ≤ (D+1) / (s v / Γ) := by
    rcases hab.eq_or_lt with hab' | hab'
    · rw [hab', sub_self]
      positivity
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    linarith [(h.window v hv a b (hw a ha).1 hab' (hw b hb).2).1, hdiam a ha b hb]
  linarith

end LambertDigits.Resonance.Lattice
