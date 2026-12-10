import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory

namespace LambertDigits.Correlation.Scale

/-- A monotone integer-valued function taking two possible values is constant on either side of a cut point. -/
theorem separation_point {a b : ℝ} (hab : a ≤ b) {D : ℝ → ℕ} {n : ℕ}
    (hmono : MonotoneOn D (Set.Icc a b))
    (hD : ∀ y ∈ Set.Ioc a b, D y = n ∨ D y = n + 1) :
    ∃ c ∈ Set.Icc a b, (∀ y ∈ Set.Ioo a c, D y = n) ∧
      (∀ y ∈ Set.Ioo c b, D y = n + 1) := by
  let S : Set ℝ := insert a {y ∈ Set.Icc a b | D y = n}
  have hS : S.Nonempty := ⟨a, Set.mem_insert _ _⟩
  have hsub : S ⊆ Set.Icc a b := by
    intro y hy
    rcases (Set.mem_insert_iff.mp hy) with rfl | hy
    · exact ⟨le_rfl, hab⟩
    · exact hy.1
  have hb : BddAbove S := ⟨b, fun _ hy => (hsub hy).2⟩
  refine ⟨sSup S, ⟨le_csSup hb (Set.mem_insert _ _), csSup_le hS fun _ hy => (hsub hy).2⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := (lt_csSup_iff hb hS).mp hy.2
    have hzy : y ∈ Set.Icc a b := ⟨hy.1.le, hyz.le.trans (hsub hz).2⟩
    have hzn : D z = n := by
      rcases Set.mem_insert_iff.mp hz with rfl | h
      · linarith [hy.1]
      · exact h.2
    have hle := hmono hzy (hsub hz) hyz.le
    rcases hD y ⟨hy.1, hzy.2⟩ with hn | hn
    · exact hn
    · omega
  · intro y hy
    have hya : a < y := lt_of_le_of_lt (le_csSup hb (Set.mem_insert _ _)) hy.1
    rcases hD y ⟨hya, hy.2.le⟩ with hn | hn
    · exact False.elim (hy.1.not_ge (le_csSup hb (Set.mem_insert_of_mem _ ⟨⟨hya.le, hy.2.le⟩, hn⟩)))
    · exact hn

/-- A fixed positive factor preserves the signed logarithmic integral. -/
theorem integral_log_mul (G : ℝ → ℝ) {a b c : ℝ} (hc : 0 < c) :
    (∫ y in a..b, G (c * y) / y) = ∫ u in (c * a)..(c * b), G u / u := by
  have heq (y : ℝ) : G (c * y) / y = c * (G (c * y) / (c * y)) := by
    by_cases hy : y = 0
    · simp [hy]
    · field_simp [hc.ne', hy]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun u => G u / u) hc.ne',
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

#check @separation_point
#check @integral_log_mul
#print axioms separation_point
#print axioms integral_log_mul
end LambertDigits.Correlation.Scale
