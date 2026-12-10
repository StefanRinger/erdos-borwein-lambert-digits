import LambertDigits.Probability.Foundations

/-! # The pathwise killing/freezing construction from Proposition

Both freezing rules are in `voidActive`. Quotients are evaluated only in
the active branch. This file is deterministic and independent of an entropy
budget. In particular, the weight bound includes a killing step;
it does not presuppose a measure change.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Probability

structure VoidState where
  density : ℝ
  frozen : Bool

/-- Active exactly when not yet frozen, below the density threshold,
and the current predictable hit probability is at most 1/2. -/
def voidActive (B p : ℝ) (z : VoidState) : Prop :=
  z.frozen = false ∧ z.density < B ∧ p ≤ 1 / 2

/-- Inactive steps contain no quotient. -/
def voidStep (B p hit : ℝ) (z : VoidState) : VoidState := by
  classical
  exact if voidActive B p z then
    ⟨z.density * (1 - hit) / (1 - p), false⟩ else ⟨z.density, true⟩

/-- The complete process with permanent freezing. -/
def voidPath (B : ℝ) (p hit : ℕ → ℝ) : ℕ → VoidState
  | 0 => ⟨1, false⟩
  | n + 1 => voidStep B (p n) (hit n) (voidPath B p hit n)

/-- The predictable weight, exactly zero on inactive steps. -/
def voidWeight (B : ℝ) (p hit : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if voidActive B (p n) (voidPath B p hit n) then
    (voidPath B p hit n).density / (1 - p n) else 0

/-- The accumulated predictable weighted rate. -/
def voidPathBudget (B : ℝ) (p hit : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, voidWeight B p hit i * p i

@[simp] theorem void_path_zero (B : ℝ) (p hit : ℕ → ℝ) :
    voidPath B p hit 0 = ⟨1, false⟩ := rfl

@[simp] theorem void_path_succ (B : ℝ) (p hit : ℕ → ℝ) (n : ℕ) :
    voidPath B p hit (n + 1) = voidStep B (p n) (hit n) (voidPath B p hit n) := rfl

@[simp] theorem void_path_budget_zero (B : ℝ) (p hit : ℕ → ℝ) :
    voidPathBudget B p hit 0 = 0 := by simp [voidPathBudget]

theorem void_path_budget_succ (B : ℝ) (p hit : ℕ → ℝ) (n : ℕ) :
    voidPathBudget B p hit (n + 1) =
      voidPathBudget B p hit n + voidWeight B p hit n * p n := by
  simp [voidPathBudget, Finset.sum_range_succ]

/-- Active steps have a strictly positive denominator. -/
theorem void_active_denominator {B p : ℝ} {z : VoidState}
    (ha : voidActive B p z) : 0 < 1 - p := by
  have hp := ha.2.2
  linarith

/-- The exact compensated-increment formula for the density process. -/
theorem void_increment (B : ℝ) (p hit : ℕ → ℝ) (n : ℕ) :
    (voidPath B p hit (n + 1)).density - (voidPath B p hit n).density =
      voidWeight B p hit n * (p n - hit n) := by
  classical
  by_cases ha : voidActive B (p n) (voidPath B p hit n)
  · have hd := (void_active_denominator ha).ne'
    simp only [void_path_succ, voidStep, ha, if_true, voidWeight]
    field_simp
    <;> ring
  · simp [void_path_succ, voidStep, voidWeight, ha]

/-- A frozen process remains frozen and does not change its density. -/
theorem void_frozen_step (B p hit : ℝ) (z : VoidState)
    (hf : z.frozen = true) : voidStep B p hit z = z := by
  classical
  have ha : ¬ voidActive B p z := by simp [voidActive, hf]
  cases z with
  | mk l f =>
    simp_all [voidStep]

theorem void_step_nonneg {B p hit : ℝ} {z : VoidState}
    (hz : 0 ≤ z.density) (hh : hit = 0 ∨ hit = 1) :
    0 ≤ (voidStep B p hit z).density := by
  classical
  by_cases ha : voidActive B p z
  · have hd := (void_active_denominator ha).le
    simp only [voidStep, ha, if_true]
    rcases hh with rfl | rfl <;> simp only [sub_zero, sub_self, mul_one, mul_zero, zero_div]
    · exact div_nonneg hz hd
    · exact le_rfl
  · simpa [voidStep, ha] using hz

theorem void_density_nonneg (B : ℝ) (p hit : ℕ → ℝ)
    (hh : ∀ n, hit n = 0 ∨ hit n = 1) (n : ℕ) :
    0 ≤ (voidPath B p hit n).density := by
  induction n with
  | zero => simp [voidPath]
  | succ n ih => exact void_step_nonneg ih (hh n)

theorem void_step_le {B p hit : ℝ} {z : VoidState}
    (hB : 0 ≤ B) (hz : 0 ≤ z.density) (hzB : z.density ≤ 2 * B)
    (hh : hit = 0 ∨ hit = 1) :
    (voidStep B p hit z).density ≤ 2 * B := by
  classical
  by_cases ha : voidActive B p z
  · have hd := void_active_denominator ha
    have hp := ha.2.2
    have hl := ha.2.1
    simp only [voidStep, ha, if_true]
    rcases hh with rfl | rfl
    · simp only [sub_zero, mul_one]
      apply (div_le_iff₀ hd).2
      nlinarith
    · simp only [sub_self, mul_zero, zero_div]
      positivity
  · simpa [voidStep, ha] using hzB

theorem void_density_le (B : ℝ) (p hit : ℕ → ℝ)
    (hB : 1 ≤ B) (hh : ∀ n, hit n = 0 ∨ hit n = 1) (n : ℕ) :
    (voidPath B p hit n).density ≤ 2 * B := by
  induction n with
  | zero => simp only [voidPath]; linarith
  | succ n ih =>
    exact void_step_le (by linarith) (void_density_nonneg B p hit hh n) ih (hh n)

theorem void_weight_nonneg (B : ℝ) (p hit : ℕ → ℝ)
    (hh : ∀ n, hit n = 0 ∨ hit n = 1) (n : ℕ) :
    0 ≤ voidWeight B p hit n := by
  classical
  by_cases ha : voidActive B (p n) (voidPath B p hit n)
  · simpa [voidWeight, ha] using
      div_nonneg (void_density_nonneg B p hit hh n) (void_active_denominator ha).le
  · simp [voidWeight, ha]

theorem void_weight_le (B : ℝ) (p hit : ℕ → ℝ)
    (hB : 0 ≤ B) (n : ℕ) : voidWeight B p hit n ≤ 2 * B := by
  classical
  by_cases ha : voidActive B (p n) (voidPath B p hit n)
  · simp only [voidWeight, ha, if_true]
    apply (div_le_iff₀ (void_active_denominator ha)).2
    have hl := ha.2.1
    have hp := ha.2.2
    nlinarith
  · simp only [voidWeight, ha, if_false]
    positivity

/-- The killing step is also paid for as a hypothetical miss. -/
theorem void_budget_invariant (B : ℝ) (p hit : ℕ → ℝ)
    (hB : 1 ≤ B) (hp : ∀ n, 0 ≤ p n)
    (hh : ∀ n, hit n = 0 ∨ hit n = 1) (n : ℕ) :
    (voidPath B p hit n).density = 0 ∧ voidPathBudget B p hit n ≤ 2 * B ∨
      (voidPath B p hit n).density = 1 + voidPathBudget B p hit n := by
  classical
  induction n with
  | zero => right; simp [voidPath]
  | succ n ih =>
    by_cases ha : voidActive B (p n) (voidPath B p hit n)
    · have hd := (void_active_denominator ha).ne'
      have hb : voidWeight B p hit n = (voidPath B p hit n).density / (1 - p n) := by
        simp [voidWeight, ha]
      rcases ih with ⟨hz, hbud⟩ | heq
      · left
        constructor
        · simp [void_path_succ, voidStep, ha, hz]
        · simpa [void_path_budget_succ, hb, hz] using hbud
      · have hnext : voidPathBudget B p hit (n + 1) =
            (voidPath B p hit n).density / (1 - p n) - 1 := by
          rw [void_path_budget_succ, hb]
          have heq' : voidPathBudget B p hit n = (voidPath B p hit n).density - 1 := by
            linarith
          rw [heq']
          field_simp
          <;> ring
        rcases hh n with hn | hn
        · right
          rw [hnext]
          simp [void_path_succ, voidStep, ha, hn]
        · left
          constructor
          · simp [void_path_succ, voidStep, ha, hn]
          · rw [hnext]
            have hcap := void_weight_le B p hit (by linarith) n
            rw [hb] at hcap
            linarith
    · have hb : voidWeight B p hit n = 0 := by simp [voidWeight, ha]
      simpa [void_path_succ, voidStep, ha, void_path_budget_succ, hb] using ih

/-- Paper `eq:void-path-budget`, including active hits and both freezing mechanisms. -/
theorem void_path_bound (B : ℝ) (p hit : ℕ → ℝ)
    (hB : 1 ≤ B) (hp : ∀ n, 0 ≤ p n)
    (hh : ∀ n, hit n = 0 ∨ hit n = 1) (n : ℕ) :
    voidPathBudget B p hit n ≤ 2 * B := by
  rcases void_budget_invariant B p hit hB hp hh n with h | h
  · exact h.2
  · have hcap := void_density_le B p hit hB hh n
    linarith

end LambertDigits.Probability
