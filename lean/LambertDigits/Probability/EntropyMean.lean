import LambertDigits.Probability.Entropy

/-!
# Entropic variation over the actual past

The outer expectation explicitly uses the given actual law `P`.
The reference `q` is independent of the past. The exponential-moment
bound must be established before this adapter is used.
-/
noncomputable section
open scoped BigOperators
open Finset Real
namespace LambertDigits.Probability

/-- Finite Fubini for two fixed weights. -/
theorem expectation_comm {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (f : α → β → ℝ) :
    expectation p (fun a => expectation q (f a)) =
      expectation q (fun b => expectation p (fun a => f a b)) := by
  unfold expectation
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  ring

/-- Positivity of the expectation of an everywhere positive function. -/
theorem expectation_pos_of_pos {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hf : ∀ a, 0 < f a) :
    0 < expectation p f := by
  have hpp : ∃ a, 0 < p a := by
    by_contra! h
    have hz : ∑ a, p a = 0 := sum_eq_zero (fun a _ => le_antisymm (h a) (hp a))
    linarith
  obtain ⟨a, ha⟩ := hpp
  exact (mul_pos ha (hf a)).trans_le
    (single_le_sum (fun b _ => mul_nonneg (hp b) (hf b).le) (mem_univ a))

/-- Log-Jensen and Fubini after the exponential-moment bound.
No product distribution replaces the actual outer law `P`. -/
theorem log_partition_mean_le {α β : Type*} [Fintype α] [Fintype β]
    {P : α → ℝ} {q : β → ℝ} (hP : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1)
    (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1)
    (f : α → β → ℝ) {V : ℝ}
    (hmgf : ∀ b, expectation P (fun a => exp (f a b)) ≤ exp V) :
    expectation P (fun a => log (∑ b, q b * exp (f a b))) ≤ V := by
  let Z : α → ℝ := fun a => expectation q (fun b => exp (f a b))
  have hZ : ∀ a, 0 < Z a := fun a => expectation_pos_of_pos hq hq1 (fun _ => exp_pos _)
  have hJ := expectation_log_le_log_expectation hP hP1 hZ
  have hE : expectation P Z ≤ exp V := by
    dsimp only [Z]
    rw [expectation_comm]
    calc
      expectation q (fun b => expectation P (fun a => exp (f a b))) ≤
          expectation q (fun _ => exp V) := expectation_mono hq hmgf
      _ = exp V := by simp only [expectation, ← sum_mul, hq1, one_mul]
  have hlog := log_le_log (expectation_pos_of_pos hP hP1 hZ) hE
  rw [log_exp] at hlog
  exact hJ.trans hlog

/-- One-sided entropic variation averaged over the actual past.
The reference row is fixed by the initial data. -/
theorem kl_variation_mean {α β : Type*} [Fintype α] [Fintype β]
    {P : α → ℝ} {w : α → β → ℝ} {q : β → ℝ}
    (hP : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1)
    (hw : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a, ∑ b, w a b = 1)
    (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1)
    (hwq : ∀ a, absoluteContinuous (w a) q)
    (f : α → β → ℝ) {V : ℝ}
    (hmgf : ∀ b, expectation P (fun a => exp (f a b)) ≤ exp V) :
    expectation P (fun a => expectation (w a) (f a)) ≤
      expectation P (fun a => kl (w a) q) + V := by
  calc
    expectation P (fun a => expectation (w a) (f a)) ≤
        expectation P (fun a => kl (w a) q + log (∑ b, q b * exp (f a b))) :=
      expectation_mono hP (fun a => kl_variation (hw a) hq (hw1 a) hq1 (hwq a) (f a))
    _ = expectation P (fun a => kl (w a) q) +
        expectation P (fun a => log (∑ b, q b * exp (f a b))) := expectation_add _ _ _
    _ ≤ expectation P (fun a => kl (w a) q) + V :=
      add_le_add le_rfl (log_partition_mean_le hP hP1 hq hq1 f hmgf)

/-- The two-sided DV adapter for Propositions.
The MGF bounds are under P, the past is also integrated under P,
and `q` is a fixed reference row.
-/
theorem kl_innovation_mean_abs {α β : Type*} [Fintype α] [Fintype β]
    {P : α → ℝ} {w : α → β → ℝ} {q : β → ℝ}
    (hP : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1)
    (hw : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a, ∑ b, w a b = 1)
    (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1)
    (hwq : ∀ a, absoluteContinuous (w a) q)
    (T : α → β → ℝ) {θ V : ℝ} (hθ : 0 < θ)
    (hmean : ∀ b, expectation P (fun a => T a b) = 0)
    (hplus : ∀ b, expectation P (fun a => exp (θ * T a b)) ≤ exp V)
    (hminus : ∀ b, expectation P (fun a => exp (-θ * T a b)) ≤ exp V) :
    |expectation P (fun a => ∑ b, (w a b - q b) * T a b)| ≤
      (expectation P (fun a => kl (w a) q) + V) / θ := by
  have hqzero : expectation P (fun a => expectation q (T a)) = 0 := by
    rw [expectation_comm]
    simp_rw [hmean]
    exact expectation_zero q
  have he : expectation P (fun a => ∑ b, (w a b - q b) * T a b) =
      expectation P (fun a => expectation (w a) (T a)) := by
    simp only [sub_mul, sum_sub_distrib]
    change expectation P (fun a => expectation (w a) (T a) - expectation q (T a)) = _
    rw [expectation_sub, hqzero, sub_zero]
  rw [he]
  have hscale (c : ℝ) :
      expectation P (fun a => expectation (w a) (fun b => c * T a b)) =
      c * expectation P (fun a => expectation (w a) (T a)) := by
    simp_rw [expectation_const_mul]
  have hp := kl_variation_mean hP hP1 hw hw1 hq hq1 hwq
    (fun a b => θ * T a b) hplus
  have hm := kl_variation_mean hP hP1 hw hw1 hq hq1 hwq
    (fun a b => -θ * T a b) hminus
  rw [hscale] at hp hm
  rw [abs_le]
  constructor
  · apply (neg_le_iff_add_nonneg).2
    have h := (le_div_iff₀ hθ).2 (show
      -expectation P (fun a => expectation (w a) (T a)) * θ ≤
        expectation P (fun a => kl (w a) q) + V by nlinarith [hm])
    linarith
  · apply (le_div_iff₀ hθ).2
    nlinarith [hp]

end LambertDigits.Probability
