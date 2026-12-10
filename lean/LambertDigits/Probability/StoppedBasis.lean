import LambertDigits.Probability.Prefixes

/-!
# The factorial identity for finite adapted Bernoulli increments

The auxiliary results explicitly contain the conditional-expectation
test identity. In the reading field it is established by
`innovation_test_null`, also for every predictable 0/1 mask.
This is the foundation of the suffix step in F3.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

private theorem E_congr {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    {f g : Ω → ℝ} (h : ∀ x, f x = g x) : expectation P f = expectation P g := by
  unfold expectation
  exact Finset.sum_congr rfl fun x _ => congrArg (fun t => P x * t) (h x)

private theorem E_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : Ω → ℝ) (f : ι → Ω → ℝ) :
    expectation P (fun x => ∑ i, f i x) = ∑ i, expectation P (f i) := by
  unfold expectation
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem E_constmul {Ω : Type*} [Fintype Ω]
    (P f : Ω → ℝ) (c : ℝ) :
    expectation P (fun x => c * f x) = c * expectation P f := by
  unfold expectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

variable {α : Type*} [Fintype α] {k : ℕ}

/-- Orthogonality of two distinct adapted innovations, from their predictable tests. -/
theorem innovation_orthogonal (P : (Fin k → α) → ℝ)
    (H R : Fin k → (Fin k → α) → ℝ)
    (hH : ∀ i, predictable (i.val + 1) (H i))
    (hR : ∀ i, predictable i.val (R i))
    (htest : ∀ i g, predictable i.val g →
      expectation P (fun x => g x * (H i x - R i x)) = 0)
    (i j : Fin k) (hij : i ≠ j) :
    expectation P (fun x => (H i x - R i x) * (H j x - R j x)) = 0 := by
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact htest j (fun x => H i x - R i x)
      (((hH i).mono (Nat.succ_le_of_lt hij)).sub ((hR i).mono (le_of_lt hij)))
  · rw [E_congr P (fun x => mul_comm (H i x - R i x) (H j x - R j x))]
    exact htest i (fun x => H j x - R j x)
      (((hH j).mono (Nat.succ_le_of_lt hji)).sub ((hR j).mono (le_of_lt hji)))

/-- Conditional Bernoulli variance, expressed only through finite expectations. -/
theorem innovation_square (P : (Fin k → α) → ℝ)
    (H R : Fin k → (Fin k → α) → ℝ)
    (hR : ∀ i, predictable i.val (R i))
    (htest : ∀ i g, predictable i.val g →
      expectation P (fun x => g x * (H i x - R i x)) = 0)
    (h01 : ∀ i x, H i x = 0 ∨ H i x = 1) (i : Fin k) :
    expectation P (fun x => (H i x - R i x) ^ 2) =
      expectation P (fun x => R i x - (R i x) ^ 2) := by
  have hmean : expectation P (fun x => H i x - R i x) = 0 := by
    simpa only [one_mul] using htest i (fun _ => 1) (predictable.constant _ _)
  have hcov := htest i (R i) (hR i)
  calc
    expectation P (fun x => (H i x - R i x) ^ 2) =
      expectation P (fun x => (H i x - R i x) - 2 * (R i x * (H i x - R i x)) +
        (R i x - (R i x) ^ 2)) := by
      apply E_congr
      intro x
      rcases h01 i x with h | h <;> rw [h] <;> ring
    _ = expectation P (fun x => R i x - (R i x) ^ 2) := by
      rw [expectation_add, expectation_sub, E_constmul, hmean, hcov]
      ring

/-- Martingale square identity, with no unbounded or asymptotic terms. -/
theorem innovation_sum_square (P : (Fin k → α) → ℝ)
    (H R : Fin k → (Fin k → α) → ℝ)
    (hH : ∀ i, predictable (i.val + 1) (H i))
    (hR : ∀ i, predictable i.val (R i))
    (htest : ∀ i g, predictable i.val g →
      expectation P (fun x => g x * (H i x - R i x)) = 0)
    (h01 : ∀ i x, H i x = 0 ∨ H i x = 1) :
    expectation P (fun x => (∑ i, (H i x - R i x)) ^ 2) =
      expectation P (fun x => ∑ i, (R i x - (R i x) ^ 2)) := by
  have hd : expectation P (fun x => (∑ i, (H i x - R i x)) ^ 2) =
      ∑ i, ∑ j, expectation P (fun x => (H i x - R i x) * (H j x - R j x)) := by
    calc
      expectation P (fun x => (∑ i, (H i x - R i x)) ^ 2) =
        expectation P (fun x => ∑ i, ∑ j, (H i x - R i x) * (H j x - R j x)) := by
        apply E_congr
        intro x
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ i, expectation P (fun x => ∑ j,
          (H i x - R i x) * (H j x - R j x)) := E_sum P _
      _ = ∑ i, ∑ j, expectation P (fun x => (H i x - R i x) * (H j x - R j x)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact E_sum P _
  rw [hd, E_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, expectation P (fun x => (H i x - R i x) * (H j x - R j x))) =
      expectation P (fun x => (H i x - R i x) ^ 2) := by
      rw [Finset.sum_eq_single i]
      · apply E_congr
        intro x
        ring
      · intro j _ hji
        exact innovation_orthogonal P H R hH hR htest i j hji.symm
      · simp
    _ = expectation P (fun x => R i x - (R i x) ^ 2) :=
      innovation_square P H R hR htest h01 i

/-- Equation `eq:inc-factorial` in a form with every scalar term still inside
its expectation. It applies unchanged to predictable suffix masks. -/
theorem factorial_identity (P : (Fin k → α) → ℝ)
    (H R : Fin k → (Fin k → α) → ℝ)
    (hH : ∀ i, predictable (i.val + 1) (H i))
    (hR : ∀ i, predictable i.val (R i))
    (htest : ∀ i g, predictable i.val g →
      expectation P (fun x => g x * (H i x - R i x)) = 0)
    (h01 : ∀ i x, H i x = 0 ∨ H i x = 1) (lam : ℝ) :
    expectation P (fun x => (∑ i, H i x) * ((∑ i, H i x) - 1) -
      2 * lam * (∑ i, H i x) + lam ^ 2 + ∑ i, (R i x) ^ 2) =
    expectation P (fun x => ((∑ i, R i x) - lam) ^ 2 +
      2 * (((∑ i, R i x) - lam) * ((∑ i, H i x) - ∑ i, R i x))) := by
  have hv := innovation_sum_square P H R hH hR htest h01
  have hm : expectation P (fun x => (∑ i, H i x) - ∑ i, R i x) = 0 := by
    simp only [← Finset.sum_sub_distrib]
    rw [E_sum]
    apply Finset.sum_eq_zero
    intro i _
    simpa only [one_mul] using htest i (fun _ => 1) (predictable.constant _ _)
  simp only [Finset.sum_sub_distrib] at hv
  have herr : expectation P (fun x => ((∑ i, H i x) - ∑ i, R i x) ^ 2 -
      (∑ i, H i x) + ∑ i, (R i x) ^ 2) = 0 := by
    rw [expectation_add, expectation_sub, hv, expectation_sub]
    rw [expectation_sub] at hm
    linarith
  calc
    expectation P (fun x => (∑ i, H i x) * ((∑ i, H i x) - 1) -
        2 * lam * (∑ i, H i x) + lam ^ 2 + ∑ i, (R i x) ^ 2) =
      expectation P (fun x => (((∑ i, R i x) - lam) ^ 2 +
        2 * (((∑ i, R i x) - lam) * ((∑ i, H i x) - ∑ i, R i x))) +
        (((∑ i, H i x) - ∑ i, R i x) ^ 2 -
          (∑ i, H i x) + ∑ i, (R i x) ^ 2)) := by
      apply E_congr
      intro x
      ring
    _ = _ := by rw [expectation_add, herr, add_zero]

end LambertDigits.Probability
