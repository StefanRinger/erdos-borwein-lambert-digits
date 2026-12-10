import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.BlockTesting

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-- Paper: as:directed, the two-vector operator bound with the arithmetic mean of the two squared norms.
-/
theorem norm_inner_operator_bilinear_le {V : Type*} [Fintype V]
    (T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (v w : EuclideanSpace ℂ V) :
    ‖inner ℂ v (T w)‖ ≤ ‖T‖ * ((‖v‖ ^ 2 + ‖w‖ ^ 2) / 2) := by
  calc
    _ ≤ ‖v‖ * ‖T w‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg _)
    _ = ‖T‖ * (‖v‖ * ‖w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖v‖ - ‖w‖)])
      (norm_nonneg _)

/-- Paper: as:directed, bilinear averaging over the exceptional operator blocks, with no factor loss from the two test vectors.
-/
theorem FiniteLaw.average_operator_bilinear_test {Ω V : Type*} [Fintype Ω] [Fintype V]
    (μ : FiniteLaw Ω) (T : Ω → EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (v w : Ω → EuclideanSpace ℂ V) (B D Z δ : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hv : μ.average (fun x => ‖v x‖ ^ 2) ≤ Z)
    (hw : μ.average (fun x => ‖w x‖ ^ 2) ≤ Z)
    (hbad : μ.probability (fun x => B < ‖T x‖) ≤ δ)
    (hbound : ∀ x, B < ‖T x‖ → ‖inner ℂ (v x) (T x (w x))‖ ≤ D) :
    μ.average (fun x => ‖inner ℂ (v x) (T x (w x))‖) ≤ B * Z + D * δ := by
  have hmid : μ.average (fun x => (‖v x‖ ^ 2 + ‖w x‖ ^ 2) / 2) ≤ Z := by
    have he : μ.average (fun x => (‖v x‖ ^ 2 + ‖w x‖ ^ 2) / 2) =
        (μ.average (fun x => ‖v x‖ ^ 2) + μ.average (fun x => ‖w x‖ ^ 2)) / 2 := by
      unfold FiniteLaw.average
      calc
        _ = ∑ x, (μ.weight x * ‖v x‖ ^ 2 + μ.weight x * ‖w x‖ ^ 2) / 2 := by
          apply sum_congr rfl
          intro x _
          ring
        _ = _ := by rw [← sum_div, sum_add_distrib]
    rw [he]
    linarith
  have hp (x : Ω) : ‖inner ℂ (v x) (T x (w x))‖ ≤
      B * ((‖v x‖ ^ 2 + ‖w x‖ ^ 2) / 2) +
        D * (if B < ‖T x‖ then 1 else 0) := by
    have hn : 0 ≤ (‖v x‖ ^ 2 + ‖w x‖ ^ 2) / 2 := by positivity
    by_cases hx : B < ‖T x‖
    · rw [ite_eq_left hx, mul_one]
      exact (hbound x hx).trans (le_add_of_nonneg_left (mul_nonneg hB hn))
    · rw [ite_eq_right hx, mul_zero, add_zero]
      exact (norm_inner_operator_bilinear_le (T x) (v x) (w x)).trans
        (mul_le_mul_of_nonneg_right (le_of_not_gt hx) hn)
  calc
    _ ≤ μ.average (fun x => B * ((‖v x‖ ^ 2 + ‖w x‖ ^ 2) / 2) +
        D * (if B < ‖T x‖ then 1 else 0)) := μ.average_mono hp
    _ = B * μ.average (fun x => (‖v x‖ ^ 2 + ‖w x‖ ^ 2) / 2) +
        D * μ.probability (fun x => B < ‖T x‖) := by
      simp only [FiniteLaw.average, FiniteLaw.probability, mul_add, sum_add_distrib]
      congr 1 <;> rw [mul_sum] <;> apply sum_congr rfl <;> intro x _ <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmid hB)
      (mul_le_mul_of_nonneg_left hbad hD)

end LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
#print axioms LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.norm_inner_operator_bilinear_le
#print axioms LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.FiniteLaw.average_operator_bilinear_test
