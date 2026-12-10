import LambertDigits.Foundations.Analytic.PaperBlockOverlap
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.BlockEndpointSum
noncomputable section
namespace LambertDigits.Foundations.Analytic
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
/-- Paper: as:directed, exact expansion on t+1,...,t+M.
-/
theorem paperDirectedBlockForm {E : Type*} [Fintype E] (r : E → ℕ)
    (F : E → ℤ → ℤ → ℂ)
    (hsupport : ∀ (e : E) (n m : ℤ), m ≠ n + r e → F e n m = 0) (M t : ℕ) :
    (∑ e : E, ∑ i : Fin M, ∑ j : Fin M,
      F e ((i.val : ℤ) + (t + 1 : ℕ)) ((j.val : ℤ) + (t + 1 : ℕ))) =
      paperEdgeBlockSum univ r (fun e n => F e n ((n : ℤ) + r e)) M t := by
  let g (i : ℕ) := ∑ e : E, if i + r e < M then
    F e ((i : ℤ) + (t + 1 : ℕ)) ((i : ℤ) + (t + 1 : ℕ) + r e) else 0
  calc
    _ = ∑ i : Fin M, ∑ e : E, ∑ j : Fin M,
        F e ((i.val : ℤ) + (t + 1 : ℕ)) ((j.val : ℤ) + (t + 1 : ℕ)) := sum_comm
    _ = ∑ i : Fin M, g i.val := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro e _
      exact block_supported_edge_sum M (r e) (t + 1 : ℕ) (F e) (hsupport e) i
    _ = ∑ i ∈ range M, g i := Fin.sum_univ_eq_sum_range g M
    _ = _ := by
      unfold paperEdgeBlockSum g
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro e _
      have he : i + r e < M ↔ i + 1 + r e ≤ M := by omega
      simp only [he, Nat.cast_add, Nat.cast_one]
      simp only [add_assoc, add_left_comm, add_comm]

/-- Paper: as:directed, exact directed prefix boundary.
-/
theorem paperDirectedBlockPrefixError {E : Type*} [Fintype E]
    (r : E → ℕ) (F : E → ℤ → ℤ → ℂ)
    (hsupport : ∀ (e : E) (n m : ℤ), m ≠ n + r e → F e n m = 0)
    (M R N : ℕ) (hM : 0 < M) (hN : 0 < N) (D : ℝ) (hD : 0 ≤ D)
    (hr : ∀ e, r e ≤ R)
    (hrow : ∀ n : ℕ, 0 < n → (∑ e : E, ‖F e n ((n : ℤ) + r e)‖) ≤ D) :
    ‖((∑ t ∈ range N, ∑ e : E, ∑ i : Fin M, ∑ j : Fin M,
        F e ((i.val : ℤ) + (t + 1 : ℕ)) ((j.val : ℤ) + (t + 1 : ℕ))) / (M : ℂ)) / (N : ℂ) -
      positivePrefix (fun n => ∑ e : E, F e n ((n : ℤ) + r e)) N / (N : ℂ)‖ ≤
        (R : ℝ) / M * D + 2 * (M : ℝ) / N * D := by
  have hb := paperEdgeBlockPrefixError univ r (fun e n => F e n ((n : ℤ) + r e))
    M R N hM hN D hD (fun e _ => hr e) hrow
  simpa only [paperDirectedBlockForm r F hsupport] using hb

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperDirectedBlockForm
#print axioms LambertDigits.Foundations.Analytic.paperDirectedBlockPrefixError
