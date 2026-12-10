import LambertDigits.Additive.Model.Arithmetic
import LambertDigits.Additive.Model.FiberComparison

/-! # Lemma: the complete elementary truncation

The prime-power formula appears in `truncation_prime_pow`; here the
class conditions, constant bound, and two exact fiber comparisons are
combined. No tame nonvalue or Poisson theorem is assumed for this lemma.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

theorem intersection_class_tame {w : ℕ → ℕ} (hw : Class w) :
    ∀ P k : ℕ, 2 ≤ P → 1 ≤ k →
      Class (truncation w P k) ∧ tame (truncation w P k) := by
  intro P k _hP hk
  exact ⟨truncation_class hw P hk, truncation_tame w P k⟩

theorem truncation_lemma {w : ℕ → ℕ} (hw : Class w)
    (P k : ℕ) (_hP : 2 ≤ P) (hk : 1 ≤ k) :
    Class (truncation w P k) ∧
    (∀ p v : ℕ, p.Prime → 1 ≤ v →
      truncation w P k (p ^ v) ≤ intersectionConstant w P k) ∧
    tame (truncation w P k) ∧
    (∀ n : ℕ, n ≠ 0 → ¬ Wild P k n → w n = truncation w P k n) ∧
    (∀ x : ℝ, 1 ≤ x →
      (LambertDigits.Arithmetic.Model.prefixCount (Wild P k) x : ℝ) ≤ x * Delta P k) ∧
    (∀ Y : ℝ, 1 ≤ Y →
      (Vdyadic (truncation w P k) Y : ℝ) - 2 * Y * Delta P k ≤ (Vdyadic w Y : ℝ)) ∧
    (∀ x : ℝ, 1 ≤ x →
      (LambertDigits.Arithmetic.Model.prefixCount (fun m => H w m ≠ H (truncation w P k) m) x : ℝ) ≤
        2 * x * Delta P k) := by
  have hagree : ∀ n : ℕ, n ≠ 0 → ¬ Wild P k n →
      w n = truncation w P k n :=
    fun _ hn hgood => truncation_eq_of_not_wild hw P k hn hgood
  refine ⟨truncation_class hw P hk,
    (fun _ _ hp hv => truncation_prime_pow_le w P k hp hv),
    truncation_tame w P k, hagree, ?_, ?_, ?_⟩
  · intro x hx
    exact wild_prefix_count_le P k (by linarith)
  · intro Y hY
    exact Vdyadic_compare_of_agree_off_wild w (truncation w P k) P k hagree hY
  · intro x hx
    exact H_disagreement_prefix_le w (truncation w P k) P k hagree (by linarith)

#print axioms truncation_lemma

end LambertDigits.Additive.Model
