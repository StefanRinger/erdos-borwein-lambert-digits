import LambertDigits.Foundations.Analytic.PaperFullDeletionComplex
import LambertDigits.Foundations.Analytic.PaperFullSourceDeletion

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Paper: as:deletion, the complete sum of bin norms is paid
by the original two positive source costs, including the exact +1 prefix convention.
-/
theorem fullDeletionComplexSourceSum {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → ℤ → Prop) (bins : Finset ℤ) (a : ℤ → ℤ) (N : ℤ → ℕ)
    (mask : ℤ → ℕ → ℕ → ℤ → Prop) (ξ : ℤ → ℕ → ℕ → ℂ)
    (hξ : ∀ j ∈ bins, ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R, ‖ξ j d q‖ ≤ 1)
    (F G : ℤ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1)
    :
    (∑ j ∈ bins, ‖positivePrefix (fun n => freeDeletionMaskedUncutRow P R (eligible j) h gate
        (mask j) (ξ j) F G (a j + n)) (N j) / (N j : ℂ) -
      positivePrefix (fun n => fullDeletionMaskedRetainedRow P R Q η c L K W eligible h gate
        bad j (mask j) (ξ j) F G (a j + n)) (N j) / (N j : ℂ)‖) ≤
      fullMaskSourceCost P Q R bins η c L K W eligible bad
        (fun j _ _ => a j + 1) (fun _ => 0) N +
      fullMaskSourceCost P Q R bins η c L K W eligible bad
        (fun j d q => a j + 1 + (h*q*d : ℕ)) (fun _ => 0) N := by
  have hb := fullDeletionComplexBinNormSum P hprime hdisjoint R Q η c L K W
    eligible h gate bad bins a N mask ξ hξ F G hF hG
  simpa only [fullMaskSourceCost, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    zero_add, add_assoc, add_comm, add_left_comm] using hb

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.fullDeletionComplexSourceSum
