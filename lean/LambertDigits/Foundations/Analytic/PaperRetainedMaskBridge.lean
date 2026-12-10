import LambertDigits.Foundations.Analytic.PaperNumericalBinBridge
import LambertDigits.Foundations.Analytic.PaperRetainedRowBridge

noncomputable section
open Finset LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Paper: as:parametric, the original progression
restriction may be carried by the numerical mask or by the symmetric edge gate.
-/
theorem fullDeletionRowGateMask {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ→ℝ) (L K W : ℝ)
    (eligible : ℤ→ℕ→ℕ→Prop) (h ℓ b : ℕ) (hh : 0<h)
    (bad : ℤ→ℤ→Prop) (j : ℤ) (ξ : ℕ→ℕ→ℂ) (F G : ℤ→ℂ)
    (hD : ∀d∈primeTupleDivisors P,0<d) (hR : ∀q∈R,0<q) (n : ℤ) :
    fullDeletionMaskedRetainedRow P R Q η c L K W eligible h
      (progressionEdgeGate h ℓ b) bad j (fun _ _ _ => True) ξ F G n =
    fullDeletionMaskedRetainedRow P R Q η c L K W eligible h
      (fun _ _ _ => True) bad j
      (fun d q z => (z:ZMod ℓ)=(b:ZMod ℓ)*((q*d:ℕ):ZMod ℓ)) ξ F G n := by
  unfold fullDeletionMaskedRetainedRow
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro q hq
  simp only [ite_true,fullDeletionRetainedEdge,uncutNumericalEdge,
    paperProgressionGateIffMask h ℓ b d q hh (hD d hd) (hR q hq) n,true_and]
  by_cases hp : (n:ZMod ℓ)=(b:ZMod ℓ)*((q*d:ℕ):ZMod ℓ)
  all_goals
    by_cases hn : fullDeletionKeep P Q η c L K W bad j d n
    all_goals
      by_cases hm : fullDeletionKeep P Q η c L K W bad j d (n+(h*q*d:ℕ))
      all_goals simp only [hp,hn,hm,ite_true,ite_false,true_and,false_and,
        and_false,mul_zero,zero_mul]

/-- Paper: as:parametric, pairwise equal numerical
eligibility leaves the same full-rho retained row exactly unchanged.
-/
theorem fullDeletionRowEligibleCongr {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ→ℝ) (L K W : ℝ)
    (eligible₁ eligible₂ : ℤ→ℕ→ℕ→Prop) (h : ℕ) (gate : ℕ→ℤ→ℤ→Prop)
    (bad : ℤ→ℤ→Prop) (j : ℤ) (mask : ℕ→ℕ→ℤ→Prop)
    (ξ : ℕ→ℕ→ℂ) (F G : ℤ→ℂ) (n : ℤ)
    (he : ∀d∈primeTupleDivisors P,∀q∈R,eligible₁ j d q ↔ eligible₂ j d q) :
    fullDeletionMaskedRetainedRow P R Q η c L K W eligible₁ h gate bad j mask ξ F G n =
    fullDeletionMaskedRetainedRow P R Q η c L K W eligible₂ h gate bad j mask ξ F G n := by
  unfold fullDeletionMaskedRetainedRow
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro q hq
  simp only [fullDeletionRetainedEdge,uncutNumericalEdge,he d hd q hq]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.fullDeletionRowGateMask
#print axioms LambertDigits.Foundations.Analytic.fullDeletionRowEligibleCongr
