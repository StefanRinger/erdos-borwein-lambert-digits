import LambertDigits.Binary.MultiplicationWindowSums
import LambertDigits.Binary.MultiplicationRates

/-! The same concrete decoder aggregates the actual Poisson rates. -/

noncomputable section
open Finset
open scoped BigOperators Classical NNReal

namespace LambertDigits.Binary.MultiplicationWindow
open FiniteEncoding MultiplicationMarks MarkWindowTransport
set_option backward.isDefEq.respectTransparency false

variable {c r t k K : ℕ} (d : GeneralLocalData (c ^ t))
variable {sites T : Finset ℕ} (hr : 0 < r) (ht : 0 < t)
variable (hS : d.S₀ ⊆ T) (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
variable (hprime : ∀ p ∈ T, Nat.Prime p) (hK : k + exponentBudget r ≤ K)

def binaryRates (J : Finset ℤ) (ψ : ℕ) (x : BinaryIndex T K r t J) : ℂ :=
  if Int.ModEq (t : ℤ) ((r : ℤ) * ψ + x.1.val) x.2.2.val then
    (t : ℂ) * (finiteProxyDensity (d.enlargeExceptional T hS hprime) T K t x.2 : ℂ)
  else 0

theorem classContribution_binaryRates (J : Finset ℤ) (ψ : ℕ)
    (v : OriginalIndex sites d.S₀ k r t J) (β : AuxiliaryLabel T K t) :
    classContribution sites d.S₀ T k K r t ht J v β (binaryRates d hS hprime J ψ) =
    if decodedOriginalClass sites d.S₀ T k K r t ht v.2.2 β then
      (if Int.ModEq (t : ℤ) ((v.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + v.1.val))
        (-(r : ℤ) * v.2.2.2.val) then
        (t : ℂ) * (finiteProxyDensity (d.enlargeExceptional T hS hprime) T K t β : ℂ)
       else 0)
    else 0 := by
  by_cases hdec : decodedOriginalClass sites d.S₀ T k K r t ht v.2.2 β
  · rw [if_pos hdec]
    obtain ⟨κ, hκ⟩ := hdec
    simp only [classContribution, hκ, Option.elim_some, if_true]
    change (if Int.ModEq (t : ℤ)
      ((r : ℤ) * ψ + ((r : ℤ) * v.1.val - v.2.1.val - (t : ℤ) * κ.val)) β.2.val
      then (t : ℂ) * (finiteProxyDensity (d.enlargeExceptional T hS hprime) T K t β : ℂ)
      else 0) = _
    simp only [multipliedClassDecoder_phase_iff ht β v.2.2 κ hκ ψ v.1.val v.2.1]
  · rw [if_neg hdec]
    cases hc : multipliedClassDecoder sites d.S₀ T k K r t ht β with
    | none => simp only [classContribution, hc, Option.elim_none]
    | some w =>
        have hw : w.1 ≠ v.2.2 := by
          intro he
          apply hdec
          refine ⟨w.2, ?_⟩
          rw [hc]
          exact congrArg some (Prod.ext he rfl)
        simp only [classContribution, hc, Option.elim_some, hw, if_false]

include hr hsub hrsub hK in
theorem decodedRate_eq_finiteProxyRate (J : Finset ℤ) (ψ : ℕ)
    (v : OriginalIndex sites d.S₀ k r t J) :
    decodedRate (windowDecoder sites d.S₀ T k K r t ht J)
      (binaryRates d hS hprime J ψ) v =
      (finiteProxyRate d sites k ψ v.1.val v.2.1 v.2.2 : ℂ) := by
  have hs : decodedRate (windowDecoder sites d.S₀ T k K r t ht J)
      (binaryRates d hS hprime J ψ) v =
      ∑ β : AuxiliaryLabel T K t, classContribution sites d.S₀ T k K r t ht J v β
        (binaryRates d hS hprime J ψ) := by
    unfold decodedRate
    convert windowDecoder_sum_eq_classes sites d.S₀ T k K r t ht hr J v
      (binaryRates d hS hprime J ψ) using 1
    apply sum_congr rfl
    intro x hx
    by_cases he : windowDecoder sites d.S₀ T k K r t ht J x = some v <;> simp [he]
  rw [hs]
  simp only [classContribution_binaryRates d ht hS hprime J ψ v]
  rw [← sum_filter]
  by_cases hc : Int.ModEq (t : ℤ)
      ((v.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + v.1.val)) (-(r : ℤ) * v.2.2.2.val)
  · simp only [hc, if_true, finiteProxyRate]
    rw [← mul_sum]
    have hd := multiplied_finiteProxyDensity_sum d hr ht hS hsub hrsub hprime hK v.2.2
    have hdC := congrArg (fun x : ℝ => (x : ℂ)) hd
    push_cast at hdC
    rw [hdC]
    rw [Real.coe_toNNReal _ (mul_nonneg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (finiteProxyDensity_nonneg _ _ _ _ _))]
    push_cast
    ring
  · simp only [hc, if_false, sum_const_zero, finiteProxyRate, NNReal.coe_zero,
      Complex.ofReal_zero]

#print axioms classContribution_binaryRates
#print axioms decodedRate_eq_finiteProxyRate

end LambertDigits.Binary.MultiplicationWindow
