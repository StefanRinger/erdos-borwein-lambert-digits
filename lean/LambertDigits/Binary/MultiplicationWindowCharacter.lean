import LambertDigits.Binary.MultiplicationWindowCount
import LambertDigits.Binary.MultiplicationWindowRates
import LambertDigits.Binary.ProxyFiniteWindow

/-! Exact transport of both sides of the finite characteristic law. -/

noncomputable section
open Finset
open scoped BigOperators Classical NNReal

namespace LambertDigits.Binary.MultiplicationWindow
set_option backward.isDefEq.respectTransparency false
open FiniteEncoding MultiplicationMarks MarkWindowTransport
open ProxyFiniteWindow LambertDigits.Digits.Laws

def windowTheta (sites S₀ T : Finset ℕ) (k K r t : ℕ) (ht : 0 < t)
    (J : Finset ℤ) (θ : OriginalIndex sites S₀ k r t J → ℝ)
    (z : offsetSet J r t) (β : AuxiliaryLabel T K t) : ℝ :=
  decoderWeight (windowDecoder sites S₀ T k K r t ht J) θ (z, β)

variable {c r t k K : ℕ} (d : GeneralLocalData (c ^ t))
variable {sites T : Finset ℕ} (hr : 0 < r) (ht : 0 < t)
variable (hS : d.S₀ ⊆ T) (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
variable (hprime : ∀ p ∈ T, Nat.Prime p) (hK : k + exponentBudget r ≤ K)

include hr hsub hrsub hK in
theorem finsetTest_windowTheta (J : Finset ℤ)
    (θ : J → Fin r → FiniteProxyLabel d sites k (phasePeriod r t) → ℝ) (m : ℕ) :
    finsetTest (d.enlargeExceptional T hS hprime) T K ht (offsetSet J r t)
      (windowTheta sites d.S₀ T k K r t ht J (fun v => θ v.1 v.2.1 v.2.2)) (r * m) =
      phaseChar (finiteProxyWindowArgument d sites k J θ m) := by
  have hh := decoder_character (windowDecoder sites d.S₀ T k K r t ht J)
    (fun v => θ v.1 v.2.1 v.2.2) (binaryCounts d ht hS hprime J (r * m))
  simp only [decodedCount_eq_finiteProxyCount d hr ht hS hsub hrsub hprime hK J m] at hh
  simp only [finsetTest, finiteProxyWindowArgument, Fintype.sum_prod_type,
    binaryCounts, windowTheta] at hh ⊢
  convert hh using 1 <;> congr 1

include hr hsub hrsub hK in
theorem finsetLimit_windowTheta (J : Finset ℤ)
    (θ : J → Fin r → FiniteProxyLabel d sites k (phasePeriod r t) → ℝ) (ψ : ℕ) :
    finsetLimit (d.enlargeExceptional T hS hprime) T K (offsetSet J r t)
      (windowTheta sites d.S₀ T k K r t ht J (fun v => θ v.1 v.2.1 v.2.2)) (r * ψ) =
      finiteProxyWindowLimit d sites k ψ J θ := by
  have hh := decoder_poisson_exponential (windowDecoder sites d.S₀ T k K r t ht J)
    (fun v => θ v.1 v.2.1 v.2.2) (binaryRates d hS hprime J ψ)
  simp only [decodedRate_eq_finiteProxyRate d hr ht hS hsub hrsub hprime hK J ψ] at hh
  simp only [finsetLimit, finiteProxyWindowLimit, Fintype.sum_prod_type,
    binaryRates, windowTheta, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast] at hh ⊢
  convert hh using 1 <;> congr 1

#print axioms finsetTest_windowTheta
#print axioms finsetLimit_windowTheta

end LambertDigits.Binary.MultiplicationWindow
