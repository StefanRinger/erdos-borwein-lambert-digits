import LambertDigits.Foundations.Analytic.RealCellFieldMarginals
import LambertDigits.Foundations.Analytic.RealCellProtocol
import LambertDigits.Foundations.Analytic.ArbitraryCouplingRecordLoss

/-! The actual cell member mask inherits its loss bound from the true
Ecap marginal and the original real arithmetic bad event. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

/-- Paper: lem:coverage (Lemma F.18), loss of the actual Ecap cell mask under every full-field coupling.
-/
theorem realCellMaskLoss {Ω : Type*} {a D r L J H : ℕ}
    {angle μ N : ℝ} {vbar c : ℤ}
    (data : MStarDataDiv a) (P : Finset ℕ)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D))
    (ha : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hLJ : L ≤ J) (hr : r ∈ Ioc (D / 2) D)
    (hS : ∀ p ∈ data.S₀, p ≤ D) (L0 : ℕ)
    (p : Ω → ℝ) (hp : HasSum p 1)
    (W : Ω → (↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D))
    (hW : ∀ w, weightedPushforward p W w =
      (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).law
        (Pisot.signedPaperRemainderField data D P (LambertDigits.Foundations.Entropy.frameworkModulus D)
          (realCellReadWindow D J) s.val) w)
    (i : Fin (cellWindowLength angle μ vbar H c))
    (hi : i ∈ realCellBase D r s.val angle μ vbar H c) :
    weightedEventMass p
      {ω | i ∉ realCellMembers data s.val ha hμ hv0 hvμ hH hLJ (W ω) L0 hr hc} ≤
      (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).expectation
        (fun n => if paperMembershipBad data D P vbar L0
          (signedArithmeticValue n (activeRowsOffset r s.val
            (realCellPosition angle μ vbar H c i))) then (1 : ℝ) else 0) := by
  have hR := (realCellBaseIffSignedRough ha hμ hv0 hvμ hH hc D r s.val i).mp hi
  have hsource (n : ℕ) (hn : n ∈ probe N (LambertDigits.Foundations.Entropy.frameworkModulus D) s) :=
    realCellSourceBounds s ha hμ hv0 hvμ hH hc hLJ hr hN hn i
  have hcoord := realCellRemainderCoordinateLaw data P hN s ha hμ hv0 hvμ hH hc hLJ hr p hp W hW i
  have h := arbitraryCouplingSignedRecordMemberLoss data P hr hN s
    (realCellPosition angle μ vbar H c i) vbar L0 hS hR
    (fun n hn => (hsource n hn).1) (fun n hn => (hsource n hn).2)
    p hp (fun ω => W ω (realCellPhysicalSite s.val ha hμ hv0 hvμ hH hc hLJ hr i)) hcoord
  simpa only [realCellMembersIff] using h

end
end LambertDigits.Foundations.Analytic
