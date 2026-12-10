import LambertDigits.Pairs.Arithmetic.CountingWindowWeak
import LambertDigits.Pairs.Arithmetic.SignedSourceWindows

/-! # The literal signed pair-mean criterion for joint counting laws -/
noncomputable section
open Finset Filter LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.NumberFields.Galois
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final criterion.
Positive parts can be omitted from the actual source-class mean excess. -/
theorem centeredPhaseCharacteristicOfSignedMean (r R H : ℕ)
    (hr : 0 < r) (hR : 0 < R) (hH : 0 < H)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hupper : limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) l ≤ 0)
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t))
    (θ : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ) :
    Tendsto (centeredMarkedPhaseMean d r R H ψ.val θ) l
      (𝓝 (poissonVectorCF (centeredMarkedRates d r R H ψ.val) θ)) := by
  obtain ⟨C₀, hC₀⟩ := exists_nat_ge ((d.initialExponent : ℝ) + d.C)
  let C := max C₀ (2 * t)
  have hC : (d.initialExponent : ℝ) + d.C ≤ C :=
    hC₀.trans (by exact_mod_cast le_max_left C₀ (2 * t))
  apply centeredPhaseCharacteristicOfSource d r C R H hr hH hl θ _ ψ
  exact jointSourceWindowsOfSignedMeanUpper d hr C R hR hC (le_max_right _ _) hl hupper
    (2 * (r * H)) (by positivity) (fun _ => θ)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final criterion.
The genuine conditional probability laws converge weakly from the
signed mean hypothesis on the same prescribed real scales. -/
theorem centeredMarkedPhaseWeakOfSignedMean (r R H : ℕ)
    (hr : 0 < r) (hR : 0 < R) (hH : 0 < H)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hupper : limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) l ≤ 0)
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t)) :
    Tendsto (centeredMarkedPhaseLaw d r R H ψ.val) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (centeredMarkedRates d r R H ψ.val))) :=
  centeredMarkedPhaseWeakOfCharacteristic d r R H hl ψ
    (centeredPhaseCharacteristicOfSignedMean d r R H hr hR hH hl hupper ψ)

end LambertDigits.Pairs.Arithmetic
#print axioms LambertDigits.Pairs.Arithmetic.centeredMarkedPhaseWeakOfSignedMean
