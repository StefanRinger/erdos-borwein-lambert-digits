import LambertDigits.Pairs.Arithmetic.CountingSignedWindows
import LambertDigits.Pairs.Arithmetic.CountingSelectedLaws
import LambertDigits.Pairs.Arithmetic.CountingPhaseMixture

/-! # Complete marked counting laws and the original phase mixture -/
noncomputable section
open Finset Filter LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.NumberFields.Galois
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
Any actual injectively selected coordinates retain their joint law. -/
theorem selectedMarkedPhaseWeak (r R H : ℕ)
    (hr : 0 < r) (hR : 0 < R) (hH : 0 < H)
    {k : ℕ} (e : Fin k ↪ Fin ((2 * (r * H)) * ((c ^ r) ^ R)))
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0))
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t)) :
    Tendsto (fun Y => uniformCountLaw
      (LambertDigits.Binary.phasePositions (LambertDigits.Binary.phasePeriod r t) ψ.val Y)
      (fun m j => centeredMarkedCounts d r R H m (e j))) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution
        (fun j => centeredMarkedRates d r R H ψ.val (e j)))) :=
  selectedUniformPhaseCountsWeak (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t)
    ψ _ _ e hl (centeredPhaseCharacteristic d r R H hr hR hH hl hex ψ)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), signed-mean form. -/
theorem selectedMarkedPhaseWeakOfSignedMean (r R H : ℕ)
    (hr : 0 < r) (hR : 0 < R) (hH : 0 < H)
    {k : ℕ} (e : Fin k ↪ Fin ((2 * (r * H)) * ((c ^ r) ^ R)))
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hupper : limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) l ≤ 0)
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t)) :
    Tendsto (fun Y => uniformCountLaw
      (LambertDigits.Binary.phasePositions (LambertDigits.Binary.phasePeriod r t) ψ.val Y)
      (fun m j => centeredMarkedCounts d r R H m (e j))) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution
        (fun j => centeredMarkedRates d r R H ψ.val (e j)))) :=
  selectedUniformPhaseCountsWeak (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t)
    ψ _ _ e hl (centeredPhaseCharacteristicOfSignedMean d r R H hr hR hH hl hupper ψ)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
Without phase conditioning the actual uniform full sample has the equal
mixture of the original phase-dependent independent Poisson laws. -/
theorem selectedMarkedMixtureWeak (r R H : ℕ)
    (hr : 0 < r) (hR : 0 < R) (hH : 0 < H)
    {k : ℕ} (e : Fin k ↪ Fin ((2 * (r * H)) * ((c ^ r) ^ R)))
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0)) :
    Tendsto (fun Y => uniformCountLaw (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊)
      (fun m j => centeredMarkedCounts d r R H m (e j))) l
      (𝓝 (equalPhaseMixture (fun ψ : Fin (LambertDigits.Binary.phasePeriod r t) =>
        LambertDigits.Probability.poissonVectorDistribution
          (fun j => centeredMarkedRates d r R H ψ.val (e j))))) :=
  originalPhaseMixtureWeak (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t) hl _ _
    (selectedMarkedPhaseWeak d r R H hr hR hH e hl hex)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), signed-mean form. -/
theorem selectedMarkedMixtureWeakOfSignedMean (r R H : ℕ)
    (hr : 0 < r) (hR : 0 < R) (hH : 0 < H)
    {k : ℕ} (e : Fin k ↪ Fin ((2 * (r * H)) * ((c ^ r) ^ R)))
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hupper : limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) l ≤ 0) :
    Tendsto (fun Y => uniformCountLaw (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊)
      (fun m j => centeredMarkedCounts d r R H m (e j))) l
      (𝓝 (equalPhaseMixture (fun ψ : Fin (LambertDigits.Binary.phasePeriod r t) =>
        LambertDigits.Probability.poissonVectorDistribution
          (fun j => centeredMarkedRates d r R H ψ.val (e j))))) :=
  originalPhaseMixtureWeak (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t) hl _ _
    (selectedMarkedPhaseWeakOfSignedMean d r R H hr hR hH e hl hupper)

end LambertDigits.Pairs.Arithmetic
#print axioms LambertDigits.Pairs.Arithmetic.selectedMarkedPhaseWeak
#print axioms LambertDigits.Pairs.Arithmetic.selectedMarkedMixtureWeakOfSignedMean
