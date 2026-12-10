import LambertDigits.Foundations.Analytic.PaperRetainedMaskBridge
import LambertDigits.Foundations.Analytic.PaperFreeDeletionPhased

noncomputable section
open Finset LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Paper: as:parametric, the directed and deletion
arguments use exactly the same retained numerical bin at the real source T.
-/
theorem paperRetainedBinIdentity (h l : ℕ) [NeZero l] (b : ZMod l)
    (W L η : ℝ) (j : ℤ) (hj : j ∈ paddingBinIndices L η)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)) (hη : 0 < η)
    (f g : ℕ → ℂ) (T : ℝ) :
    paperDirectedBinValue h l b.val W L η j hh hL hW hshift
      (fun d q => dilationPhase f g (q*d))
      (fun z => f z.toNat) (fun z => g z.toNat) T =
    paperFreeRetainedPhasedBin
      (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))
      (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
      (truncatedPaddingSupply L) η L (Real.exp (4*primeSupplyCount W L)) W
      (numericalBinEligible L η)
      (paperBinWitnessBad h W L η hh hL hW hshift)
      j f g l b h T := by
  let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)
  let Q := truncatedPaddingSupply L
  let R := boundedPaddingDivisors Q ⌊100*Real.log L⌋₊
  have hD (d : ℕ) (hd : d ∈ primeTupleDivisors P) : 0 < d :=
    (literalPaperTupleDivisorLogBound
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) hW
      (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL) hd).1
  have hR (q : ℕ) (hq : q ∈ R) : 0 < q :=
    retainedPrimeDivisor_pos Q (fun _ hp => truncatedPaddingSupply_prime hp)
      (mem_filter.mp hq).1
  rw [paperDirectedBinEqFullDeletion h l b.val W L η j hh hL hW hshift hη]
  unfold paperFreeRetainedPhasedBin
  congr 1
  unfold positivePrefix
  apply sum_congr rfl
  intro n hn
  dsimp only
  rw [fullDeletionRowGateMask _ _ _ _ _ _ _ _ _ _ _ _ hh _ _ _ _ _ hD hR]
  simp only [ZMod.natCast_zmod_val]
  apply fullDeletionRowEligibleCongr
  intro d hd q hq
  exact paperBinPairActiveIffNumerical h W L η hh hL hW hshift j hj d q hd hq

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperRetainedBinIdentity
