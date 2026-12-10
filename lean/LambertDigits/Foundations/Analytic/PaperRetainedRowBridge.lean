import LambertDigits.Foundations.Analytic.PaperRetainedEdgeBridge

noncomputable section
open Finset LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Paper: as:parametric, finite numerical reindexing
keeps every arbitrary complex tuple-padding coefficient exactly once.
-/
theorem tuplePaddingSumNumericalPhased {J : ℕ} (P : Fin J → Finset ℕ)
    (hp : ∀j,∀p∈P j,p.Prime)
    (hd : ∀j k,k≠j → Disjoint (P j) (P k)) (R : Finset ℕ)
    (F : ℕ→ℕ→ℂ) :
    (∑ e : ((i : Fin J)→P i) × R, F (∏i,(e.1 i).val) e.2.val) =
      ∑d∈primeTupleDivisors P,∑q∈R,F d q := by
  rw [Fintype.sum_prod_type, primeTupleDivisors, sum_image]
  · apply sum_congr rfl
    intro d _
    exact sum_coe_sort R (fun q => F (∏i,(d i).val) q)
  · intro d _ e _ hde
    exact primeTuple_injective hp hd hde

/-- Paper: as:parametric, as:deletion and as:directed (Proposition,
Lemmas), the same complete retained row occurs in both estimates.
-/
theorem paperDirectedRowEqFullDeletion (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (hη : 0<η) (ξ : ℕ→ℕ→ℂ) (F G : ℤ→ℂ) (n : ℤ) (hn : 0 < n) :
    (∑e : paperDirectedEdges W L,
      paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n
        (n+paperDirectedStep h W L η j hh hL hW hshift e)) =
      fullDeletionMaskedRetainedRow
        (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))
        (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
        (truncatedPaddingSupply L) η (fun d => Real.log d) L
        (Real.exp (4*primeSupplyCount W L)) W
        (paperBinPairActive h W L η hh hL hW hshift) h (progressionEdgeGate h l b)
        (paperBinWitnessBad h W L η hh hL hW hshift) j (fun _ _ _ => True) ξ F G n := by
  simp_rw [paperDirectedEdgeActiveStep]
  have he (e : paperDirectedEdges W L) := paperDirectedEdgeEqFullDeletion
    h l b W L η j hh hL hW hshift hη ξ F G e n
      (n+(h*e.2.val*graphTupleProduct W L e.1:ℕ)) hn
      (lt_of_lt_of_le hn (le_add_of_nonneg_right (by positivity)))
  simp_rw [he]
  simp only [fullDeletionMaskedRetainedRow, ite_true]
  exact tuplePaddingSumNumericalPhased
    (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))
    (paperCenteredPrimeBands_prime _ _ _)
    (paperCenteredPrimeBands_disjoint _ _ _
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW))
    (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
    (fun d q => ξ d q * (liouvilleUntwist F G n (n+(h*q*d:ℕ)) *
      fullDeletionRetainedEdge
        (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))
        (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
        (truncatedPaddingSupply L) η (fun d => Real.log d) L
        (Real.exp (4*primeSupplyCount W L)) W
        (paperBinPairActive h W L η hh hL hW hshift) h (progressionEdgeGate h l b)
        (paperBinWitnessBad h W L η hh hL hW hshift) j d q n (n+(h*q*d:ℕ))))

/-- Paper: as:parametric, as:deletion and as:directed (Proposition,
Lemmas), the actual retained C_j is identical over its real
source T and its unchanged real denominator.
-/
theorem paperDirectedBinEqFullDeletion (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (hη : 0<η) (ξ : ℕ→ℕ→ℂ) (F G : ℤ→ℂ) (T : ℝ) :
    paperDirectedBinValue h l b W L η j hh hL hW hshift ξ F G T =
      positivePrefix (fun n =>
        fullDeletionMaskedRetainedRow
          (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))
          (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
          (truncatedPaddingSupply L) η (fun d => Real.log d) L
          (Real.exp (4*primeSupplyCount W L)) W
          (paperBinPairActive h W L η hh hL hW hshift) h (progressionEdgeGate h l b)
          (paperBinWitnessBad h W L η hh hL hW hshift) j
          (fun _ _ _ => True) ξ F G (n:ℤ)) ⌊T⌋₊ / (T:ℂ) := by
  unfold paperDirectedBinValue
  congr 1
  unfold positivePrefix
  apply sum_congr rfl
  intro n hn
  exact paperDirectedRowEqFullDeletion h l b W L η j hh hL hW hshift
    hη ξ F G (n+1) (by positivity)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.tuplePaddingSumNumericalPhased
#print axioms LambertDigits.Foundations.Analytic.paperDirectedRowEqFullDeletion
#print axioms LambertDigits.Foundations.Analytic.paperDirectedBinEqFullDeletion
