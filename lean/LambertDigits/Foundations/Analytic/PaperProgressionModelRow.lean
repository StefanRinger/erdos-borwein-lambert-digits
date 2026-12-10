import LambertDigits.Foundations.Analytic.PaperFreeRareRow
import LambertDigits.Foundations.Analytic.ProgressionShiftedRow

/-! Rare row decay for the full selected-prime and progression product law. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

/-- Paper: as:deletion, the unrestricted positive row
majorant is unchanged when the common origin also carries a free progression residue.
-/
theorem progressionPrimeRowMajorant {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (ℓ : ℕ) [NeZero ℓ]
    (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p)
    (P : Fin J → Finset ℕ) (hP : ∀ j, P j ⊆ data.P)
    (x : (↥(data.P ∪ data.Q) → Fin B) × ZMod ℓ) :
    primeRowMajorant P data.Q (progressionPrimeOrigin data ℓ hℓ x) =
      primeRowMajorant P data.Q (data.residueOrigin x.1) := by
  have hp (p : ↥(data.P ∪ data.Q)) :
      (progressionPrimeOrigin data ℓ hℓ x : ZMod p.val) =
        (data.residueOrigin x.1 : ZMod p.val) :=
    (progressionPrimeOriginSpec data ℓ hℓ x p).trans (data.residueOrigin_spec x.1 p).symm
  unfold primeRowMajorant
  rw [actualPaddingWeight_residue_congr data.Q _ _ (fun p h => hp ⟨p,mem_union_right _ h⟩)]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [actualPaddingDegree_residue_congr (P j) _ _
    (fun p h => hp ⟨p,mem_union_left _ (hP j h)⟩)]

/-- Paper: as:deletion, arbitrary rare deletions may
depend on the independent progression residue, with the same exponential saving.
-/
theorem paperProgressionModelRow (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B : ℕ)
      (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
        (ℓ : ℕ) [NeZero ℓ] (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p) (bad : ℤ → Prop),
      (progressionPrimeLaw data hB ℓ).probability
        (fun x => bad (progressionPrimeOrigin data ℓ hℓ x)) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors
        (paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      ∀ A : ℝ, 0 ≤ A → A ≤ Real.exp (C * Real.log L) →
      A * (progressionPrimeLaw data hB ℓ).average (fun x =>
        freeDeletionPositiveRow D padding bad (progressionPrimeOrigin data ℓ hℓ x)) ≤
          Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [paperFreeRareRow W C hW hC, eventually_ge_atTop (1 : ℝ)]
    with L hb hL
  intro h M B data hp hq hB ℓ _ hℓ bad hbad D hD padding hpadding A hA hAcap
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
  let μ := progressionPrimeLaw data hB ℓ
  let ν := uniformFiniteLaw (ZMod ℓ)
  have hm := hb h M B data hp hq hB (ZMod ℓ) ν 0
    (fun x => bad (progressionPrimeOrigin data ℓ hℓ x)) hbad A hA hAcap
  simp only [add_zero] at hm
  have hsub (j : Fin (primeSupplyCount W L)) : P j ⊆ data.P := by
    rw [hp]
    exact paperCenteredPrimeBand_subset_pool _ W _ j
  have hrow (x : (↥(data.P ∪ data.Q) → Fin B) × ZMod ℓ) :
      freeDeletionPositiveRow D padding bad (progressionPrimeOrigin data ℓ hℓ x) ≤
      primeRowMajorant P data.Q (data.residueOrigin x.1) *
        if bad (progressionPrimeOrigin data ℓ hℓ x) then 1 else 0 := by
    calc
      _ ≤ primeRowMajorant P data.Q (progressionPrimeOrigin data ℓ hℓ x) *
          if bad (progressionPrimeOrigin data ℓ hℓ x) then 1 else 0 :=
        positive_rare_row_bound P (paperCenteredPrimeBands_prime _ W _)
          (paperCenteredPrimeBands_disjoint _ W _
            (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith))
          data.Q D data.primeQ hD padding hpadding (progressionPrimeOrigin data ℓ hℓ x) _
      _ = _ := by rw [progressionPrimeRowMajorant data ℓ hℓ P hsub x]
  exact (mul_le_mul_of_nonneg_left (μ.average_mono hrow) hA).trans hm

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.progressionPrimeRowMajorant
#print axioms LambertDigits.Foundations.Analytic.paperProgressionModelRow
