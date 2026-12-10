import LambertDigits.Foundations.Analytic.PaperFullDeletionReal

/-! Literal original C_j and its full-rho retained C_j° at real sources. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

/-- Paper: as:deletion, exactly the three printed
vertex factors, including the full uncut padding density.
-/
theorem paperFreeKeepLiteral {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ) (bad : ℤ → ℤ → Prop)
    (j : ℤ) (d : ℕ) (n : ℤ) :
    fullDeletionKeep P Q η c L K W bad j d n ↔
      actualPaddingDegreeCut Q L n ∧ integerPaddingBinMass Q n η (c d) j ≤ K / L ∧
        ¬bad j n ∧ (actualPaddingDegree (primeTuplePool P) n : ℝ) ≤ 6 * W * J := by
  rw [fullDeletionKeep, integerEdgeKeep, actualPaddingDensity_eq_integerBin]
  tauto

/-- Paper: as:deletion, C_j° is the original complex
numerical bin with exactly the full-rho survival factors at both endpoints.
-/
def paperFreeRetainedPhasedBin {J : ℕ} (P : Fin J → Finset ℕ) (R Q : Finset ℕ)
    (η L K W : ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop) (j : ℤ)
    (f g : ℕ → ℂ) (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ) (h : ℕ) (T : ℝ) : ℂ :=
  positivePrefix (fun n =>
    fullDeletionMaskedRetainedRow P R Q η (fun d => Real.log d) L K W eligible h
      (fun _ _ _ => True) bad j
      (fun d q z => (z : ZMod ℓ) = b * ((q * d : ℕ) : ZMod ℓ))
      (fun d q => dilationPhase f g (q * d))
      (fun z => f z.toNat) (fun z => g z.toNat) (n : ℤ)) ⌊T⌋₊ / (T : ℂ)

/-- Paper: as:deletion, the complete original complex
C_j/C_j° difference with the full sum of bin norms and unchanged real sources.
-/
theorem paperFreeDeletionPhased :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (W Cbins : ℝ), 10 ≤ W → 0 ≤ Cbins → ∀ᶠ L : ℝ in atTop,
      ∀ (h M B : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (bins : Finset ℤ), (bins.card : ℝ) ≤ Real.exp (Cbins * Real.log L) →
      ∀ (ninput : ℤ → ℕ) (literal : ∀ j, Fin (ninput j) → ↥(data.P ∪ data.Q) × ℤ)
        (circuits : ∀ j, AC0Circuit (ninput j)),
      (∀ j ∈ bins, (circuits j).depth ≤ 6 ∧
        ((circuits j).size : ℝ) ≤ Real.exp (L ^ 3)) →
      ∀ (bad : ℤ → ℤ → Prop),
      (∀ j ∈ bins, ∀ n, (circuits j).eval
        (fun i => decide (((literal j i).1.val : ℤ) ∣ n + (literal j i).2)) =
          true ↔ bad j n) →
      (∀ j ∈ bins, (data.residueLaw B hB).probability
        (fun x => bad j (data.residueOrigin x)) ≤
          Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) →
      ∀ (η K : ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let R := boundedPaddingDivisors data.Q ⌊100 * Real.log L⌋₊
      ∀ (T : ℤ → ℝ), (∀ j ∈ bins, 0 < T j) →
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (⌊T j⌋₊ : ℝ)) →
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      ∀ (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ),
      (∑ j ∈ bins, ‖phasedRawBin P R (eligible j) f g ℓ b h (T j) -
        paperFreeRetainedPhasedBin P R data.Q η L K W eligible bad j f g ℓ b h (T j)‖) /
        (paddingTiltNormalizer data.Q * ∏ j, primeHarmonicMass (P j)) ≤
      2 * ((2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
        2 * Real.exp (-L ^ (9 / 10 : ℝ))) := by
  obtain ⟨A, hA, C, hC, hbound⟩ := paperFullDeletionReal
  refine ⟨A, hA, C, hC, ?_⟩
  intro W Cbins hW hCbins
  filter_upwards [hbound W Cbins hW hCbins, eventually_ge_atTop (1 : ℝ)]
    with L hbound hL
  intro h M B data hP hQ hB hpool hBL bins hbins ninput literal circuits hc
    bad hbad hprob η K hη hηone hK eligible hbin
  dsimp only
  let J := primeSupplyCount W L
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
  let R := boundedPaddingDivisors data.Q ⌊100 * Real.log L⌋₊
  intro T hT hN f g hf hg ℓ _ b
  have hprime := paperCenteredPrimeBands_prime (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := paperCenteredPrimeBands_disjoint (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith)
  have hh := hbound h M B data hP hQ hB hpool hBL bins hbins ninput literal circuits hc
    bad hbad hprob η K hη hηone hK (fun d => Real.log d) eligible hbin
    (fun _ => 0) T hT hN (fun _ _ _ => True)
    (fun _ d q z => (z : ZMod ℓ) = b * ((q * d : ℕ) : ZMod ℓ))
    (fun _ d q => dilationPhase f g (q * d))
    (fun _ _ d _ q _ => dilationPhase_norm_le f g hf hg (q * d))
    (fun z => f z.toNat) (fun z => g z.toNat)
    (fun z => hf.1 z.toNat) (fun z => hg.1 z.toNat)
  simp only [zero_add] at hh
  have he (j : ℤ) := paperFreeUncutRealBinLiteral P hprime hdisjoint R (eligible j) f g ℓ b h (T j)
  dsimp only [P, R, J] at he
  simp_rw [he]
  exact hh

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperFreeKeepLiteral
#print axioms LambertDigits.Foundations.Analytic.paperFreeDeletionPhased
