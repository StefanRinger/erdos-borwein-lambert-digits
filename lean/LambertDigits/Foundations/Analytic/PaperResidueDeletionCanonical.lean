import LambertDigits.Foundations.Analytic.PaperResidueDeletionPhased
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QuantitativeFinalWindows
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PaddingBinCount
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.NumericalBins

/-! Canonical specialization of the full-rho deletion theorem. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

/-- Paper: as:deletion, canonical eta, K and real bin windows
under the printed logarithmic source budget.
-/
theorem paperResidueDeletionCanonical :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (W : ℝ), 10 ≤ W → ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let K := Real.exp (4 * (J : ℝ))
      let bins := paddingBinIndices L η
      let eligible := numericalBinEligible L η
      ∀ (h M B : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (rmod : ℕ) [NeZero rmod] (hcop : ∀ p ∈ data.P ∪ data.Q, rmod.Coprime p),
      (rmod : ℝ) ≤ Real.exp L →
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (ninput : ℤ → ℕ) (literal : ∀ j, Fin (ninput j) → Fin (Fintype.card ↥(data.P ∪ data.Q)+1) × ℤ)
        (circuits : ∀ j, AC0Circuit (ninput j)),
      (∀ j ∈ bins, (circuits j).depth ≤ 6 ∧
        ((circuits j).size : ℝ) ≤ Real.exp (L ^ 3)) →
      ∀ (bad : ℤ → ℤ → Prop),
      (∀ j ∈ bins, ∀ n, (circuits j).eval
        (fun i => decide ((progressionPrimeModuli data rmod (literal j i).1 : ℤ) ∣ n + (literal j i).2)) =
          true ↔ bad j n) →
      (∀ j ∈ bins, (progressionPrimeLaw data hB rmod).probability
        (fun x => bad j (progressionPrimeOrigin data rmod hcop x)) ≤
          Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) →
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let R := boundedPaddingDivisors data.Q ⌊100 * Real.log L⌋₊
      ∀ (x : ℝ), 0 < x → L ^ A ≤ Real.log x →
      let T := fun j : ℤ => x * Real.exp ((j : ℝ) * η)
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      ∀ (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ),
      (∑ j ∈ bins, ‖phasedRawBin P R (eligible j) f g ℓ b h (T j) -
        paperFreeRetainedPhasedBin P R data.Q η L K W eligible bad j f g ℓ b h (T j)‖) /
        (paddingTiltNormalizer data.Q * ∏ j, primeHarmonicMass (P j)) ≤
      2 * ((2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
        2 * Real.exp (-L ^ (9 / 10 : ℝ))) := by
  obtain ⟨A, hA, C, hC, hbound⟩ := paperResidueDeletionPhased
  refine ⟨A, hA, C, hC, ?_⟩
  intro W hW
  have hWpos : 0 < W := by linarith
  have hWone : 1 ≤ W := by linarith
  filter_upwards [hbound W 3 hW (by norm_num),
    eventually_quantitative_final_windows W hWpos,
    eventually_ge_atTop (101 : ℝ)] with L hb hw hlarge
  try dsimp only
  intro h M B data hP hQ hB rmod _ hcop hmod hpool hBL ninput literal circuits hc bad hbad hprob
  try dsimp only
  intro x hx hxlog f g hf hg ℓ _ b
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let K := Real.exp (4 * (J : ℝ))
  let bins := paddingBinIndices L η
  let eligible := numericalBinEligible L η
  let T := fun j : ℤ => x * Real.exp ((j : ℝ) * η)
  have hxexp : Real.exp (L ^ A) ≤ x := by
    simpa only [Real.exp_log hx] using Real.exp_le_exp.mpr hxlog
  have hwindow := (hw.2.2.2.2 A hA x hxexp).2
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
  have hK : 0 < K := Real.exp_pos _
  have hbins : (bins.card : ℝ) ≤ Real.exp (3 * Real.log L) :=
    paddingBinIndices_card_polynomial L W hlarge hWone
  have hbin : ∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (Real.log d) j q := by
    intro j _ d q he
    exact numericalBinEligible_bin L η j d q he
  exact hb h M B data hP hQ hB rmod hcop hmod hpool hBL bins hbins ninput literal circuits hc
    bad hbad hprob η K hη hηone hK eligible hbin T
    (fun j _ => mul_pos hx (Real.exp_pos _)) hwindow f g hf hg ℓ b

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperResidueDeletionCanonical
