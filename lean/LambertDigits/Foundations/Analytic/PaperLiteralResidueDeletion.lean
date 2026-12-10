import LambertDigits.Foundations.Analytic.PaperResidueDeletionCanonical
import LambertDigits.Foundations.Analytic.PaperRetainedEdgeBridge
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperDeletion

/-! Free residue deletion on the exact canonical supplies of Appendix.
-/
noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:deletion, free translation-covariant deletion
including the actual progression residue, with all canonical supply and
coprimality conditions discharged from the printed bounds on h and ell.
-/
theorem paperLiteralResidueDeletion :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (W : ℝ) (hW : 10 ≤ W), ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hh : 0 < h) (hL : 1 ≤ L)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (ℓ : ℕ) [NeZero ℓ] (hlsmall : (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let K := Real.exp (4 * (J : ℝ))
      let bins := paddingBinIndices L η
      let eligible := numericalBinEligible L η
      let data := graphFamily h W L η 0 hh hL (by linarith : 1 ≤ W) hshift
      let hlocal := paperPrimeCanonicalExclusion h W L hh hL (by linarith : 1 ≤ W) hshift
      let hB := paperTraceFamily_residue_bound h W L (graphEligible L η 0)
        hL (by linarith : 1 ≤ W) hlocal
      let hcop := paperTraceFamily_coprime h W L (graphEligible L η 0)
        hL (by linarith : 1 ≤ W) hlocal ℓ (NeZero.pos ℓ) hlsmall
      ∀ (ninput : ℤ → ℕ)
        (literal : ∀ j, Fin (ninput j) → Fin (Fintype.card ↥(data.P ∪ data.Q)+1) × ℤ)
        (circuits : ∀ j, AC0Circuit (ninput j)),
      (∀ j ∈ bins, (circuits j).depth ≤ 6 ∧
        ((circuits j).size : ℝ) ≤ Real.exp (L ^ 3)) →
      ∀ (bad : ℤ → ℤ → Prop),
      (∀ j ∈ bins, ∀ n, (circuits j).eval
        (fun i => decide ((progressionPrimeModuli data ℓ (literal j i).1 : ℤ) ∣ n + (literal j i).2)) =
          true ↔ bad j n) →
      (∀ j ∈ bins, (progressionPrimeLaw data hB ℓ).probability
        (fun z => bad j (progressionPrimeOrigin data ℓ hcop z)) ≤
          Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) →
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let Q := truncatedPaddingSupply L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (x : ℝ), 0 < x → L ^ A ≤ Real.log x →
      let T := fun j : ℤ => x * Real.exp ((j : ℝ) * η)
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      ∀ (b : ZMod ℓ),
      (∑ j ∈ bins, ‖phasedRawBin P R (eligible j) f g ℓ b h (T j) -
        paperFreeRetainedPhasedBin P R Q η L K W eligible bad j f g ℓ b h (T j)‖) /
        (paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j)) ≤
      2 * ((2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
        2 * Real.exp (-L ^ (9 / 10 : ℝ))) := by
  obtain ⟨A, hA, C, hC, hbound⟩ := paperResidueDeletionCanonical
  refine ⟨A, hA, C, hC, ?_⟩
  intro W hW
  have hWone : 1 ≤ W := by linarith
  filter_upwards [hbound W hW, eventually_paperPrimePoolMasses W hWone]
    with L hb hm
  intro h hh hL hshift ℓ _ hlsmall
  try dsimp only
  intro ninput literal circuits hc bad hbad hprob x hx hxlog f g hf hg b
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let data := graphFamily h W L η 0 hh hL hWone hshift
  have hlocal := paperPrimeCanonicalExclusion h W L hh hL hWone hshift
  have hB := paperTraceFamily_residue_bound h W L (graphEligible L η 0) hL hWone hlocal
  have hcop := paperTraceFamily_coprime h W L (graphEligible L η 0)
    hL hWone hlocal ℓ (NeZero.pos ℓ) hlsmall
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun hp => hn (hp.mono subset_union_left))
    have hp := hm.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hp
    rw [hempty] at hp
    norm_num [primeHarmonicMass] at hp
  have hmod : (ℓ : ℝ) ≤ Real.exp L := by
    have hlL : (ℓ : ℝ) ≤ L := hlsmall.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
        (show (1 / 100 : ℝ) ≤ 1 by norm_num))
    linarith [Real.add_one_le_exp L]
  exact hb h ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ data rfl rfl hB ℓ hcop hmod hpool
    (Nat.floor_le (Real.exp_pos L).le) ninput literal circuits hc bad hbad hprob
    x hx hxlog f g hf hg ℓ b

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperLiteralResidueDeletion
