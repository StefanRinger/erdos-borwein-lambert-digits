import LambertDigits.Foundations.Analytic.PaperFreeDeletionCanonical
import LambertDigits.Foundations.Analytic.PaperRetainedEdgeBridge
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperDeletion

/-! The actual prohibited witness is an instance of free deletion. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:deletion and as:parametric (Lemma and Proposition),
the actual minimal-witness deletion on the literal supplies and original real bins.
-/
theorem paperProhibitedDeletion :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (W : ℝ) (hW : 10 ≤ W), ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hh : 0 < h) (hL : 1 ≤ L)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let K := Real.exp (4 * (J : ℝ))
      let bins := paddingBinIndices L η
      let eligible := numericalBinEligible L η
      let bad := paperBinWitnessBad h W L η hh hL (by linarith : 1 ≤ W) hshift
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let Q := truncatedPaddingSupply L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (x : ℝ), 0 < x → L ^ A ≤ Real.log x →
      let T := fun j : ℤ => x * Real.exp ((j : ℝ) * η)
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      ∀ (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ),
      (∑ j ∈ bins, ‖phasedRawBin P R (eligible j) f g ℓ b h (T j) -
        paperFreeRetainedPhasedBin P R Q η L K W eligible bad j f g ℓ b h (T j)‖) /
        (paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j)) ≤
      2 * ((2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
        2 * Real.exp (-L ^ (9 / 10 : ℝ))) := by
  obtain ⟨A, hA, C, hC, hbound⟩ := paperFreeDeletionCanonical
  refine ⟨A, hA, C, hC, ?_⟩
  intro W hW
  have hWone : 1 ≤ W := by linarith
  filter_upwards [hbound W hW, eventually_paperProhibitedDensity W hWone,
    eventually_paperPrimePoolMasses W hWone,
    eventually_ge_atTop (110 : ℝ)] with L hb hprob hm hlarge
  intro h hh hL hshift
  try dsimp only
  intro x hx hxlog f g hf hg ℓ _ b
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let bins := paddingBinIndices L η
  let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
  let B := ⌊Real.exp L⌋₊
  let data := fun j : ℤ => graphFamily h W L η j hh hL hWone hshift
  have hlocal := paperPrimeCanonicalExclusion h W L hh hL hWone hshift
  have hB (j : ℤ) : ∀ p ∈ (data j).P ∪ (data j).Q, p ≤ B :=
    paperTraceFamily_residue_bound h W L (graphEligible L η j) hL hWone hlocal
  have hpool : ((data 0).P ∪ (data 0).Q).Nonempty := by
    by_contra hn
    have hempty : (data 0).P = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun hp => hn (hp.mono subset_union_left))
    have hp := hm.2.2.1
    change 1 ≤ primeHarmonicMass (data 0).P at hp
    rw [hempty] at hp
    norm_num [primeHarmonicMass] at hp
  let ninput := fun j : ℤ => Fintype.card (ProhibitedInputs (data j).pairs h s)
  let literal : ∀ j, Fin (ninput j) → ↥((data 0).P ∪ (data 0).Q) × ℤ :=
    fun j => (data j).prohibitedLiteral s
  let circuits : ∀ j, AC0Circuit (ninput j) :=
    fun j => prohibitedCircuit (data j).pairs h s
  let bad := paperBinWitnessBad h W L η hh hL hWone hshift
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
  have hc : ∀ j ∈ bins, (circuits j).depth ≤ 6 ∧
      ((circuits j).size : ℝ) ≤ Real.exp (L ^ 3) := by
    intro j hj
    constructor
    · exact (paperProhibitedCircuit_depth h W L (graphEligible L η j) hL hWone hlocal).trans (by decide)
    · exact paperProhibitedCircuit_size h W L η (graphEligible L η j) hlarge hWone hlocal
        hη hηone (fun d q he => graphEligible_allowed hη j d q he)
  have hbad : ∀ j ∈ bins, ∀ n, (circuits j).eval
      (fun i => decide (((literal j i).1.val : ℤ) ∣ n + (literal j i).2)) = true ↔ bad j n := by
    intro j hj n
    have hi : (fun i => decide (((literal j i).1.val : ℤ) ∣ n + (literal j i).2)) =
        prohibitedInputAt (data j).pairs h s n := by
      funext i
      have he := (data j).prohibitedLiteral_integer_input s n i
      rw [primeLiteral_integer_input] at he
      exact he
    rw [hi]
    exact paperProhibitedCircuit_correct h W L (graphEligible L η j) hL hWone hlocal n
  have hdensity : ∀ j ∈ bins, ((data 0).residueLaw B (hB 0)).probability
      (fun z => bad j ((data 0).residueOrigin z)) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
    intro j hj
    have ht := (data j).prohibited_probability_translate (hB j) s 0
    simp only [add_zero] at ht
    exact ht.trans_le (hprob h hL hlocal (graphEligible L η j))
  exact hb h ⌊100 * Real.log L⌋₊ B (data 0) rfl rfl (hB 0) hpool
    (Nat.floor_le (Real.exp_pos L).le) ninput literal circuits hc bad hbad hdensity
    x hx hxlog f g hf hg ℓ b

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperProhibitedDeletion
