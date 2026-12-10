/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SICanonicalFormulaA
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.GraphProgression
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PBudget
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PrefixIdentity
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QuantitativeFinalWindows
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.FinalCorrelationBound

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical
noncomputable section

lemma p_uniform_count_budget (L W : ℝ) (hL : 1 ≤ L) (hW : 10 ≤ W) :
    100 * (primeSupplyCount W L : ℝ) ≤ Real.log L := by
  have hw : 0 < W := by linarith
  have hm := primeSupplyCount_mul_bound W L hw hL
  have hj : (0 : ℝ) ≤ primeSupplyCount W L := Nat.cast_nonneg _
  have hprod := mul_le_mul_of_nonneg_right hW hj
  nlinarith

/-- Assembly of the parametric correlation estimate. -/
theorem propP : PropP := by
  obtain ⟨A, W, τg, Cg, hA, hW, hτg, hτgsmall, hCg, hgraph⟩ :=
    uniform_truncated_masked_graph
  obtain ⟨CR, hCR, hformula⟩ := si_canonical_formulaA
  have hWone : 1 ≤ W := by linarith
  have hWp : 0 < W := by linarith
  let τ₀ : ℝ := 1 / (1200 * W)
  let τ : ℝ := min τg τ₀
  let C : ℝ := Cg + (3 + 606 * CR) * Real.exp 1
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  have hτ : 0 < τ := lt_min hτg hτ₀
  have hτsmall : τ ≤ 1 / 100 := (min_le_left _ _).trans hτgsmall
  have hC : 0 < C := by dsimp [C]; positivity
  have hall : ∀ᶠ L : ℝ in atTop,
      (1 ≤ L) ∧
      (∀ (x : ℝ), Real.exp (L ^ A) ≤ x →
        ∀ (h ℓ : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
          1 ≤ ℓ → (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ) →
        ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f →
          UnitBoundedMultiplicative g → PowerOnReserveInterval L f → PowerOnReserveInterval L g →
        ∀ B₀ : ℝ, 1 ≤ B₀ →
          (∀ η : ℝ, 0 ≤ η → η ≤ 1 →
            ShortIntervalCondition B₀ L x η f ∨ ShortIntervalCondition B₀ L x η g) →
        ‖pPrefix f g h ℓ b x‖ ≤ C * (1 + B₀) * x * L ^ (-τ)) := by
    filter_upwards [hgraph, hformula W hW,
      eventually_quantitative_final_windows W hWp] with L hg hc hw
    have hL : 1 ≤ L := by linarith [hw.1]
    have hLp : 0 < L := by linarith
    refine ⟨hL, ?_⟩
    intro x hx h ℓ b hh hsmall hℓ hℓsmall f g hf hgf hfpot hgpot B₀ hB₀ hsi
    letI : NeZero ℓ := ⟨by omega⟩
    have hhp : 0 < h := by omega
    have hxp : 0 < x := (Real.exp_pos _).trans_le hx
    have hB₀0 : 0 ≤ B₀ := by linarith
    let J := primeSupplyCount W L
    let η := Real.exp (-(J : ℝ))
    let P := centeredPrimeBands (sievePrimesUpTo L) (L ^ (199 / 200 : ℝ)) W J
    let Q := paddingPrimeSupply (sievePrimesUpTo L) L
    let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
    let bins := paddingBinIndices L η
    let S₀ := totalPaddingBinMass (primeTupleDivisors P) Q L η
    let eligible := numericalBinEligible L η
    let T := fun j : ℤ => x * Real.exp ((j : ℝ) * η)
    let N := fun j : ℤ => ⌊T j⌋₊
    let v := fun j : ℤ => (N j : ℂ) / (T j : ℂ)
    let raw := ∑ j ∈ bins, phasedRawBin P R (eligible j) f g ℓ (b : ZMod ℓ) h (T j)
    let F := positivePrefix (phasedBasePair f g ℓ (b : ZMod ℓ) h) ⌊x⌋₊ / (x : ℂ)
    let Eb := (ℓ : ℝ) * (2 * (h : ℝ) + 1) * (2 : ℝ) ^ J *
      Real.exp (J : ℝ) * L ^ (-1 / 20 : ℝ)
    have hη : 0 < η := Real.exp_pos _
    have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
    have hwindow := hw.2.2.2.2 A hA x hx
    have hηlog : η < Real.log 2 := hw.2.2.2.1
    have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
    have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) :=
      centeredPrimeBands_disjoint _ _ _ _ (Real.rpow_nonneg hLp.le _) (by linarith)
    have hN : ∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ) := hwindow.2
    have hv : ∀ j ∈ bins, ‖v j‖ ≤ 1 := by
      intro j _
      exact floor_cutoff_weight_norm_le (T j) (mul_pos hxp (Real.exp_pos _))
    have he : ∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q := by
      intro j hj d q hdq
      exact numericalBinEligible_pair L η hη j hj d q hdq
    have hpos : ∀ j ∈ bins, ∀ d q, eligible j d q → 0 < d ∧ 0 < q := by
      intro j _ d q hdq
      exact ⟨hdq.1, hdq.2.1⟩
    have hb : ∀ j ∈ bins, ∀ d q, eligible j d q →
        actualPaddingBin η (Real.log d) j q := by
      intro j _ d q hdq
      exact numericalBinEligible_bin L η j d q hdq
    have hraw : ‖raw‖ / S₀ ≤ Cg * L ^ (-τg) := by
      dsimp only [raw]
      rw [phasedRawBins_graphMaskedPhaseAtom P hp hd]
      exact hg h hhp hsmall hL eligible he hpos hb
        (fun z => f z.toNat) (fun z => g z.toNat)
        (fun z => hf.1 z.toNat) (fun z => hgf.1 z.toNat)
        N v (fun _ d q => dilationPhase f g (q * d)) hN hv
        (fun i _ => dilationPhase_norm_le f g hf hgf (i.2.2 * i.2.1)) ℓ
        (fun _ d q => (b : ZMod ℓ) * ((q * d : ℕ) : ZMod ℓ))
    obtain ⟨hS₀, hfinite⟩ := hc x B₀ η hwindow.1 hB₀0 hη hηlog
      f g hf hgf hfpot hgpot h ℓ (b : ZMod ℓ) hhp hsmall hℓsmall
      (hsi η hη.le hηone)
    change ‖F‖ ≤ ‖raw‖ / S₀ + (2 * η + 1 / x) +
      202 * (CR * (1 + B₀) * (ℓ : ℝ) * (2 * (h : ℝ) + 1) *
        (2 : ℝ) ^ J * η⁻¹ * L ^ (-1 / 20 : ℝ)) at hfinite
    have hinv : η⁻¹ = Real.exp (J : ℝ) := by
      dsimp [η]
      rw [Real.exp_neg, inv_inv]
    rw [hinv] at hfinite
    have hfinite' : ‖F‖ ≤ ‖raw‖ / S₀ + 2 * η + 1 / x +
        202 * CR * (1 + B₀) * Eb := by
      convert hfinite using 1 <;> dsimp only [Eb] <;> ring
    have hbudget : Eb ≤ 3 * η :=
      p_centering_budget L J h ℓ hL (p_uniform_count_budget L W hL hW) hsmall hℓsmall
    have hcut : 1 / x ≤ η :=
      reciprocal_cutoff_saving L W x A hL hWone (by omega) hx
    have hF := p_formulaA_of_budget hCR.le hB₀0 hfinite' hbudget hcut
    have hpowerG : L ^ (-τg) ≤ L ^ (-τ) :=
      Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left τg τ₀))
    have hpowerη : L ^ (-τ₀) ≤ L ^ (-τ) :=
      Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right τg τ₀))
    have hηsave : η ≤ Real.exp 1 * L ^ (-τ) :=
      (primeSupplyCount_saving L W hL hWp).trans
        (mul_le_mul_of_nonneg_left hpowerη (Real.exp_pos _).le)
    have hfactor : 3 + 606 * CR * (1 + B₀) ≤ (3 + 606 * CR) * (1 + B₀) := by
      nlinarith
    have hnorm : ‖F‖ ≤ C * (1 + B₀) * L ^ (-τ) := by
      calc
        _ ≤ ‖raw‖ / S₀ + (3 + 606 * CR * (1 + B₀)) * η := hF
        _ ≤ Cg * L ^ (-τg) + (3 + 606 * CR * (1 + B₀)) * η :=
          add_le_add hraw (le_refl _)
        _ ≤ Cg * L ^ (-τ) +
            ((3 + 606 * CR) * (1 + B₀)) * (Real.exp 1 * L ^ (-τ)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hpowerG hCg.le
          · exact mul_le_mul hfactor hηsave hη.le (by positivity)
        _ ≤ Cg * (1 + B₀) * L ^ (-τ) +
            ((3 + 606 * CR) * (1 + B₀)) * (Real.exp 1 * L ^ (-τ)) := by
          apply add_le_add _ (le_refl _)
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLp.le _)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (show (1 : ℝ) ≤ 1 + B₀ by linarith) hCg.le
        _ = _ := by dsimp only [C]; ring
    dsimp only [F] at hnorm
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hxp.le] at hnorm
    rw [pPrefix_eq_positivePrefix f g h ℓ b x]
    have hxnorm := (div_le_iff₀ hxp).mp hnorm
    convert hxnorm using 1 <;> ring
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hall
  refine ⟨A, τ, C, max 1 L₁, hA, hτ, hτsmall, hC, le_max_left _ _, ?_⟩
  intro L hL
  exact (hL₁ L ((le_max_right _ _).trans hL)).2

end
end LambertDigits.Correlation.Construction
