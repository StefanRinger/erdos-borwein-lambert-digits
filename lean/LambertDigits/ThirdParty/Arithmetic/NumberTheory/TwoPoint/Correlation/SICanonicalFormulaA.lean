/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIFormulaA
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIUniformTupleSupport
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedSupplies

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

theorem si_canonical_formulaA :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ W : ℝ, 10 ≤ W → ∀ᶠ L : ℝ in atTop,
      let E := sievePrimesUpTo L
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (x B₀ η : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ x →
      0 ≤ B₀ → 0 < η → η < Real.log 2 →
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      PowerOnReserveInterval L f → PowerOnReserveInterval L g →
      ∀ (h ℓ : ℕ), ∀ [NeZero ℓ], ∀ b : ZMod ℓ,
      0 < h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      (ShortIntervalCondition B₀ L x η f ∨ ShortIntervalCondition B₀ L x η g) →
      0 < totalPaddingBinMass (primeTupleDivisors P) Q L η ∧
      ‖positivePrefix (phasedBasePair f g ℓ b h) ⌊x⌋₊ / (x : ℂ)‖ ≤
        ‖∑ j ∈ paddingBinIndices L η,
          phasedRawBin P R (numericalBinEligible L η j) f g ℓ b h
            (x * Real.exp ((j : ℝ) * η))‖ /
          totalPaddingBinMass (primeTupleDivisors P) Q L η +
        (2 * η + 1 / x) +
        202 * (C_R * (1 + B₀) * (ℓ : ℝ) * (2 * (h : ℝ) + 1) *
          (2 : ℝ) ^ J * η⁻¹ * L ^ (-1 / 20 : ℝ)) := by
  obtain ⟨C_R, hC_R, hcentering⟩ := si_phased_centering_bins
  refine ⟨C_R, hC_R, ?_⟩
  intro W hWten
  have hW : 1 ≤ W := by linarith
  filter_upwards [hcentering, eventually_uniform_tuple_support W hW,
    eventually_uniform_actual_pool_masses W hW,
    eventually_uniform_canonical_retained_mass W hW,
    eventually_ge_atTop (2 : ℝ)] with L hcentering hs hm hhalf hLtwo
  dsimp only at hs hm ⊢
  let E := sievePrimesUpTo L
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := centeredPrimeBands E A W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let V := ∏ j, primeHarmonicMass (P j)
  have hL : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hp : ∀ j, ∀ p ∈ P j, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ j k, k ≠ j → Disjoint (P j) (P k) :=
    centeredPrimeBands_disjoint E A W J (Real.rpow_nonneg hLp.le _) (by linarith)
  have hmass : ∀ j, 1 ≤ primeHarmonicMass (P j) := fun j => (hm.2.1 j).1
  have hV : 0 < V := prod_pos fun j _ => zero_lt_one.trans_le (hmass j)
  have hQ : ∀ p ∈ Q, p.Prime := fun _ hp => paddingPrimeSupply_prime hp
  have hqR (q : ℕ) (hq : q ∈ R) : q ∈ retainedPrimeDivisors Q := (mem_filter.mp hq).1
  have hqpos (q : ℕ) (hq : q ∈ R) : 0 < q := retainedPrimeDivisor_pos Q hQ (hqR q hq)
  have hcop : ∀ q ∈ R, ∀ j, ∀ p ∈ P j, q.Coprime p := by
    intro q hq j p hp
    exact paddingPrimeDivisor_coprime_centered E A W L J (hqR q hq) j hp
  have hRmass : (∑ q ∈ R, actualPaddingCoefficient q / (q : ℝ)) ≤
      paddingTiltNormalizer Q := si_bounded_padding_mass_le Q hQ _
  intro x B₀ η hx hB₀ hη hηlog f g hf hg hfpot hgpot h ℓ _ b hhpos hh hℓsmall hsi
  have hxp : 0 < x := (Real.exp_pos _).trans_le hx
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hℓL : (ℓ : ℝ) ≤ L := by
    have hh := Real.rpow_le_rpow_of_exponent_le hL
      (show (1 / 100 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at hh
    exact hℓsmall.trans hh
  have hret (F : ℕ → ℂ) (hF : PowerOnReserveInterval L F)
      (q : ℕ) (hq : q ∈ R) (I : Finset (Fin J))
      (y : (i : {i // i ∉ I}) → P i) :
      0 < q * ∏ i, (y i).val ∧ LocalUnitPowers F (q * ∏ i, (y i).val) ∧
        IsUnit ((q * ∏ i, (y i).val : ℕ) : ZMod ℓ) :=
    phased_canonical_tuple_dilation_data L W hL hW F hF ℓ hℓpos hℓL
      q ⌊100 * Real.log L⌋₊ hq (fun i : {i // i ∉ I} => i.val) y
  have hfull (F : ℕ → ℂ) (hF : PowerOnReserveInterval L F)
      (d : ℕ) (hd : d ∈ primeTupleDivisors P) (q : ℕ) (hq : q ∈ R) :
      0 < q * d ∧ LocalUnitPowers F (q * d) ∧ IsUnit ((q * d : ℕ) : ZMod ℓ) :=
    phased_canonical_divisor_dilation_data L W hL hW F hF ℓ hℓpos hℓL
      d q ⌊100 * Real.log L⌋₊ hd hq
  have hc := hcentering J P hp hd hmass R actualPaddingCoefficient hqpos
    (fun q _ => actualPaddingCoefficient_nonneg q) hcop (numericalBinEligible L η)
    x B₀ η hx hB₀ hη hηlog
    (fun j d q hdq => numericalBinEligible_bin L η j d q hdq)
    f g hf hg h ℓ b hhpos hh
    (fun q hq I _ y => (hret f hfpot q hq I y).2.2)
    (fun q hq I _ y => (hret f hfpot q hq I y).2.1)
    (fun q hq I _ y => (hret g hgpot q hq I y).2.1)
    hs.2.2 hsi
  let K := C_R * (1 + B₀) * (ℓ : ℝ) * (2 * (h : ℝ) + 1) *
    (2 : ℝ) ^ J * η⁻¹ * L ^ (-1 / 20 : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc' : ‖∑ j ∈ paddingBinIndices L η,
      phasedNonrawBin P R actualPaddingCoefficient (numericalBinEligible L η j)
        f g ℓ b h (x * Real.exp ((j : ℝ) * η))‖ ≤
      101 * K * (paddingTiltNormalizer Q * V) := by
    apply hc.trans
    calc
      _ ≤ (101 * ((ℓ : ℝ) * C_R * (1 + B₀) * (2 * (h : ℝ) + 1))) *
          η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * paddingTiltNormalizer Q * V :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRmass (by positivity)) hV.le
      _ = _ := by dsimp only [K]; ring
  have hm := hhalf hL η hη
  have hS₀ : 0 < totalPaddingBinMass (primeTupleDivisors P) Q L η :=
    (half_pos (mul_pos (paddingTiltNormalizer_pos Q) hV)).trans_le hm.2
  refine ⟨hS₀, ?_⟩
  have ha := si_phased_formulaA P hp hd Q hQ L η x K hL hxp hη.le hK f g hf hg
    ℓ b h (fun d hd q hq => (hfull f hfpot d hd q hq).2.2)
    (fun d hd q hq => (hfull f hfpot d hd q hq).2.1)
    (fun d hd q hq => (hfull g hgpot d hd q hq).2.1)
    hS₀ hm.2 hc'
  exact ha

end LambertDigits.Correlation.Construction
