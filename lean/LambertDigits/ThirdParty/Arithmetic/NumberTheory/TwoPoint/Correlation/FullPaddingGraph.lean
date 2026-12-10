/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingDeletion
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ComplexGraphUpper

/-! # Uniform graph bound without a cutoff for a full inner Q supply
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

theorem fullPadding_complex_graph_uniform (hP : ModFiveThetaInput)
    (hBr : BravermanDepth22Input) :
    ∃ (A : ℕ) (W C : ℝ), 1000 ≤ A ∧ 10 ≤ W ∧ 0 < C ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ), 0 < h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      ∀ _hL : 1 ≤ L,
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let bins := paddingBinIndices L η
      ∀ eligible : ℤ → ℕ → ℕ → Prop,
        (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → 0 < d ∧ 0 < q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      ∀ (F G : ℤ → ℂ), (∀ n, ‖F n‖ ≤ 1) → (∀ n, ‖G n‖ ≤ 1) →
      ∀ (N : ℤ → ℕ) (v : ℤ → ℂ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
        (∀ j ∈ bins, ‖v j‖ ≤ 1) →
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      ‖∑ j ∈ bins, v j * canonicalComplexUncutPrefix h ∅ W L (eligible j) F G (N j)‖ /
        totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply ∅ L) L η ≤
          C * η := by
  obtain ⟨As, hAs, hs⟩ := eventually_fullPadding_complex_saving hP hBr
  obtain ⟨Ad, hAd, Cd, hCd, hd⟩ := eventually_fullPadding_shifted_source_deletion hBr hP
  obtain ⟨W, hW, hchoice⟩ := exists_fixed_spectral_parameter (2 * Real.exp 150) (by positivity)
  let A := As + Ad
  have hA : 1000 ≤ A := by dsimp only [A]; omega
  have hWone : 1 ≤ W := by linarith
  let Cs : ℝ := 80 * (1212 * Real.exp 1 + 606)
  refine ⟨A, W, Cs + 4 * (Cd + 4), hA, hW,
    by dsimp only [Cs]; positivity, ?_⟩
  filter_upwards [hs W hW hchoice, hd W 3 hW (by norm_num),
    hP.eventually_canonical_retained_mass ∅ W hWone,
    eventually_rare_error_saving W hWone, eventually_ge_atTop (101 : ℝ)]
      with L hs hd hm hr hlarge
  intro h hh hsmall hL
  let hlocal := fullPadding_canonical_local_exclusion h W L hh hL hWone hsmall
  dsimp only
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply ∅ L
  let M := paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j)
  let S₀ := totalPaddingBinMass (primeTupleDivisors P) Q L η
  let bins := paddingBinIndices L η
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
  intro eligible he hpos hbin F G hF hG N v hN hv
  have hN' (A' : ℕ) (hA' : A' ≤ A) (j : ℤ) (hj : j ∈ bins) :
      Real.exp (L ^ A' / 2) ≤ (N j : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL hA') (by norm_num))).trans (hN j hj)
  have hmass := hm hL η hη
  have hV : 1 ≤ ∏ j, primeHarmonicMass (P j) := (one_le_pow₀ hWone).trans hmass.1
  have hM : 0 < M := mul_pos (paddingTiltNormalizer_pos Q) (by linarith)
  have hmS : M / 2 ≤ S₀ := hmass.2
  have hS₀ : 0 < S₀ := (half_pos hM).trans_le hmS
  let raw := ∑ j ∈ bins, v j * canonicalComplexUncutPrefix h ∅ W L (eligible j) F G (N j)
  let retained := ∑ j ∈ bins,
    v j * fullPaddingComplexPrefix h W L (eligible j) hL hWone hlocal F G (N j)
  let cost := fun site => fullPaddingShiftedSourceDeletion h W L η (Real.exp (4 * J))
    hL hWone hlocal bins (fun d => Real.log d) eligible site (fun _ => 1) N
  have hret : ‖retained‖ / S₀ ≤ Cs * η :=
    hs h hh hsmall hL eligible he hpos hbin F G hF hG N v (hN' As (by dsimp only [A]; omega)) hv
  have hdelete : ‖raw - retained‖ ≤ cost (fun _ _ _ => 0) +
      cost (fun _ d q => (h * q * d : ℕ)) :=
    fullPadding_complex_weighted_correlation_deletion h W L η hL hWone hlocal bins
      (fun d => Real.log d) eligible N v F G hF hG hbin hv
  have hc (site : ℤ → ℕ → ℕ → ℤ) : cost site / M ≤ (Cd + 4) * η := by
    have hx := hd h hL hlocal η (Real.exp (4 * J)) hη hηone (Real.exp_pos _) bins
      (fun d => Real.log d) eligible
      (paddingBinIndices_card_polynomial L W hlarge hWone) he hbin site (fun _ => 1) N
      (hN' Ad (by dsimp only [A]; omega))
    exact hx.trans (quantitative_deletion_small L W Cd J hL hWone hCd.le
      (primeSupplyCount_final_budget L W hL hWone) hr)
  have hdel : ‖raw - retained‖ ≤ 2 * M * ((Cd + 4) * η) := by
    have h₁ := (div_le_iff₀ hM).mp (hc (fun _ _ _ => 0))
    have h₂ := (div_le_iff₀ hM).mp (hc (fun _ d q => (h * q * d : ℕ)))
    nlinarith
  have hrbound := (div_le_iff₀ hS₀).mp hret
  have hmb := mul_le_mul_of_nonneg_right (show M ≤ 2 * S₀ by linarith)
    (show 0 ≤ 2 * ((Cd + 4) * η) by positivity)
  apply (div_le_iff₀ hS₀).mpr
  have htri : ‖raw‖ ≤ ‖raw - retained‖ + ‖retained‖ := by
    simpa only [sub_add_cancel] using norm_add_le (raw - retained) retained
  change ‖raw‖ ≤ _
  nlinarith

end LambertDigits.Correlation.Construction
