import LambertDigits.Foundations.Analytic.LiteralCenteringBinsLocal

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

/-- Paper: as:parametric. Every nonempty actual
centering window produces a pair `(ceil M,x*M)` inside the printed SI range.
-/
theorem nonemptyCenteringWindow {L η M x : ℝ} {z : ℕ}
    (hL : 1 ≤ L) (hx : 0 ≤ x) (hη : 0 < η) (hηlog : η < Real.log 2)
    (hlo : M ≤ (z : ℝ)) (hhi : (z : ℝ) ≤ Real.exp η * M)
    (hbottom : Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ))
    (htop : (z : ℝ) ≤ Real.exp (2 * L)) :
    Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (Nat.ceil M : ℝ) ∧
      (Nat.ceil M : ℝ) ≤ Real.exp (2 * L) ∧
      x * Real.exp (-η) ≤ x * M ∧ x * M ≤ x * Real.exp (2 * L) := by
  have hηone : η ≤ 1 := by
    have hh := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have hMone : 1 ≤ M := by
    have hpow : 1 ≤ L ^ (199 / 200 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have he := Real.exp_le_exp.mpr (hηone.trans hpow)
    have hh := he.trans (hbottom.trans hhi)
    nlinarith [Real.exp_pos η]
  have hMp : 0 < M := zero_lt_one.trans_le hMone
  have hexptwo : Real.exp η < 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
      Real.exp_lt_exp.mpr hηlog
  have hMc : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
  have hceil : (Nat.ceil M : ℝ) ≤ z := by
    exact_mod_cast Nat.ceil_le.mpr hlo
  refine ⟨?_, hceil.trans htop, ?_, ?_⟩
  · have hh := mul_lt_mul_of_pos_right hexptwo hMp
    linarith
  · apply mul_le_mul_of_nonneg_left _ hx
    exact (Real.exp_le_one_iff.mpr (by linarith)).trans hMone
  · exact mul_le_mul_of_nonneg_left (hlo.trans htop) hx

/-- Paper: as:parametric. The full printed SI
hypothesis implies precisely the weaker hypothesis on its actual nonempty
centering pieces; the real source and the one fixed eta are unchanged.
-/
theorem literalFullSIImpliesPieceSI (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ x B₀ η : ℝ, 0 ≤ x → 0 < η → η < Real.log 2 →
      ∀ f : ℕ → ℂ, ShortIntervalCondition B₀ L x η f → LiteralCenteringPieceSI W L x B₀ η f := by
  filter_upwards [eventuallyPaperTupleSliceSupport W hW,
    eventually_ge_atTop (1 : ℝ)] with L hsupport hL
  intro x B₀ η hx hη hηlog f hsi
  let J := primeSupplyCount W L
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
  let Q := truncatedPaddingSupply L
  change CenteringPieceSI P (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊)
    (numericalBinEligible L η) L x B₀ η f
  intro j hj q hq I hI y hne
  obtain ⟨z, hz⟩ := hne
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := paperCenteredPrimeBands_prime _ W J
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => truncatedPaddingSupply_prime hp
  have hqp : 0 < q := retainedPrimeDivisor_pos Q hQ (mem_filter.mp hq).1
  have htp : 0 < ∏ i, (y i).val := prod_pos fun i _ => (hp i _ (y i).property).pos
  have hzs := (mem_filter.mp hz).1
  have hze := (mem_filter.mp hz).2
  have hzp := primeTupleSlice_pos P I hp hzs
  have hwin := partial_bin_window q (∏ i, (y i).val) z hqp htp hzp η j
    (numericalBinEligible_bin L η j _ q hze)
  have hsupportz := hsupport.2 I hI z hzs
  have hb := nonemptyCenteringWindow hL hx hη hηlog hwin.1 hwin.2
    hsupportz.1 hsupportz.2.1
  exact hsi _ hb.1 hb.2.1 _ hb.2.2.1 hb.2.2.2

#print axioms nonemptyCenteringWindow
#print axioms literalFullSIImpliesPieceSI
end LambertDigits.Foundations.Analytic
