import LambertDigits.Pairs.EqualValues.LocalReduction
import LambertDigits.Pairs.EqualValues.AnalyticThresholds
import LambertDigits.Pairs.EqualValues.LargeDistancesAnalytic

/-!
# From the intermediate-gap Gaussian fiber to a local envelope for all gaps

Small sources and large gaps are fully handled here.
The sole arithmetic input at the end is the Gaussian bound for large
sources and intermediate gaps named in the assumptions module.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- A general, purely logical connection of the three source and gap ranges. -/
theorem local_bound_of_large_sources (h : ℕ → ℕ) (A : ℝ → ℕ → ℕ)
    (hA : ∀ x k, A x k = (gapSet h x k).card)
    (hTail : ∃ M : ℝ, 0 < M ∧ ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x → 0 ≤ Real.log (Real.log x) → ∀ k : ℕ,
        100 * Real.log (Real.log x) < (k : ℝ) →
        (A x k : ℝ) ≤ M * x / (Real.log x) ^ 3)
    (hGauss : largeSourcesGaussBound h) : localBound A := by
  obtain ⟨B, C, hB, hC, XG, hXG, hgauss⟩ := hGauss
  obtain ⟨M, hM, XT, hXT, htail⟩ := hTail
  let X : ℝ := max XG (max XT (Real.exp (Real.exp 1152)))
  refine ⟨B, 1 + 320000 * C + 12 * M, hB, by positivity, X, ?_, ?_⟩
  · exact hXG.trans (le_max_left _ _)
  intro x hx k hk1 hkK
  have hxG : XG ≤ x := (le_max_left _ _).trans hx
  have hxT : XT ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxS : Real.exp (Real.exp 1152) ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨hx1, hlog, hlam, hR, hRlog, hK, hsmallscale⟩ := analytic_thresholds hxS
  have hx0 : 0 ≤ x := zero_le_one.trans hx1.le
  have hkR : (k : ℝ) ≤ 2 * Real.log x :=
    (by exact_mod_cast hkK : (k : ℝ) ≤ (Nat.log 2 ⌊x⌋₊ : ℝ)).trans hK
  have hW := primeWeight_ge_one hB k
  have hW0 : 0 ≤ primeWeight B k := zero_le_one.trans hW
  have hq0 := collisionKernel_nonneg (zero_lt_one.trans_le hR) k
  by_cases hkSmall : (k : ℝ) ≤ 100 * Real.log (Real.log x)
  · have hlarge := hgauss x hxG k hk1 hkK hkSmall
    change (largeGap h x k : ℝ) ≤ _ at hlarge
    have hsmall := small_sources_absorb hx0 hlog hR hRlog hsmallscale k hkR
    have hp := gap_card_le_of_large_gauss h hx0 hB hC.le hlam
      (by norm_num : (0 : ℝ) < 1 / 40000)
      (by norm_num : (1 / 40000 : ℝ) ≤ 1) k hsmall hlarge
    rw [← hA x k] at hp
    norm_num at hp
    have hcoeff : 1 + 320000 * C ≤ 1 + 320000 * C + 12 * M := by linarith
    exact hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff hx0) hW0) hq0)
  · have ht := htail x hxT (zero_le_one.trans hlam) k (lt_of_not_ge hkSmall)
    have hq := collisionKernel_epsScale_lower_bound hlog hR hRlog k hkR
    have ha := tail_absorb hM.le hx0 hlog hW hq
    have hcoeff : 12 * M ≤ 1 + 320000 * C + 12 * M := by linarith
    exact ht.trans (ha.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff hx0) hW0) hq0))

/-- The large-gap input follows from the existing moment bound and Mertens. -/
theorem local_plus_bound_of_large_sources
    (hGauss : largeSourcesPlusBound) : localPlusBound := by
  apply local_bound_of_large_sources LambertDigits.Arithmetic.Model.hPlus gapPlus (fun _ _ => rfl) _ hGauss
  obtain ⟨M, hM, X, hX, htail⟩ := large_distances
  exact ⟨M, hM, X, hX, fun x hx hlam k hk => (htail x hx hlam k hk).1⟩

/-- The same fully discharged boundary argument for the minus sign. -/
theorem local_minus_bound_of_large_sources
    (hGauss : largeSourcesMinusBound) : localMinusBound := by
  apply local_bound_of_large_sources LambertDigits.Arithmetic.Model.hMinus gapMinus (fun _ _ => rfl) _ hGauss
  obtain ⟨M, hM, X, hX, htail⟩ := large_distances
  exact ⟨M, hM, X, hX, fun x hx hlam k hk => (htail x hx hlam k hk).2⟩

#check @LambertDigits.Pairs.EqualValues.local_plus_bound_of_large_sources
#check @LambertDigits.Pairs.EqualValues.local_minus_bound_of_large_sources
#print axioms local_plus_bound_of_large_sources
#print axioms local_minus_bound_of_large_sources

end LambertDigits.Pairs.EqualValues
