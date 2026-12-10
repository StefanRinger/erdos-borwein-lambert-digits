/- Module paths and namespaces were relocated; see PROVENANCE.md. -/



import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.TruncatedPadding
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualPrimeScale
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PaddingBinMassTotal

namespace LambertDigits.Correlation.Construction

open Finset Filter
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

noncomputable section

lemma centeredPrimeBands_truncate_irrelevant (L A W : ℝ) (J : ℕ)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hW : 0 ≤ W) (hcut : L ≤ Real.exp A) :
    centeredPrimeBands (sievePrimesUpTo L) A W J =
      centeredPrimeBands ∅ A W J := by
  funext j
  exact centeredPrimeSupply_truncate_irrelevant L A W j.val hL hA hW hcut

lemma centeredPrimePool_truncate_irrelevant (L A W : ℝ) (J : ℕ)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hW : 0 ≤ W) (hcut : L ≤ Real.exp A) :
    centeredPrimePool (sievePrimesUpTo L) A W J =
      centeredPrimePool ∅ A W J := by
  unfold centeredPrimePool
  rw [centeredPrimeBands_truncate_irrelevant L A W J hL hA hW hcut]

/-- The moving exclusion eventually lies below every centered band.
This threshold depends on neither a shift nor a modulus. -/
lemma eventually_centered_supply_above_cutoff :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ≤ Real.exp (L ^ (199 / 200 : ℝ)) := by
  have hs := (isLittleO_log_rpow_atTop
    (show (0 : ℝ) < 199 / 200 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hs] with L hL hb
  have hLp : 0 < L := zero_lt_one.trans_le hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _), one_mul] at hb
  refine ⟨hL, ?_⟩
  simpa only [Real.exp_log hLp] using Real.exp_le_exp.mpr hb

/-- The canonical band masses are transferred solely from the theorem
for the fixed empty exclusion. -/
theorem eventually_uniform_actual_prime_supplies (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ primeSupplyCount W L ∧
      primeSupplyEndpoint (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) ≤ L ∧
      ∀ i : ℕ,
        (centeredPrimeSupply (sievePrimesUpTo L) (L ^ (199 / 200 : ℝ)) W i).Nonempty ∧
        W ≤ (∑ p ∈ centeredPrimeSupply (sievePrimesUpTo L)
          (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ∧
        (∑ p ∈ centeredPrimeSupply (sievePrimesUpTo L)
          (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ≤ 2 * W := by
  filter_upwards [modFiveThetaInput.eventually_actual_prime_supplies ∅ W hW,
    eventually_centered_supply_above_cutoff] with L hs hcut
  have he (i : ℕ) := centeredPrimeSupply_truncate_irrelevant
    L (L ^ (199 / 200 : ℝ)) W i (by linarith [hcut.1])
      (Real.rpow_nonneg (by linarith [hcut.1]) _) (by linarith) hcut.2
  simpa only [he] using hs

/-- All pool masses for the trace-moment input, with moving E(L).
Only W remains a parameter chosen before the absolute threshold for L. -/
theorem eventually_uniform_actual_pool_masses (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let E := sievePrimesUpTo L
      let J := primeSupplyCount W L
      let A := L ^ (199 / 200 : ℝ)
      1 ≤ J ∧
      (∀ j : Fin J, 1 ≤ primeHarmonicMass (centeredPrimeBands E A W J j) ∧
        primeHarmonicMass (centeredPrimeBands E A W J j) ≤ 2 * W ∧
        primeHarmonicMass (centeredPrimeBands E A W J j) ≤ L ^ (2 : ℕ)) ∧
      1 ≤ primeHarmonicMass (centeredPrimePool E A W J) ∧
      primeHarmonicMass (centeredPrimePool E A W J) ≤ Real.log L / 600 ∧
      primeHarmonicMass (centeredPrimePool E A W J) ≤ L ^ (2 : ℕ) ∧
      primeHarmonicMass (paddingPrimeSupply E L) ≤ L ^ (2 : ℕ) := by
  filter_upwards [modFiveThetaInput.eventually_actual_pool_masses ∅ W hW,
    eventually_centered_supply_above_cutoff] with L hm hcut
  dsimp only at hm ⊢
  have hL : 0 ≤ L := by linarith [hcut.1]
  have hA := Real.rpow_nonneg hL (199 / 200 : ℝ)
  have hW0 : 0 ≤ W := by linarith
  rw [centeredPrimeBands_truncate_irrelevant L _ W _ hL hA hW0 hcut.2,
    centeredPrimePool_truncate_irrelevant L _ W _ hL hA hW0 hcut.2]
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, ?_⟩
  have hsub : paddingPrimeSupply (sievePrimesUpTo L) L ⊆ paddingPrimeSupply ∅ L := by
    rw [← truncatedPaddingSupply_eq_deleted]
    exact sdiff_subset
  exact (primeHarmonicMass_mono hsub).trans hm.2.2.2.2.2

/-- Finite Markov step with exactly the two required means.
The statement depends on neither prime distribution nor an exclusion. -/
theorem retained_padding_probability_of_mean_bounds (Q : Finset ℕ) {L : ℝ}
    (hL : 2 ≤ L)
    (hc : (reciprocalPaddingLaw Q).average booleanCount ≤ 4 * Real.log L)
    (hl : (reciprocalPaddingLaw Q).average (paddingLog Q) ≤ 4 * L) :
    (1 / 2 : ℝ) ≤ (reciprocalPaddingLaw Q).probability
      (fun b => booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L) := by
  let μ := reciprocalPaddingLaw Q
  have hLp : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hcount : μ.probability (fun b => 100 * Real.log L < booleanCount b) ≤ 1 / 25 := by
    apply (μ.probability_lt_le_average booleanCount booleanCount_nonneg
      (100 * Real.log L) (by positivity)).trans
    calc
      _ ≤ (4 * Real.log L) / (100 * Real.log L) :=
        div_le_div_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp; norm_num
  have hsize : μ.probability (fun b => 98 * L < paddingLog Q b) ≤ 2 / 49 := by
    apply (μ.probability_lt_le_average (paddingLog Q) (paddingLog_nonneg Q)
      (98 * L) (by positivity)).trans
    calc
      _ ≤ (4 * L) / (98 * L) := div_le_div_of_nonneg_right hl (by positivity)
      _ = _ := by field_simp; norm_num
  have hh := μ.probability_and_ge (fun b => booleanCount b ≤ 100 * Real.log L)
    (fun b => paddingLog Q b ≤ 98 * L)
  simp only [not_le] at hh
  linarith

theorem eventually_uniform_retained_padding_probability :
    ∀ᶠ L : ℝ in atTop,
      (1 / 2 : ℝ) ≤ (reciprocalPaddingLaw (paddingPrimeSupply (sievePrimesUpTo L) L)).probability
        (fun b => booleanCount b ≤ 100 * Real.log L ∧
          paddingLog (paddingPrimeSupply (sievePrimesUpTo L) L) b ≤ 98 * L) := by
  filter_upwards [truncatedPadding_mean_bounds, eventually_ge_atTop (2 : ℝ)]
    with L hm hL
  rw [← truncatedPaddingSupply_eq_deleted]
  exact retained_padding_probability_of_mean_bounds _ hL hm.2.1 hm.2.2

/-- The finite bin-mass theorem applies unchanged. -/
theorem eventually_uniform_totalPaddingBinMass :
    ∀ᶠ L : ℝ in atTop, ∀ (D : Finset ℕ) (η : ℝ), 0 < η →
      (∀ d ∈ D, 0 < d ∧ Real.log d ≤ 2 * L) →
      (1 / 2 : ℝ) * paddingTiltNormalizer (paddingPrimeSupply (sievePrimesUpTo L) L) *
          (∑ d ∈ D, 1 / (d : ℝ)) ≤
        totalPaddingBinMass D (paddingPrimeSupply (sievePrimesUpTo L) L) L η ∧
      totalPaddingBinMass D (paddingPrimeSupply (sievePrimesUpTo L) L) L η ≤
        paddingTiltNormalizer (paddingPrimeSupply (sievePrimesUpTo L) L) *
          (∑ d ∈ D, 1 / (d : ℝ)) := by
  filter_upwards [eventually_uniform_retained_padding_probability] with L hhalf
  intro D η hη hD
  exact totalPaddingBinMass_bounds D _ (fun _ hp => paddingPrimeSupply_prime hp) hη hhalf hD

/-- Uniform bound S₀≥SV*/2 for the moving exclusion used here.
The tuple product V* remains at least W^J. -/
theorem eventually_uniform_canonical_retained_mass (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (_hL : 1 ≤ L) (η : ℝ), 0 < η →
      let E := sievePrimesUpTo L
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let V := ∏ j, primeHarmonicMass (P j)
      W ^ J ≤ V ∧
        paddingTiltNormalizer (paddingPrimeSupply E L) * V / 2 ≤
          totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η := by
  filter_upwards [eventually_uniform_actual_prime_supplies W hW,
    eventually_uniform_totalPaddingBinMass] with L hs hm
  intro hL η hη
  dsimp only
  let E := sievePrimesUpTo L
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  have hp : ∀ j, ∀ p ∈ P j, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ j l, l ≠ j → Disjoint (P j) (P l) :=
    centeredPrimeBands_disjoint _ _ _ _ (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hmass (j : Fin J) : W ≤ primeHarmonicMass (P j) := by
    simpa only [primeHarmonicMass_eq_sum, P, E, centeredPrimeBands] using (hs.2.2 j.val).2.1
  constructor
  · calc
      W ^ J = ∏ _j : Fin J, W := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by linarith) (fun j _ => hmass j)
  · have ht := (hm (primeTupleDivisors P) η hη (fun d hd =>
        centeredPrimeTuple_log_bound (Real.rpow_pos_of_pos (by linarith) _) hW
          (primeSupplyScale_endpoint W L (by linarith) hL) hd)).1
    rw [primeTupleDivisors_mass P hp hd] at ht
    have he : (∏ j, ∑ p ∈ P j, 1 / (p : ℝ)) = ∏ j, primeHarmonicMass (P j) := by
      simp only [primeHarmonicMass_eq_sum]
    rw [he] at ht
    linarith

end

end LambertDigits.Correlation.Construction
