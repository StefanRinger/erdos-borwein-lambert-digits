import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.SubsetUniform
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.OctaveWeights
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.CornerEntropy

/-!
# Exact residue averaging for octave tomography

The lower entropy bound may depend on the residue class. Concavity retains
its exact uniform average, which turns the number of covered remainder sites
into the horizon times `octaveDensity`. The final comparison uses the actual
dyadic laws and the explicit block-multiplicity weights.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- Class-dependent entropy lower bounds pass through uniform residue mixing
and the genuine dyadic corner-law comparison. -/
theorem eventually_sum_subsetCornerEntropy_ge {B L D W ℓ : ℕ} (hB : 0 < B)
    (hL : 0 < L) (hℓ : 1 ≤ ℓ)
    (hdiv : ∀ c : SubwindowCorner D W ℓ, c.divisor ∣ L)
    (A : Finset (Fin D)) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ hN : 2 * (L : ℝ) ≤ N, ∀ a : Fin L → ℝ,
      (∀ s : Fin L, a s ≤ (progressionSample N L s.val hL hN).H
        (fun n j => cornerCode B α (subsetCornerEquiv A W ℓ j).val s.val n)) →
      (∑ s : Fin L, a s) / L ≤
        (∑ c : SubsetCorner A W ℓ,
          blockEntropy B ℓ (dyadicFreq B ℓ α (N / c.val.divisor))) +
            (subsetCornerCount A W ℓ : ℝ) * ε := by
  classical
  filter_upwards [eventually_cornerEntropy_close hB hL hℓ hdiv α hε]
    with N hclose
  intro hN a hclass
  let X : (Σ _s : Fin L, ℤ) → Fin (subsetCornerCount A W ℓ) → ℕ :=
    fun p j => cornerCode B α (subsetCornerEquiv A W ℓ j).val p.1.val p.2
  have hconc := (Sample.uniformOn (univ : Finset (Fin L)) ⟨⟨0, hL⟩, mem_univ _⟩).H_mixture_ge_average
    (fun s => progressionSample N L s.val hL hN) X
  have hconc' : (∑ s : Fin L, (progressionSample N L s.val hL hN).H
      (fun n => X ⟨s, n⟩)) / L ≤ (progressionMixture N L hL hN).H X := by
    simpa only [Sample.uniformOn, card_univ, Fintype.card_fin,
      one_div_mul_eq_div, ← sum_div, progressionMixture] using hconc
  have hmix : (∑ s : Fin L, a s) / L ≤ (progressionMixture N L hL hN).H X :=
    (div_le_div_of_nonneg_right (sum_le_sum (fun s _ => hclass s))
      (Nat.cast_nonneg L)).trans hconc'
  have hpi := (progressionMixture N L hL hN).H_pi_le_sum_bits X
  have hbound : (∑ j : Fin (subsetCornerCount A W ℓ),
      (progressionMixture N L hL hN).H (fun p => X p j)) ≤
      ∑ j : Fin (subsetCornerCount A W ℓ),
        (blockEntropy B ℓ (dyadicFreq B ℓ α
          (N / (subsetCornerEquiv A W ℓ j).val.divisor)) + ε) := by
    apply sum_le_sum
    intro j _
    have h := (abs_le.mp (hclose hN (subsetCornerEquiv A W ℓ j).val)).2
    simpa only [add_comm] using (sub_le_iff_le_add.mp h)
  have heq : (∑ j : Fin (subsetCornerCount A W ℓ), blockEntropy B ℓ
      (dyadicFreq B ℓ α (N / (subsetCornerEquiv A W ℓ j).val.divisor))) =
      ∑ c : SubsetCorner A W ℓ, blockEntropy B ℓ (dyadicFreq B ℓ α (N / c.val.divisor)) :=
    Fintype.sum_equiv (subsetCornerEquiv A W ℓ) _ _ (fun _ => rfl)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, heq] at hbound
  exact hmix.trans (hpi.trans hbound)

/-- **Octave tomography, raw long-word estimate.** The only entropy losses
are the exact average remainder cost, the unchanged `21/4` cost per corner,
one common bit, and an arbitrarily small dyadic-comparison tolerance. -/
theorem exists_octave_weighted_long_entropy_raw :
    ∃ Cvar : ℝ, 1 ≤ Cvar ∧ ∀ B : ℕ, 2 ≤ B → ∀ M : ℝ, 0 ≤ M →
      ∀ᶠ D : ℕ in atTop, 2 ≤ D ∧ 1 ≤ subwindowLength B D ∧ 0 < octaveSize B D ∧
        ∀ f : ℕ → ℤ, IsCompletelyAdditive f → PrimeBound f M →
          HasDivergentActivePrimes f → ∀ ε > 0, ∀ᶠ N : ℝ in atTop,
        (subwindowLength B D : ℝ) * logb 2 B -
          (octaveDensity D * subwindowNearBudget (bandScale bandMertensConstant) Cvar M D +
            (21 / 4 : ℝ) * octaveSize B D + 1) / octaveSize B D - ε ≤
          ∑ d : Fin D, octaveFinWeight B D d *
            blockEntropy B (subwindowLength B D)
              (dyadicFreq B (subwindowLength B D) (additiveSeries B f)
                (N / (d.val + 1 : ℕ))) := by
  classical
  obtain ⟨Cvar, hCvar, hsubset⟩ := exists_uniform_subset_entropy_budget
  refine ⟨Cvar, hCvar, ?_⟩
  intro B hB M hM
  filter_upwards [hsubset B hB M hM, eventually_ge_atTop 2] with D hsubsetD hD
  obtain ⟨hℓ, _hTfull, hclasses⟩ := hsubsetD
  have hT := octaveSize_pos hD hℓ
  refine ⟨hD, hℓ, hT, ?_⟩
  intro f hf hfM hactive ε hε
  obtain ⟨N₀, hN₀, hclass⟩ := hclasses f hf hfM hactive
  have havg := eventually_sum_subsetCornerEntropy_ge (by omega : 0 < B)
    (Nat.lcmUpto_pos D) hℓ
    (fun c : SubwindowCorner D (D ^ 3) (subwindowLength B D) => c.divisor_dvd_lcmUpto)
    (octaveFamily D) (additiveSeries B f) hε
  filter_upwards [havg, eventually_ge_atTop N₀] with N hmean hlarge
  have hN : 2 * (Nat.lcmUpto D : ℝ) ≤ N := hN₀.trans hlarge
  let a := fun s : Fin (Nat.lcmUpto D) =>
    (octaveSize B D : ℝ) * subwindowLength B D * logb 2 B -
      (readOffsets (octaveFamily D) (D ^ 3 + D ^ 2) (s.val : ℤ)).card *
        (logb 2 (subwindowVariance (bandScale bandMertensConstant) Cvar M D + 1) / 2 + 6) -
      (21 / 4 : ℝ) * octaveSize B D - 1
  have hc : ∀ s : Fin (Nat.lcmUpto D), a s ≤
      (progressionSample N (Nat.lcmUpto D) s.val (Nat.lcmUpto_pos D) hN).H
        (fun n j => cornerCode B (additiveSeries B f)
          (subsetCornerEquiv (octaveFamily D) (D ^ 3) (subwindowLength B D) j).val s.val n) := by
    intro s
    have h := hclass N hN hlarge s.val (by positivity) (by exact_mod_cast s.isLt) (octaveFamily D)
    have heq : subsetWords B (octaveFamily D) (D ^ 3) (subwindowLength B D) f s.val =
        fun n j => cornerCode B (additiveSeries B f)
          (subsetCornerEquiv (octaveFamily D) (D ^ 3) (subwindowLength B D) j).val s.val n := by
      funext n j
      exact subsetWords_apply B (octaveFamily D) (D ^ 3) (subwindowLength B D) f s.val n j
    rw [heq] at h
    simpa only [octaveSize, a] using h
  have hbound := hmean hN a hc
  have hL0 : (Nat.lcmUpto D : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcmUpto_pos D).ne'
  have hcount := (div_eq_iff hL0).mp (average_card_readOffsets_octave D (D ^ 3 + D ^ 2))
  have ha : (∑ s : Fin (Nat.lcmUpto D), a s) / Nat.lcmUpto D =
      (octaveSize B D : ℝ) * subwindowLength B D * logb 2 B -
        (octaveDensity D * subwindowNearBudget (bandScale bandMertensConstant) Cvar M D +
          (21 / 4 : ℝ) * octaveSize B D + 1) := by
    simp only [a, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_mul, mul_one]
    rw [hcount]
    simp only [subwindowNearBudget, Nat.cast_add, Nat.cast_pow]
    field_simp
    ring
  rw [ha] at hbound
  have hTr : (0 : ℝ) < octaveSize B D := by exact_mod_cast hT
  have hweighted : (octaveSize B D : ℝ) *
      (∑ d : Fin D, octaveFinWeight B D d * blockEntropy B (subwindowLength B D)
        (dyadicFreq B (subwindowLength B D) (additiveSeries B f) (N / (d.val + 1 : ℕ)))) =
      ∑ c : SubsetCorner (octaveFamily D) (D ^ 3) (subwindowLength B D),
        blockEntropy B (subwindowLength B D)
          (dyadicFreq B (subwindowLength B D) (additiveSeries B f) (N / c.val.divisor)) := by
    let F := fun d : ℕ => blockEntropy B (subwindowLength B D)
      (dyadicFreq B (subwindowLength B D) (additiveSeries B f) (N / d))
    change (octaveSize B D : ℝ) *
      (∑ d : Fin D, octaveFinWeight B D d * F (d.val + 1)) =
        ∑ c : SubsetCorner (octaveFamily D) (D ^ 3) (subwindowLength B D), F c.val.divisor
    rw [sum_octaveFinWeight_mul B D F, sum_octaveWeight_mul B D F]
    exact mul_div_cancel₀ _ hTr.ne'
  apply le_of_mul_le_mul_left (a := (octaveSize B D : ℝ)) _ hTr
  rw [hweighted]
  have hcancel : (octaveSize B D : ℝ) *
      ((subwindowLength B D : ℝ) * logb 2 B -
        (octaveDensity D * subwindowNearBudget (bandScale bandMertensConstant) Cvar M D +
          (21 / 4 : ℝ) * octaveSize B D + 1) / octaveSize B D - ε) =
      (octaveSize B D : ℝ) * subwindowLength B D * logb 2 B -
        (octaveDensity D * subwindowNearBudget (bandScale bandMertensConstant) Cvar M D +
          (21 / 4 : ℝ) * octaveSize B D + 1) - octaveSize B D * ε := by
    field_simp
  rw [hcancel]
  change _ ≤ _ + (octaveSize B D : ℝ) * ε at hbound
  linarith

end LambertDigits.Averages
