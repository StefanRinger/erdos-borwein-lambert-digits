import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.SubsetTomography
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.SelectedPhase
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.Admissibility
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.DitherGridChoice

/-! # Uniform arithmetic tomography for every selected family

The common threshold is chosen before the residue class and before the finite
dilation family. The variance constant is the one from Proposition, and
the original polynomial cutoff and full-vector Fourier grid are unchanged.
-/

open Finset Filter Real
open scoped Topology

namespace LambertDigits.Averages

/-- **Addendum Proposition.** Every dilation sub-family satisfies the
unnormalized entropy bound, with cost only at `readOffsets`. The same sample
threshold works for all residue classes and all sub-families.
-/
theorem exists_uniform_subset_entropy_budget :
    ∃ Cvar : ℝ, 1 ≤ Cvar ∧ ∀ B : ℕ, 2 ≤ B → ∀ M : ℝ, 0 ≤ M →
      ∀ᶠ D : ℕ in atTop, 1 ≤ subwindowLength B D ∧ 0 < subwindowSize B D ∧
        ∀ f : ℕ → ℤ, IsCompletelyAdditive f → PrimeBound f M →
          HasDivergentActivePrimes f →
        ∃ N₀ : ℝ, 2 * (Nat.lcmUpto D : ℝ) ≤ N₀ ∧
          ∀ (N : ℝ) (hN : 2 * (Nat.lcmUpto D : ℝ) ≤ N), N₀ ≤ N →
          ∀ s : ℤ, 0 ≤ s → s < (Nat.lcmUpto D : ℤ) → ∀ A : Finset (Fin D),
          (subsetCornerCount A (D ^ 3) (subwindowLength B D) : ℝ) *
              subwindowLength B D * logb 2 B -
              (readOffsets A (D ^ 3 + D ^ 2) s).card *
                (logb 2 (subwindowVariance (bandScale bandMertensConstant) Cvar M D + 1) / 2 + 6) -
              (21 / 4 : ℝ) * subsetCornerCount A (D ^ 3) (subwindowLength B D) - 1 ≤
            (progressionSample N (Nat.lcmUpto D) s (Nat.lcmUpto_pos D) hN).H
              (subsetWords B A (D ^ 3) (subwindowLength B D) f s) := by
  classical
  obtain ⟨Cvar, hCvar, hvar⟩ := proposition_3_1
  refine ⟨Cvar, hCvar, ?_⟩
  intro B hB M hM
  filter_upwards [eventually_subwindow_admissible hB (bandScale bandMertensConstant)
    (show 0 ≤ Cvar by linarith) hM] with D hparam
  obtain ⟨hD, hℓ, hT, hfejer, hmoderate⟩ := hparam
  refine ⟨hℓ, hT, ?_⟩
  intro f hf hfM hactive
  let u := subwindowPrimeCutoff (bandScale bandMertensConstant) D M
  have hu : 10 ≤ u := ten_le_subwindowPrimeCutoff (by omega) hM
  have hV : 0 ≤ subwindowVariance (bandScale bandMertensConstant) Cvar M D :=
    remainderVarianceBudget_nonneg (by linarith) (by omega) hu
  have hs₀ : 0 < subwindowGridBase B D := pow_pos (by omega : 0 < B) _
  have hs₀r : (0 : ℝ) < subwindowGridBase B D := by exact_mod_cast hs₀
  obtain ⟨q, Mgrid, hq, heven, hgrid, hdiv, hFM, hmesh⟩ :=
    exists_even_dither_grid hs₀ (by omega : 0 < D) (subwindowSize B D)
  have hgrid0 : 0 < Mgrid := hgrid ▸ Nat.mul_pos hq hs₀
  let : NeZero Mgrid := ⟨hgrid0.ne'⟩
  obtain ⟨Np, _hNp, hphase⟩ := exists_selected_subwindow_phase_bound hB (by omega) hℓ
    hM hfM hactive hq hgrid (by exact (Nat.le_mul_of_pos_left _ (by omega)).trans hFM)
  obtain ⟨Nv, hNv, hvarN⟩ := hvar f M hf hfM D (by omega) u hu
  have hε : 0 < 1 / (20 * (subwindowGridBase B D : ℝ)) := by positivity
  have hremote := (tendsto_remoteTailBudget hB (D ^ 3) D hM).eventually (Iio_mem_nhds hε)
  have hh := tendsto_sqrt_atTop.eventually_ge_atTop (10 * ((D ^ 3 + D ^ 2 : ℕ) : ℝ))
  obtain ⟨Nc, hcost⟩ := eventually_atTop.mp (hremote.and hh)
  refine ⟨max (max Nv Np) Nc, hNv.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N hN hcut s hs hsL A₀
  have hNvN : Nv ≤ N := (le_max_left Nv Np).trans ((le_max_left _ _).trans hcut)
  have hNpN : Np ≤ N := (le_max_right Nv Np).trans ((le_max_left _ _).trans hcut)
  have hNcN : Nc ≤ N := (le_max_right _ _).trans hcut
  let S := progressionSample N (Nat.lcmUpto D) s (Nat.lcmUpto_pos D) hN
  let y := N ^ (1 / u)
  have hvariance : ∀ r : ℤ, 1 ≤ r → (r : ℝ) ≤ sqrt N / 10 →
      S.variance (fun n => arithmeticRemainder f (Nat.lcmUpto D) y (n + r)) ≤
        subwindowVariance (bandScale bandMertensConstant) Cvar M D :=
    fun r hr hrN => hvarN N hN hNvN s r hs hsL hr hrN
  have hnear : ((D ^ 3 + D ^ 2 : ℕ) : ℝ) ≤ sqrt N / 10 := by
    have h := (hcost N hNcN).2
    linarith
  have hH : D ^ 3 + D * D = D ^ 3 + D ^ 2 := by ring
  have hcostN := progression_near_far_costs (W := D ^ 3) (k := D) hB hℓ hf hM hfM
    hN hV y s (by simpa only [hH] using hnear) hvariance
  rw [hH] at hcostN
  have hfar : ∀ c : SubwindowCorner D (D ^ 3) (subwindowLength B D),
      (subwindowGridBase B D : ℝ) * S.mean (fun n =>
        |cornerFarError S B f (Nat.lcmUpto D) y (D ^ 3 + D ^ 2) c s n|) ≤ 1 / 10 := by
    intro c
    have h := mul_le_mul_of_nonneg_left (hcostN.2 c) hs₀r.le
    have hr := mul_le_mul_of_nonneg_left (hcost N hNcN).1.le hs₀r.le
    have heq : (subwindowGridBase B D : ℝ) *
        (1 / (20 * (subwindowGridBase B D : ℝ))) = 1 / 20 := by field_simp
    rw [heq] at hr
    have hm : (subwindowGridBase B D : ℝ) *
        (sqrt (subwindowVariance (bandScale bandMertensConstant) Cvar M D) /
          (B : ℝ) ^ D) ≤ 1 / 20 := by
      simpa only [subwindowModerateBudget, mul_div_assoc] using hmoderate
    nlinarith only [h, hr, hm]
  have hrem := subsetRemainder_entropy_le S f (Nat.lcmUpto D) y A₀
    (D ^ 3 + D ^ 2) s hV (fun r hr hrH => hvariance r (by exact_mod_cast hr)
      ((by exact_mod_cast hrH : (r : ℝ) ≤ ((D ^ 3 + D ^ 2 : ℕ) : ℝ)).trans hnear))
  have hseries := IsArithmeticAdditive.summable_series hf.isArithmeticAdditive hM
    (hf.primePowerBound hfM) hB
  have hn : ∀ n ∈ S.s, 0 ≤ n := by
    intro n hn
    have h := (mem_progressionSet_iff (Nat.lcmUpto_pos D) s n).mp hn
    have hN0 : (0 : ℝ) ≤ N := le_trans (by positivity) hN
    exact_mod_cast hN0.trans h.1.le
  have hsmall : ∀ a : Fin (subwindowSize B D) → ZMod Mgrid,
      a ∈ gridFrequencyBox (subwindowFrequency B D) (subwindowSize B D) →
      a ≠ 0 → boxDitherSpectrum hq a ≠ 0 →
      ‖S.phaseVectorMean
        (subwindowPhaseVector B D (D ^ 3) (subwindowLength B D) f (Nat.lcmUpto D) y s)
        (fun j => (a j).valMinAbs)‖ ≤
          1 / (4 * ((2 * subwindowFrequency B D : ℕ) : ℝ) ^ subwindowSize B D) := by
    let sf : Fin (Nat.lcmUpto D) := ⟨s.toNat, by omega⟩
    intro a ha ha0 hbox
    have h := hphase N hNpN sf a hN ha ha0 hbox
    simpa only [sf, Int.toNat_of_nonneg hs] using h
  have hcode := subsetWords_entropy_ge hB hℓ S hf hseries (Nat.lcmUpto D)
    (D ^ 3 + D ^ 2) y s A₀ hn (fun n hn c => progression_corner_dvd s c hn)
    hq heven hgrid hD hfejer
    ((dvd_mul_left (subwindowGridBase B D * D) 2).trans hdiv) hFM hfar
    (by simpa only [subwindowSize, subwindowWidth, subwindowGridBase, Nat.cast_mul]
      using hmesh) hsmall
  linarith

end LambertDigits.Averages
