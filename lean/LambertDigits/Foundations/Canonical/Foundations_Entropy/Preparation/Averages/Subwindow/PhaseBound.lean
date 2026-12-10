import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.PhaseFactorization
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.ActualClass
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandLimit

/-! # The arithmetic subwindow characteristic estimate

The exact phase factorization is inserted into Lemma. Its independent
prime model tends to zero by Lemma, and the explicit CRT rounding term
tends to zero. Thus a nonresonant actual subwindow frequency has the required
small characteristic function for every sufficiently large sample size.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- Reindexing an enumerated Fourier vector as corner coefficients preserves
the actual phase characteristic function.
-/
theorem Sample.phaseVectorMean_subwindow_eq_prod {D W ℓ B : ℕ} (S : Sample ℤ)
    (hB : 2 ≤ B) (f : ℕ → ℤ) (L : ℕ) (y : ℝ) (s : ℤ)
    (a : Fin (subwindowCornerCount D W ℓ) → ℤ) :
    S.phaseVectorMean (subwindowPhaseVector B D W ℓ f L y s) a =
      S.complexMean (fun n => ∏ p : bandPrimes y L,
        primePhase (p : ℕ) (subwindowPhaseCoefficient (B : ℝ) s
          (fun c => a ((subwindowCornerEquiv D W ℓ).symm c))) (f p : ℝ)
          (n : ZMod (p : ℕ))) := by
  unfold Sample.phaseVectorMean
  apply congrArg S.complexMean
  funext n
  have hsum : (∑ j, (a j : ℝ) * subwindowPhaseVector B D W ℓ f L y s n j) =
      ∑ c, (a ((subwindowCornerEquiv D W ℓ).symm c) : ℝ) * cornerPhase B f L y c s n :=
    Fintype.sum_equiv (subwindowCornerEquiv D W ℓ)
      (fun j => (a j : ℝ) * subwindowPhaseVector B D W ℓ f L y s n j)
      (fun c => (a ((subwindowCornerEquiv D W ℓ).symm c) : ℝ) *
        cornerPhase B f L y c s n)
      (fun j => by simp [subwindowPhaseVector])
  rw [hsum]
  exact phaseChar_sum_cornerPhase_eq_prod hB s n _ f L y

/-- The exact band-CRT comparison for the actual enumerated subwindow phase,
with the original `24L` rounding coefficient.
-/
theorem norm_subwindowPhaseVectorMean_sub_primeModel_le {D W ℓ B L : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (s : Fin L)
    (f : ℕ → ℤ) (M F G K u N : ℝ)
    (hf : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ M)
    (hG : 1 ≤ G) (hK : 1 ≤ K)
    (hbudget : 2 * Real.pi * M * subwindowCornerCount D W ℓ * F ≤ G)
    (hu : 48 * (bandScale bandMertensConstant : ℝ) * (G + K + 1) ≤ u)
    (hN : 2 * (L : ℝ) ≤ N) (hy : 4 ≤ N ^ (1 / u))
    (a : Fin (subwindowCornerCount D W ℓ) → ℤ) (ha : ∀ j, |(a j : ℝ)| ≤ F) :
    ‖(progressionSample N L (s : ℕ) hL hN).phaseVectorMean
        (subwindowPhaseVector B D W ℓ f L (N ^ (1 / u)) (s : ℕ)) a -
      subwindowPrimeModel B (s : ℕ)
        (fun c => a ((subwindowCornerEquiv D W ℓ).symm c)) f L (N ^ (1 / u))‖ ≤
      2 * (4 : ℝ) ^ (-(G + K)) + (24 * L / N ^ (7 / 8 : ℝ)) *
        Real.exp (logMertensConstant * G) * (Real.log (6 * N ^ (1 / 8 : ℝ))) ^ G := by
  rw [Sample.phaseVectorMean_subwindow_eq_prod _ hB f L (N ^ (1 / u)) (s : ℕ) a]
  apply bandCRT L s G K u N hL hG hK hu hN hy
  · intro p v
    exact norm_primePhase _ _ _ _
  · intro p
    apply le_trans _ hbudget
    exact sum_norm_subwindowPrimePhase_sub_one_le hB (s : ℕ) _ F M
      (fun c => ha ((subwindowCornerEquiv D W ℓ).symm c)) p (f p)
      (hf p (prime_of_mem_bandPrimes p.property))

/-- For a fixed nonresonant actual Fourier vector, the phase characteristic
is eventually bounded by any target exceeding twice the band truncation
error. The sample is the exact paper progression.
-/
theorem eventually_norm_subwindowPhaseVectorMean_le {D W ℓ B L : ℕ}
    (hB : 2 ≤ B) (hℓ : 1 ≤ ℓ) (hL : 0 < L) (hdL : ∀ d : Fin D, d.val + 1 ∣ L)
    (s : Fin L) (f : ℕ → ℤ) (M F G K u ε : ℝ)
    (hf : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ M)
    (hdiv : HasDivergentActivePrimes f) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (hbudget : 2 * Real.pi * M * subwindowCornerCount D W ℓ * F ≤ G)
    (hu : 48 * (bandScale bandMertensConstant : ℝ) * (G + K + 1) ≤ u)
    (hu0 : 0 < u) (hε : 0 < ε) (herror : 2 * (4 : ℝ) ^ (-(G + K)) ≤ ε / 2)
    (a : Fin (subwindowCornerCount D W ℓ) → ℤ) (ha : ∀ j, |(a j : ℝ)| ≤ F)
    (hnonres : ∃ d, subwindowPhasePolynomial B
      (fun c => a ((subwindowCornerEquiv D W ℓ).symm c)) d ≠ 0) :
    ∀ᶠ N : ℝ in atTop, ∀ hN : 2 * (L : ℝ) ≤ N,
      ‖(progressionSample N L (s : ℕ) hL hN).phaseVectorMean
        (subwindowPhaseVector B D W ℓ f L (N ^ (1 / u)) (s : ℕ)) a‖ ≤ ε := by
  have hmodel := (tendsto_subwindowPrimeModel_zero hB hℓ hL hdL (s : ℕ)
    (fun c => a ((subwindowCornerEquiv D W ℓ).symm c)) hnonres f M hf hdiv).comp
      (tendsto_primeCutoff_atTop hu0)
  have hsmall := hmodel.norm.eventually_lt_const
    (by simpa only [norm_zero] using (show 0 < ε / 4 by positivity))
  have hround := (tendsto_bandCRT_rounding L G logMertensConstant).eventually_lt_const
    (by positivity : 0 < ε / 4)
  filter_upwards [hsmall, hround, (tendsto_primeCutoff_atTop hu0).eventually_ge_atTop 4]
    with N hm hr hy
  intro hN
  have hcrt := norm_subwindowPhaseVectorMean_sub_primeModel_le hB hL s f M F G K u N
    hf hG hK hbudget hu hN hy a ha
  have htri := norm_add_le
    ((progressionSample N L (s : ℕ) hL hN).phaseVectorMean
      (subwindowPhaseVector B D W ℓ f L (N ^ (1 / u)) (s : ℕ)) a -
      subwindowPrimeModel B (s : ℕ)
        (fun c => a ((subwindowCornerEquiv D W ℓ).symm c)) f L (N ^ (1 / u)))
    (subwindowPrimeModel B (s : ℕ)
      (fun c => a ((subwindowCornerEquiv D W ℓ).symm c)) f L (N ^ (1 / u)))
  rw [sub_add_cancel] at htri
  dsimp only [Function.comp_def] at hm
  linarith

end LambertDigits.Averages
