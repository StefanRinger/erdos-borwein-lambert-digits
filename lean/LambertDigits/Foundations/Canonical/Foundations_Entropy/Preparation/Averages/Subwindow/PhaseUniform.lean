import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.PhaseBound
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.DitherResonance

/-! # A uniform threshold for all arithmetic phase frequencies

The grid has finitely many frequencies and the progression modulus has finitely
many residue classes. The individual nonresonant phase estimates therefore
share one sample threshold. Resonant nonzero frequencies are removed exactly
by the discrete box factor, as in Lemma.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- The centered integer coordinates of a grid-box frequency obey the same
real cutoff bound used in the local CRT budget.
-/
theorem abs_valMinAbs_le_of_mem_gridFrequencyBox {M T F : ℕ} [NeZero M]
    (a : Fin T → ZMod M) (ha : a ∈ gridFrequencyBox F T) (j : Fin T) :
    |((a j).valMinAbs : ℝ)| ≤ F := by
  have h := ((mem_gridFrequencyBox_iff F a).mp ha j).le
  have hcast : ((a j).valMinAbs.natAbs : ℝ) ≤ F := by exact_mod_cast h
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact hcast

/-- A surviving nonzero dither frequency has an actual nonzero subwindow
positional polynomial.
-/
theorem exists_nonresonant_subwindowPhasePolynomial {D W ℓ B M q F : ℕ} [NeZero M]
    (hB : 0 < B) (hq : 0 < q) (hM : q * B ^ ℓ = M) (hFM : F ≤ M)
    (a : Fin (subwindowCornerCount D W ℓ) → ZMod M)
    (ha : a ∈ gridFrequencyBox F (subwindowCornerCount D W ℓ)) (ha0 : a ≠ 0)
    (hbox : boxDitherSpectrum hq a ≠ 0) :
    ∃ d, subwindowPhasePolynomial B
      (fun c => (a ((subwindowCornerEquiv D W ℓ).symm c)).valMinAbs) d ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_nonresonant_of_boxDitherSpectrum_ne_zero
    (fun d : Fin D => subwindowBlockCount W ℓ (d.val + 1))
    (subwindowCornerEquiv D W ℓ) hq (pow_pos hB ℓ) hM hFM a ha ha0 hbox
  exact ⟨d, by simpa only [subwindowPhasePolynomial, Nat.cast_pow] using hd⟩

/-- The actual subwindow characteristic estimate is uniform over every
surviving grid frequency and every residue class, with one eventual sample
threshold.
-/
theorem eventually_subwindow_phase_bound {D W ℓ B L M q F : ℕ} [NeZero M]
    (hB : 2 ≤ B) (hℓ : 1 ≤ ℓ) (hL : 0 < L) (hdL : ∀ d : Fin D, d.val + 1 ∣ L)
    (f : ℕ → ℤ) (M_f G K u : ℝ)
    (hf : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ M_f)
    (hdiv : HasDivergentActivePrimes f) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (hbudget : 2 * Real.pi * M_f * subwindowCornerCount D W ℓ * F ≤ G)
    (hu : 48 * (bandScale bandMertensConstant : ℝ) * (G + K + 1) ≤ u)
    (hu0 : 0 < u) (hF : 0 < F) (hq : 0 < q) (hM : q * B ^ ℓ = M) (hFM : F ≤ M)
    (herror : 2 * (4 : ℝ) ^ (-(G + K)) ≤
      1 / (8 * ((2 * F : ℕ) : ℝ) ^ subwindowCornerCount D W ℓ)) :
    ∀ᶠ N : ℝ in atTop, ∀ (s : Fin L)
      (a : Fin (subwindowCornerCount D W ℓ) → ZMod M) (hN : 2 * (L : ℝ) ≤ N),
      a ∈ gridFrequencyBox F (subwindowCornerCount D W ℓ) → a ≠ 0 →
      boxDitherSpectrum hq a ≠ 0 →
      ‖(progressionSample N L (s : ℕ) hL hN).phaseVectorMean
        (subwindowPhaseVector B D W ℓ f L (N ^ (1 / u)) (s : ℕ))
        (fun j => (a j).valMinAbs)‖ ≤
          1 / (4 * ((2 * F : ℕ) : ℝ) ^ subwindowCornerCount D W ℓ) := by
  apply eventually_all.mpr
  intro s
  apply eventually_all.mpr
  intro a
  by_cases ha : a ∈ gridFrequencyBox F (subwindowCornerCount D W ℓ)
  · by_cases ha0 : a ≠ 0
    · by_cases hbox : boxDitherSpectrum hq a ≠ 0
      · have hnonres := exists_nonresonant_subwindowPhasePolynomial
          (by omega : 0 < B) hq hM hFM a ha ha0 hbox
        have hε : 0 < 1 / (4 * ((2 * F : ℕ) : ℝ) ^ subwindowCornerCount D W ℓ) := by
          positivity
        have herr : 2 * (4 : ℝ) ^ (-(G + K)) ≤
            (1 / (4 * ((2 * F : ℕ) : ℝ) ^ subwindowCornerCount D W ℓ)) / 2 := by
          convert herror using 1
          ring
        have h := eventually_norm_subwindowPhaseVectorMean_le hB hℓ hL hdL s f M_f
          (F : ℝ) G K u _ hf hdiv hG hK hbudget hu hu0 hε herr
          (fun j => (a j).valMinAbs) (abs_valMinAbs_le_of_mem_gridFrequencyBox a ha) hnonres
        exact h.mono fun N hN hbound _ _ _ => hN hbound
      · exact Eventually.of_forall fun _ _ _ _ h => (hbox h).elim
    · exact Eventually.of_forall fun _ _ _ h => (ha0 h).elim
  · exact Eventually.of_forall fun _ _ h => (ha h).elim

/-- **Completed arithmetic phase input to Proposition.** A concrete common
threshold controls the actual phase vector on every progression class and every
surviving grid frequency. All coefficient, resonance, Euler-product and CRT
steps are proved; only the displayed parameter inequalities need instantiation.
-/
theorem exists_subwindow_phase_bound {D W ℓ B L M q F : ℕ} [NeZero M]
    (hB : 2 ≤ B) (hℓ : 1 ≤ ℓ) (hL : 0 < L) (hdL : ∀ d : Fin D, d.val + 1 ∣ L)
    (f : ℕ → ℤ) (M_f G K u : ℝ)
    (hf : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ M_f)
    (hdiv : HasDivergentActivePrimes f) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (hbudget : 2 * Real.pi * M_f * subwindowCornerCount D W ℓ * F ≤ G)
    (hu : 48 * (bandScale bandMertensConstant : ℝ) * (G + K + 1) ≤ u)
    (hu0 : 0 < u) (hF : 0 < F) (hq : 0 < q) (hM : q * B ^ ℓ = M) (hFM : F ≤ M)
    (herror : 2 * (4 : ℝ) ^ (-(G + K)) ≤
      1 / (8 * ((2 * F : ℕ) : ℝ) ^ subwindowCornerCount D W ℓ)) :
    ∃ N₀ : ℝ, 2 * (L : ℝ) ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (s : Fin L) (a : Fin (subwindowCornerCount D W ℓ) → ZMod M)
        (hN : 2 * (L : ℝ) ≤ N),
      a ∈ gridFrequencyBox F (subwindowCornerCount D W ℓ) → a ≠ 0 →
      boxDitherSpectrum hq a ≠ 0 →
      ‖(progressionSample N L (s : ℕ) hL hN).phaseVectorMean
        (subwindowPhaseVector B D W ℓ f L (N ^ (1 / u)) (s : ℕ))
        (fun j => (a j).valMinAbs)‖ ≤
          1 / (4 * ((2 * F : ℕ) : ℝ) ^ subwindowCornerCount D W ℓ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_subwindow_phase_bound hB hℓ hL hdL
    f M_f G K u hf hdiv hG hK hbudget hu hu0 hF hq hM hFM herror)
  refine ⟨max N₀ (2 * L), le_max_right _ _, ?_⟩
  intro N hN
  exact hN₀ N ((le_max_left _ _).trans hN)

end LambertDigits.Averages
