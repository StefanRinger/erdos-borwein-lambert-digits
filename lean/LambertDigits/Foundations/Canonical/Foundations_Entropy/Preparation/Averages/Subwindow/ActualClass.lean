import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.SingleClassCore
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.ProgressionCosts
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.PhaseShift
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.RationalOrbit

/-!
# The true arithmetic sub-window vector

The finite corner enumeration is used only to fit the common Fourier index.
Each coordinate is the actual length-`ℓ` word of `α_{f,B}` at the exact root
`ceil(n/d)+ℓt`. The conditional lower bound below has no abstract replacement
for that word vector; its two remaining analytic hypotheses concern the
small-prime characteristic functions and the centered far error.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The true sub-window word vector of `α_{f,B}`, with the canonical finite
corner enumeration.
-/
noncomputable def subwindowWords (B D W ℓ : ℕ) (f : ℕ → ℤ) (s n : ℤ) :
    Fin (subwindowCornerCount D W ℓ) → ℕ := fun j =>
  wordCode B ℓ ((B : ℝ) ^ cornerRoot (subwindowCornerEquiv D W ℓ j) s n *
    additiveSeries B f)

/-- The actual arithmetic tail in each enumerated corner.
-/
noncomputable def subwindowTailVector (B D W ℓ : ℕ) (f : ℕ → ℤ) (s n : ℤ) :
    Fin (subwindowCornerCount D W ℓ) → ℝ := fun j =>
  arithmeticTail B f (cornerRoot (subwindowCornerEquiv D W ℓ j) s n)

/-- The small-prime phase vector, before its deterministic shift and dither.
-/
noncomputable def subwindowPhaseVector (B D W ℓ : ℕ) (f : ℕ → ℤ) (L : ℕ)
    (y : ℝ) (s n : ℤ) : Fin (subwindowCornerCount D W ℓ) → ℝ := fun j =>
  cornerPhase B f L y (subwindowCornerEquiv D W ℓ j) s n

/-- Coding the actual tail vector gives exactly the original orbit's word
vector.
-/
theorem gridCode_subwindowTailVector_eq_words {B : ℕ} (hB : B ≠ 0)
    (D W ℓ : ℕ) {f : ℕ → ℤ}
    (hs : Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1))) (s n : ℤ) :
    gridCode (B ^ ℓ) (subwindowTailVector B D W ℓ f s n) =
      subwindowWords B D W ℓ f s n := by
  rw [gridCode_pow_eq_wordCode]
  funext j
  exact (wordCode_pow_mul_additiveSeries_eq hB hs
    (cornerRoot (subwindowCornerEquiv D W ℓ j) s n) ℓ).symm

/-- Conditional true-word lower bound of Proposition after all Fourier,
dither, rounding and arithmetic reconstruction steps. The only open inputs
are the stated small-prime characteristic estimate and centered far-error
budget; the near remainder is the exact integer vector.
-/
theorem subwindowWords_entropy_ge {B D W ℓ M q C : ℕ} [NeZero M]
    (hB : 2 ≤ B) (hℓ : 1 ≤ ℓ) (S : Sample ℤ) {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f)
    (hs : Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)))
    (L H : ℕ) (y : ℝ) (s : ℤ)
    (hn : ∀ n ∈ S.s, 0 ≤ n)
    (hcorner : ∀ n ∈ S.s, ∀ c : SubwindowCorner D W ℓ,
      (c.divisor : ℤ) ∣ n + residueLift c.divisor s)
    (hq : 0 < q) (heven : Even q) (hM : q * (B ^ ℓ) = M)
    (hC : 4 ≤ C) (hlogC : 2 * log (B ^ ℓ : ℕ) + 4 ≤ C) (hdiv : (B ^ ℓ) * C ∣ M)
    (hFM : 2 * ((B ^ ℓ) * C) ≤ M)
    (hE : ∀ c : SubwindowCorner D W ℓ,
      ((B ^ ℓ : ℕ) : ℝ) * S.mean (fun n => |cornerFarError S B f L y H c s n|) ≤ 1 / 10)
    (hmesh : 16 * Real.pi * subwindowCornerCount D W ℓ * (((B ^ ℓ) * C : ℕ) : ℝ) *
      ((2 * ((B ^ ℓ) * C) : ℕ) : ℝ) ^ subwindowCornerCount D W ℓ ≤ M)
    (hsmall : ∀ a : Fin (subwindowCornerCount D W ℓ) → ZMod M,
      a ∈ gridFrequencyBox ((B ^ ℓ) * C) (subwindowCornerCount D W ℓ) →
      a ≠ 0 → boxDitherSpectrum hq a ≠ 0 →
      ‖S.phaseVectorMean (subwindowPhaseVector B D W ℓ f L y s)
        (fun j => (a j).valMinAbs)‖ ≤
          1 / (4 * ((2 * ((B ^ ℓ) * C) : ℕ) : ℝ) ^ subwindowCornerCount D W ℓ)) :
    (subwindowCornerCount D W ℓ : ℝ) * ℓ * logb 2 B - 1 -
        S.H (nearRemainder f L y H) - (21 / 4 : ℝ) * subwindowCornerCount D W ℓ ≤
      S.H (subwindowWords B D W ℓ f s) := by
  let e := subwindowCornerEquiv D W ℓ
  let τ := fun j => cornerDeterministicShift S B f L y H (e j) s
  let A := fun n j => subwindowPhaseVector B D W ℓ f L y s n j + τ j
  let E := fun n j => cornerFarError S B f L y H (e j) s n
  let shift := fun (r : Fin H → ℤ) j => cornerNearMap B (e j) s r
  have hs₀ : 2 ≤ B ^ ℓ := hB.trans ((by simp : B = B ^ 1).le.trans
    (pow_le_pow_right₀ (by omega : 1 ≤ B) hℓ))
  have hrecon : ∀ n ∈ S.s, ∀ j, subwindowTailVector B D W ℓ f s n j =
      A n j + shift (nearRemainder f L y H n) j + E n j := by
    intro n hn' j
    exact cornerTail_eq_reconstruction hB hf hs S L y H (e j) s n
      (hn n hn') (hcorner n hn' (e j))
  have hphase : ∀ a : Fin (subwindowCornerCount D W ℓ) → ZMod M,
      a ∈ gridFrequencyBox ((B ^ ℓ) * C) (subwindowCornerCount D W ℓ) →
      a ≠ 0 → boxDitherSpectrum hq a ≠ 0 →
      ‖S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ ≤
        1 / (4 * ((2 * ((B ^ ℓ) * C) : ℕ) : ℝ) ^ subwindowCornerCount D W ℓ) := by
    intro a ha ha0 hbox
    rw [S.norm_phaseVectorMean_add_const]
    exact hsmall a ha ha0 hbox
  have h := S.singleClass_gridCode_entropy_ge hq heven hs₀ hM hC hlogC hdiv hFM
    A (subwindowTailVector B D W ℓ f s) E (nearRemainder f L y H) shift hrecon
    (fun j => hE (e j)) hmesh hphase
  simp_rw [gridCode_subwindowTailVector_eq_words (by omega : B ≠ 0) D W ℓ hs s] at h
  rw [Nat.cast_pow, logb_pow] at h
  simpa only [mul_assoc] using h

end LambertDigits.Averages
