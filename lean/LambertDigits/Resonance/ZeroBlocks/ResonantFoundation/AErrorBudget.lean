import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AClassBound

/-!
# A uniform explicit error, independent of the AP representative

Every term is the output of a proved finite calculation: the Taylor remainder,
the sieve, collision and local-atom errors, and the marked small-sum moment.
The definition contains no zero-hit or zero-word probability.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def aMomentError (P : Finset ℕ) (J cut : ℕ)
    (ε rem atom C : ℝ) (s : ℕ) : ℝ :=
  ε * C ^ s / (s.factorial : ℝ) +
    (if 2 ≤ s then (J : ℝ) ^ 2 * (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) *
      C ^ (s - 2) / ((s - 2).factorial : ℝ) else 0) +
    ((J : ℝ) * cut) ^ s * rem +
      (s : ℝ) ^ 2 * atom * C ^ (s - 1) / (s.factorial : ℝ)

noncomputable def aFiniteError (P : Finset ℕ) (J c t L₀ k q : ℕ)
    (cut ε rem atom C Csm : ℝ) : ℝ :=
  2 * (Real.exp 1 * C / (2 * k : ℝ)) ^ (2 * k) +
    (∑ s ∈ range (2 * k), aMomentError P J ⌊cut⌋₊ ε rem atom C s) +
    ((1 + ε) * (Csm + q) ^ q + ((J : ℝ) * ⌊cut⌋₊) ^ q * rem) /
      ((c : ℝ) ^ (t * L₀) / 4) ^ q

theorem aMomentError_nonneg (P : Finset ℕ) (J cut : ℕ)
    {ε rem atom C : ℝ} (hε : 0 ≤ ε) (hrem : 0 ≤ rem)
    (hatom : 0 ≤ atom) (hC : 0 ≤ C) (s : ℕ) :
    0 ≤ aMomentError P J cut ε rem atom C s := by
  unfold aMomentError
  split_ifs <;> positivity

theorem aFiniteError_nonneg (P : Finset ℕ) (J c t L₀ k q : ℕ)
    (cut : ℝ) {ε rem atom C Csm : ℝ} (hε : 0 ≤ ε) (hrem : 0 ≤ rem)
    (hatom : 0 ≤ atom) (hC : 0 ≤ C) (hCsm : 0 ≤ Csm) :
    0 ≤ aFiniteError P J c t L₀ k q cut ε rem atom C Csm := by
  unfold aFiniteError
  have hs : 0 ≤ ∑ s ∈ range (2 * k), aMomentError P J ⌊cut⌋₊ ε rem atom C s :=
    sum_nonneg fun s hs => aMomentError_nonneg P J ⌊cut⌋₊ hε hrem hatom hC s
  positivity

theorem ArithmeticSieveData.explicitMomentError_eq (D : ArithmeticSieveData)
    (cut : ℕ) (ε rem atom C : ℝ) (s : ℕ) :
    D.explicitMomentError cut ε rem atom C s =
      aMomentError D.primes D.shifts.card cut ε rem atom C s := rfl

end LambertDigits.Digits.Foundation.Resonant
