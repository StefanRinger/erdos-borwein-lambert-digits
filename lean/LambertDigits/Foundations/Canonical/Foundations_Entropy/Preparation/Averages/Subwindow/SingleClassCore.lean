import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.EntropyTransfer
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.DitherMoment

/-! # The single-class entropy core of Proposition

Finite Fourier smoothing and the exact arithmetic reconstruction are combined
on one common finite sample. The conclusion concerns the true vector on the
original sample. The remaining arithmetic hypotheses are explicit: small
nonzero characteristic functions and a mean bound for the centered far error.
-/

namespace LambertDigits.Averages.Sample

variable {ι β : Type*} [DecidableEq β] (S : Sample ι)
variable {T M q s₀ C : ℕ} [NeZero M]

/-- The analytic single-class core of Proposition: the true code loses at
most `H(R)+(21/4)T+1` bits from full grid entropy. No independence of the
arithmetic observables is assumed; only the added dither is independent.
-/
theorem singleClass_gridCode_entropy_ge
    (hq : 0 < q) (heven : Even q) (hs₀ : 2 ≤ s₀) (hM : q * s₀ = M)
    (hC : 4 ≤ C) (hlogC : 2 * Real.log s₀ + 4 ≤ C) (hdiv : s₀ * C ∣ M)
    (hFM : 2 * (s₀ * C) ≤ M) (A Z E : ι → Fin T → ℝ)
    (R : ι → β) (shift : β → Fin T → ℝ)
    (hrecon : ∀ i ∈ S.s, ∀ j, Z i j = A i j + shift (R i) j + E i j)
    (hE : ∀ j, (s₀ : ℝ) * S.mean (fun i => |E i j|) ≤ 1 / 10)
    (hmesh : 16 * Real.pi * T * ((s₀ * C : ℕ) : ℝ) *
      ((2 * (s₀ * C) : ℕ) : ℝ) ^ T ≤ M)
    (hsmall : ∀ (a : Fin T → ZMod M), a ∈ gridFrequencyBox (s₀ * C) T →
      a ≠ 0 → boxDitherSpectrum hq a ≠ 0 →
      ‖S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ ≤
        1 / (4 * ((2 * (s₀ * C) : ℕ) : ℝ) ^ T)) :
    T * Real.logb 2 s₀ - 1 - S.H R - (21 / 4 : ℝ) * T ≤
      S.H (fun i => gridCode s₀ (Z i)) := by
  have hs₀' : 0 < s₀ := by omega
  have hF : 0 < s₀ * C := Nat.mul_pos hs₀' (by omega)
  let Q := S.dither T hq hF (by omega : s₀ * C ≤ M)
  have hY := S.dither_gridCode_H_ge hq hs₀' hM hF hFM A hmesh hsmall
  have hΔ := S.dither_scaled_mean_error_sub_noise_le_two
    hq heven hs₀' hM hC hlogC hdiv hFM E hE
  have hr : ∀ p ∈ Q.s, ∀ j, Z p.1 j = discreteDitherReal A p j +
      shift (R p.1) j + (E p.1 j - boxFejerReal q p.2 j) := by
    intro p hp j
    have hp' : p.1 ∈ S.s := (Finset.mem_product.mp hp).1
    rw [hrecon p.1 hp' j]
    dsimp only [discreteDitherReal, Pi.add_apply]
    ring
  have h := Q.H_gridCode_reconstruction_ge_of_cost hs₀
    (discreteDitherReal A) (fun p => Z p.1)
    (fun p j => E p.1 j - boxFejerReal q p.2 j)
    (fun p => R p.1) shift hr hΔ hY le_rfl
  change T * Real.logb 2 s₀ - 1 - Q.H (fun p => R p.1) - (21 / 4 : ℝ) * T ≤
    Q.H (fun p => gridCode s₀ (Z p.1)) at h
  have hR := S.H_dither_fst (T := T) hq hF (by omega : s₀ * C ≤ M) R
  have hZ := S.H_dither_fst (T := T) hq hF (by omega : s₀ * C ≤ M)
    (fun i => gridCode s₀ (Z i))
  dsimp only [Q] at h
  rw [hR, hZ] at h
  exact h

end LambertDigits.Averages.Sample
