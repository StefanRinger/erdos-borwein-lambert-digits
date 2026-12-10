import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.NearField

/-! # Entropy transfer through the arithmetic reconstruction

The Fourier estimate applies to the dithered small-prime phase. Lemma
removes the finite near remainder, and Lemma handles the centered far
error together with the dither. Their costs are `H(R)+(21/4)T` bits.
-/

namespace LambertDigits.Averages.Sample

variable {ι β : Type*} [DecidableEq β] (S : Sample ι)

/-- A supportwise exact reconstruction transfers a grid entropy lower bound
at cost `H(R)+(21/4)T`. The perturbation is allowed to depend
on all observables, so this applies on the common sample including dither.
-/
theorem H_gridCode_reconstruction_ge {T s₀ : ℕ} (hs₀ : 2 ≤ s₀)
    (Y Z Δ : ι → Fin T → ℝ) (R : ι → β) (shift : β → Fin T → ℝ)
    (hrecon : ∀ i ∈ S.s, ∀ j, Z i j = Y i j + shift (R i) j + Δ i j)
    (hΔ : ∀ j, (s₀ : ℝ) * S.mean (fun i => |Δ i j|) ≤ 2) :
    S.H (fun i => gridCode s₀ (Z i)) ≥
      S.H (fun i => gridCode s₀ (Y i)) - S.H R - (21 / 4 : ℝ) * T := by
  have hshift := S.H_gridCode_shift_le (by omega : 0 < s₀) Y R shift
  have hperturb := S.lemma_2_3_code_perturb hs₀ Z (fun i j => -Δ i j)
    (by simpa only [abs_neg] using hΔ)
  have heq : S.H (fun i => gridCode s₀ (fun j => Z i j + -Δ i j)) =
      S.H (fun i => gridCode s₀ (fun j => Y i j + shift (R i) j)) := by
    apply S.H_congr
    intro i hi
    congr 1
    funext j
    rw [hrecon i hi j]
    ring
  rw [heq] at hperturb
  linarith

/-- An explicit near-field entropy budget yields the resulting grid-code
lower bound for the true vector.
-/
theorem H_gridCode_reconstruction_ge_of_cost {T s₀ : ℕ} (hs₀ : 2 ≤ s₀)
    (Y Z Δ : ι → Fin T → ℝ) (R : ι → β) (shift : β → Fin T → ℝ)
    (hrecon : ∀ i ∈ S.s, ∀ j, Z i j = Y i j + shift (R i) j + Δ i j)
    (hΔ : ∀ j, (s₀ : ℝ) * S.mean (fun i => |Δ i j|) ≤ 2)
    {K C : ℝ} (hY : K ≤ S.H (fun i => gridCode s₀ (Y i))) (hR : S.H R ≤ C) :
    K - C - (21 / 4 : ℝ) * T ≤ S.H (fun i => gridCode s₀ (Z i)) := by
  linarith [S.H_gridCode_reconstruction_ge hs₀ Y Z Δ R shift hrecon hΔ]

end LambertDigits.Averages.Sample
