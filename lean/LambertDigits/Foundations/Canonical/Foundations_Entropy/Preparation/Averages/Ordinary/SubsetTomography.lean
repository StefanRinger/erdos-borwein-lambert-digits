import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.SubsetIndices
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.SubsetEntropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.ActualClass

/-!
# Tomography on an arbitrary dilation family

The original full-vector Fourier estimate and its concrete deterministic shift
are used on the original common dither sample. Marginalization is performed
by charging only the alphabet capacity of omitted coordinates. Reconstruction
then uses precisely `subsetRemainder`, whose indices lie in `readOffsets`.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The genuine orbit words at the selected corners, in their finite enumeration. -/
noncomputable def subsetWords {D : ℕ} (B : ℕ) (A : Finset (Fin D)) (W ℓ : ℕ)
    (f : ℕ → ℤ) (s n : ℤ) : Fin (subsetCornerCount A W ℓ) → ℕ :=
  fun j => subwindowWords B D W ℓ f s n (subsetCornerIndex A W ℓ j)

/-- Each selected coordinate is the actual orbit word at its exact corner root. -/
theorem subsetWords_apply {D : ℕ} (B : ℕ) (A : Finset (Fin D)) (W ℓ : ℕ)
    (f : ℕ → ℤ) (s n : ℤ) (j : Fin (subsetCornerCount A W ℓ)) :
    subsetWords B A W ℓ f s n j =
      wordCode B ℓ ((B : ℝ) ^ cornerRoot (subsetCornerEquiv A W ℓ j).val s n *
        additiveSeries B f) := by
  simp only [subsetWords, subwindowWords, subwindowCornerEquiv_subsetCornerIndex]

/-- Conditional sub-family tomography, using the original full-vector phase
estimate and only the integer remainder coordinates that the family can read. -/
theorem subsetWords_entropy_ge {B D W ℓ M q C : ℕ} [NeZero M]
    (hB : 2 ≤ B) (hℓ : 1 ≤ ℓ) (S : Sample ℤ) {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f)
    (hs : Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)))
    (L H : ℕ) (y : ℝ) (s : ℤ) (A₀ : Finset (Fin D))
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
    (subsetCornerCount A₀ W ℓ : ℝ) * ℓ * logb 2 B - 1 -
        S.H (subsetRemainder f L y A₀ H s) - (21 / 4 : ℝ) * subsetCornerCount A₀ W ℓ ≤
      S.H (subsetWords B A₀ W ℓ f s) := by
  classical
  let T := subwindowCornerCount D W ℓ
  let e := subwindowCornerEquiv D W ℓ
  let e₀ := subsetCornerEquiv A₀ W ℓ
  let inc := subsetCornerIndex A₀ W ℓ
  let τ := fun j => cornerDeterministicShift S B f L y H (e j) s
  let A := fun n j => subwindowPhaseVector B D W ℓ f L y s n j + τ j
  let E := fun n j => cornerFarError S B f L y H (e j) s n
  have hs₀ : 2 ≤ B ^ ℓ := hB.trans ((by simp : B = B ^ 1).le.trans
    (pow_le_pow_right₀ (by omega : 1 ≤ B) hℓ))
  have hs₀' : 0 < B ^ ℓ := by omega
  have hF : 0 < (B ^ ℓ) * C := Nat.mul_pos hs₀' (by omega)
  let Q := S.dither T hq hF (by omega : (B ^ ℓ) * C ≤ M)
  have hphase : ∀ a : Fin T → ZMod M,
      a ∈ gridFrequencyBox ((B ^ ℓ) * C) T →
      a ≠ 0 → boxDitherSpectrum hq a ≠ 0 →
      ‖S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ ≤
        1 / (4 * ((2 * ((B ^ ℓ) * C) : ℕ) : ℝ) ^ T) := by
    intro a ha ha0 hbox
    rw [S.norm_phaseVectorMean_add_const]
    exact hsmall a ha ha0 hbox
  have hYfull := S.dither_gridCode_H_ge hq hs₀' hM hF hFM A hmesh hphase
  let X := fun p (c : SubwindowCorner D W ℓ) =>
    digit (B ^ ℓ) (discreteDitherReal (M := M) (q := q) A p (e.symm c))
  have hX : (Fintype.card (SubwindowCorner D W ℓ) : ℝ) * logb 2 (B ^ ℓ : ℕ) - 1 ≤
      Q.H X := by
    have heq := Q.H_reindex_eq e.symm (fun p => gridCode (B ^ ℓ) (discreteDitherReal A p))
    change Q.H X = Q.H (fun p => gridCode (B ^ ℓ) (discreteDitherReal A p)) at heq
    rw [heq]
    exact hYfull
  have hXsub := Q.H_subtype_ge_of_full (fun c : SubwindowCorner D W ℓ => c.1 ∈ A₀)
    X (B ^ ℓ) 1 (fun _ _ _ => digit_lt hs₀' _) hX
  let Y := fun p j => discreteDitherReal (M := M) (q := q) A p (inc j)
  have hY : (subsetCornerCount A₀ W ℓ : ℝ) * logb 2 (B ^ ℓ : ℕ) - 1 ≤
      Q.H (fun p => gridCode (B ^ ℓ) (Y p)) := by
    have heq := Q.H_reindex_eq e₀ (fun p (c : SubsetCorner A₀ W ℓ) => X p c.val)
    change Q.H (fun p => gridCode (B ^ ℓ) (Y p)) =
      Q.H (fun p (c : SubsetCorner A₀ W ℓ) => X p c.val) at heq
    rw [heq]
    exact hXsub
  let Z := fun n j => subwindowTailVector B D W ℓ f s n (inc j)
  let R := subsetRemainder f L y A₀ H s
  let shift := fun r j => subsetNearMap (H := H) B (e₀ j) s r
  let Δ := fun (p : ℤ × ((Fin T → Fin q) × (Fin T → ZMod M))) j =>
    E p.1 (inc j) - boxFejerReal q p.2 (inc j)
  have hrecon : ∀ p ∈ Q.s, ∀ j,
      Z p.1 j = Y p j + shift (R p.1) j + Δ p j := by
    intro p hp j
    have hp' : p.1 ∈ S.s := (mem_product.mp hp).1
    have h := cornerTail_eq_reconstruction hB hf hs S L y H (e (inc j)) s p.1
      (hn p.1 hp') (hcorner p.1 hp' (e (inc j)))
    have hnear := subsetNearMap_subsetRemainder (H := H) B f L y (e₀ j) s p.1
    have he : e (inc j) = (e₀ j).val := subwindowCornerEquiv_subsetCornerIndex A₀ W ℓ j
    dsimp only [Z, subwindowTailVector, Y, discreteDitherReal, A,
      subwindowPhaseVector, τ, shift, R, Δ, E, Pi.add_apply]
    rw [hnear, ← he]
    dsimp only [e] at h ⊢
    linarith
  have hΔ : ∀ j, ((B ^ ℓ : ℕ) : ℝ) * Q.mean (fun p => |Δ p j|) ≤ 2 := by
    intro j
    exact S.dither_scaled_mean_error_sub_noise_le_two hq heven hs₀' hM
      hC hlogC hdiv hFM E (fun j => hE (e j)) (inc j)
  have h := Q.H_gridCode_reconstruction_ge_of_cost hs₀ Y (fun p => Z p.1) Δ
    (fun p => R p.1) shift hrecon hΔ hY le_rfl
  have hR := S.H_dither_fst (T := T) hq hF (by omega : (B ^ ℓ) * C ≤ M) R
  have hZ := S.H_dither_fst (T := T) hq hF (by omega : (B ^ ℓ) * C ≤ M)
    (fun n => gridCode (B ^ ℓ) (Z n))
  change (subsetCornerCount A₀ W ℓ : ℝ) * logb 2 (B ^ ℓ : ℕ) - 1 -
    Q.H (fun p => R p.1) - (21 / 4 : ℝ) * subsetCornerCount A₀ W ℓ ≤
      Q.H (fun p => gridCode (B ^ ℓ) (Z p.1)) at h
  rw [hR, hZ] at h
  have hcode : ∀ n, gridCode (B ^ ℓ) (Z n) = subsetWords B A₀ W ℓ f s n := by
    intro n
    funext j
    exact congrFun (gridCode_subwindowTailVector_eq_words (by omega : B ≠ 0)
      D W ℓ hs s n) (inc j)
  simp_rw [hcode] at h
  rw [Nat.cast_pow, logb_pow] at h
  simpa only [mul_assoc] using h

end LambertDigits.Averages
