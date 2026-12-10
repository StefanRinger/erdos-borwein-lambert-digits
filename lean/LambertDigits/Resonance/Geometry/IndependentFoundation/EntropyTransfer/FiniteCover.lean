import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PermutationChainEntropy

/-!
# Exact cancellation under a finite constant-multiplicity cover

Both samples are normalized from the displayed real weights. The quotient
law and Shannon entropy coincide for every observable of the quotient.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

variable {Ω Ξ γ : Type*} [Fintype Ω] [Fintype Ξ]
variable [Nonempty Ω] [Nonempty Ξ] [DecidableEq γ]

omit [Nonempty Ω] [Nonempty Ξ] in
theorem sum_constant_fiber (f : Ω → Ξ) (c : ℕ)
    (hcard : ∀ y, (univ.filter fun x => f x = y).card = c) (g : Ξ → ℝ) :
    (∑ x, g (f x)) = (c : ℝ) * ∑ y, g y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
    (fun _ _ => mem_univ _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  calc
    (∑ x ∈ univ.filter (fun x => f x = y), g (f x)) =
        ∑ x ∈ univ.filter (fun x => f x = y), g y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = (c : ℝ) * g y := by rw [sum_const, nsmul_eq_mul, hcard y]

theorem positiveFiniteSample_cover_law (f : Ω → Ξ) (c : ℕ) (hc : 0 < c)
    (hcard : ∀ y, (univ.filter fun x => f x = y).card = c)
    (w : Ξ → ℝ) (hw : ∀ y, 0 < w y) (X : Ξ → γ) (b : γ) :
    (positiveFiniteSample (fun x => w (f x)) (fun x => hw (f x))).law
      (fun x => X (f x)) b = (positiveFiniteSample w hw).law X b := by
  simp only [positiveFiniteSample, Sample.law_ofWeights, Finset.sum_filter]
  have hn := sum_constant_fiber f c hcard (fun y => if X y = b then w y else 0)
  have hd := sum_constant_fiber f c hcard w
  rw [hn, hd]
  exact mul_div_mul_left _ _ (by exact_mod_cast hc.ne' : (c : ℝ) ≠ 0)

theorem positiveFiniteSample_cover_entropy (f : Ω → Ξ) (c : ℕ) (hc : 0 < c)
    (hcard : ∀ y, (univ.filter fun x => f x = y).card = c)
    (w : Ξ → ℝ) (hw : ∀ y, 0 < w y) (X : Ξ → γ) :
    (positiveFiniteSample (fun x => w (f x)) (fun x => hw (f x))).H
      (fun x => X (f x)) = (positiveFiniteSample w hw).H X := by
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hc.trans_eq (hcard y).symm)
    exact ⟨x, (mem_filter.mp hx).2⟩
  have hi : univ.image (fun x => X (f x)) = univ.image X := by
    ext b
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f x, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, rfl⟩
  unfold Sample.H
  change (∑ b ∈ univ.image (fun x => X (f x)), _) = ∑ b ∈ univ.image X, _
  rw [hi]
  apply Finset.sum_congr rfl
  intro b hb
  rw [positiveFiniteSample_cover_law f c hc hcard w hw X b]

end
end LambertDigits.Digits.Foundation.EntropyTransfer
