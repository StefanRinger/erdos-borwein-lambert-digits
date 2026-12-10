import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ABufferFamilies
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.BernoulliCore

/-!
# Local A-hit intensities from literal Bernoulli atoms

No Gaussian conclusion is hidden in the family definition.  An explicit
prime-indicator point-atom bound is multiplied by the actual number of
possible ranks in the forbidden exponent interval.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def aHitRanks (cap t E r j width h Δ : ℕ) : Finset ℕ :=
  (range (cap + 1)).filter (fun k => bufferedHit (t * j) E r k width h Δ)

theorem aHitRanks_card_le (cap t E r j width h Δ : ℕ) (hr : 0 < r) :
    (aHitRanks cap t E r j width h Δ).card ≤ width + h + r * Δ := by
  let S := aHitRanks cap t E r j width h Δ
  let f : ℕ → ℕ := fun k => t * j - (E + r * k)
  have hgap (k : ℕ) (hk : k ∈ S) :
      E + r * k < t * j ∧ t * j ≤ E + r * k + (width + h + r * Δ) := by
    have h := (mem_filter.mp hk).2
    unfold bufferedHit at h
    omega
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro k hk l hl he
    have hk' := hgap k hk
    have hl' := hgap l hl
    dsimp only [f] at he
    have he' : r * k = r * l := by omega
    exact Nat.eq_of_mul_eq_mul_left hr he'
  have hsub : S.image f ⊆ Icc 1 (width + h + r * Δ) := by
    intro s hs
    rcases mem_image.mp hs with ⟨k, hk, rfl⟩
    have hk' := hgap k hk
    apply mem_Icc.mpr
    dsimp only [f]
    omega
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc] at hc
  simpa only [Nat.add_sub_cancel] using hc

theorem aHitFamily_intensity_le (P : Finset ℕ) (cap : ℕ) (cut atom : ℝ)
    (t r width Δ : ℕ) (u E h : ℕ → ℕ) (j : ℕ)
    (hr : 0 < r) (hP : ∀ p ∈ P, 1 ≤ p) (hatom0 : 0 ≤ atom)
    (hatom : ∀ k ∈ aHitRanks cap t (E j) r j width (h j) Δ, bernoulliAtom P k ≤ atom) :
    (∑ d ∈ aHitFamily P cap cut t r width Δ u E h j, coreWeight P d) ≤
      ((width + h j + r * Δ : ℕ) : ℝ) * atom := by
  have hb := family_intensity_le_card_mul_atom P
    (aHitFamily P cap cut t r width Δ u E h j)
    (aHitRanks cap t (E j) r j width (h j) Δ) atom hP
    (fun d hd => (mem_aCoreFamily.mp (mem_aHitFamily.mp hd).2.1).1)
    (fun d hd => by
      have hh := mem_aHitFamily.mp hd
      exact mem_filter.mpr ⟨mem_range.mpr (by
        have hc := (mem_aCoreFamily.mp hh.2.1).2.1
        omega), hh.2.2⟩) hatom
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ hatom0
  exact_mod_cast aHitRanks_card_le cap t (E j) r j width (h j) Δ hr

end LambertDigits.Digits.Foundation.Resonant
