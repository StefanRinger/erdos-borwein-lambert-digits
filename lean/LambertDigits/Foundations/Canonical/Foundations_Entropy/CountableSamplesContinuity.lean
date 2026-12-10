import LambertDigits.Foundations.Canonical.Foundations_Entropy.SamplesEntropyContinuity

/-! # Entropy comparison of finite observations of countable couplings -/

open Finset Real
open scoped Classical

noncomputable section

namespace LambertDigits.Foundations.Entropy

theorem image_mass_nonneg {Ω α : Type*} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (a : α) : 0 ≤ imageMass p X a := by
  apply tsum_nonneg
  intro ω
  split_ifs
  · exact hp ω
  · exact le_refl 0

theorem image_mass_sum_univ {Ω α : Type*} [Fintype α]
    {p : Ω → ℝ} (hs : HasSum p 1) (X : Ω → α) :
    (∑ a : α, imageMass p X a) = 1 := by
  simp only [image_mass_eq_weighted_pushforward]
  simpa only [tsum_fintype] using
    (LambertDigits.Digits.Foundation.EntropyTransfer.hasSum_weightedPushforward hs X).tsum_eq

theorem discrete_entropy_bit_finite_image {Ω α : Type*} [Fintype α]
    (p : Ω → ℝ) (X : Ω → α) :
    discreteEntropyBit p X = LambertDigits.Averages.finiteEntropy (imageMass p X) := by
  unfold discreteEntropyBit LambertDigits.Averages.finiteEntropy
  rw [tsum_fintype]
  congr 1

theorem image_mass_bool_finite {Ω α : Type*} [Fintype α]
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α) (F : α → Bool) :
    imageMass p (fun ω => F (X ω)) true =
      ∑ a : α, if F a = true then imageMass p X a else 0 := by
  rw [image_mass_concatenation hs X F]
  simp only [imageMass, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : F a = true <;> simp only [ha, ↓reduceIte]

/-- Universal event bounds apply to the actual countable source laws. -/
theorem discrete_entropy_bit_coarse_finite {Ω Ω' α : Type*}
    [Fintype α] [Nonempty α]
    {p : Ω → ℝ} {q : Ω' → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hs : HasSum p 1) (ht : HasSum q 1) (X : Ω → α) (Y : Ω' → α)
    {ε : ℝ} (h : ∀ F : α → Bool,
      |imageMass p (fun ω => F (X ω)) true -
        imageMass q (fun ω => F (Y ω)) true| ≤ ε) :
    |discreteEntropyBit p X - discreteEntropyBit q Y| ≤
      1 + ε * logb 2 (Fintype.card α) := by
  rw [discrete_entropy_bit_finite_image, discrete_entropy_bit_finite_image]
  apply entropy_e2_coarse _ _ (image_mass_nonneg hp X) (image_mass_nonneg hq Y)
    (image_mass_sum_univ hs X) (image_mass_sum_univ ht Y)
  apply finite_tv_from_events _ _ (image_mass_sum_univ hs X) (image_mass_sum_univ ht Y)
  intro F
  simpa only [image_mass_bool_finite hs.summable, image_mass_bool_finite ht.summable] using h F

/-- Only the observed common alphabet needs to be finite. The original
coupling is kept unchanged. -/
theorem discrete_entropy_bit_coarse_alphabet {Ω Ω' α : Type*}
    {p : Ω → ℝ} {q : Ω' → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hs : HasSum p 1) (ht : HasSum q 1) (X : Ω → α) (Y : Ω' → α)
    (C : Finset α) (hX : ∀ ω, X ω ∈ C) (hY : ∀ ω, Y ω ∈ C)
    {K : ℕ} (hC : C.card ≤ K)
    {ε : ℝ} (h : ∀ F : α → Bool,
      |imageMass p (fun ω => F (X ω)) true -
        imageMass q (fun ω => F (Y ω)) true| ≤ ε) :
    |discreteEntropyBit p X - discreteEntropyBit q Y| ≤ 1 + ε * logb 2 K := by
  have hΩ : Nonempty Ω := by
    by_contra hn
    haveI : IsEmpty Ω := ⟨fun ω => hn ⟨ω⟩⟩
    have hh := hs.tsum_eq
    simp at hh
  let ω := Classical.choice hΩ
  letI : Nonempty ↥C := ⟨⟨X ω, hX ω⟩⟩
  let Xf : Ω → ↥C := fun x => ⟨X x, hX x⟩
  let Yf : Ω' → ↥C := fun x => ⟨Y x, hY x⟩
  have htest (F : ↥C → Bool) :
      |imageMass p (fun x => F (Xf x)) true -
        imageMass q (fun x => F (Yf x)) true| ≤ ε := by
    let F' : α → Bool := fun a => if ha : a ∈ C then F ⟨a, ha⟩ else false
    simpa only [F', hX, hY, ↓reduceDIte, Xf, Yf] using h F'
  have he := discrete_entropy_bit_coarse_finite hp hq hs ht Xf Yf htest
  have hx : discreteEntropyBit p X = discreteEntropyBit p Xf := by
    rw [discrete_entropy_bit_subtype p X C hX, discrete_entropy_bit_finite_image]
    rw [image_mass_eq_weighted_pushforward]
  have hy : discreteEntropyBit q Y = discreteEntropyBit q Yf := by
    rw [discrete_entropy_bit_subtype q Y C hY, discrete_entropy_bit_finite_image]
    rw [image_mass_eq_weighted_pushforward]
  rw [hx, hy]
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h (fun _ => false))
  have hc : (0 : ℝ) < C.card := by exact_mod_cast card_pos.mpr ⟨X ω, hX ω⟩
  have hlog : logb 2 C.card ≤ logb 2 K := by
    unfold logb
    exact div_le_div_of_nonneg_right
      (log_le_log hc (by exact_mod_cast hC)) (log_pos one_lt_two).le
  apply he.trans
  simpa only [Fintype.card_coe] using
    (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hlog hε))

#print axioms discrete_entropy_bit_coarse_alphabet

end LambertDigits.Foundations.Entropy
