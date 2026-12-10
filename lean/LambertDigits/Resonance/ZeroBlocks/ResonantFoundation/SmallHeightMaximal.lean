import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightMoment

/-!
# Actual maximal small-height errors over an arbitrary finite shift window

Exponential Markov is applied to the proved residue MGF. A literal finite
union then gives the maximal error, including overlapping shifts and all
caps. No independence among the shifts is required.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset
open scoped Classical

noncomputable section

theorem height_union_card_le (S J : Finset ℕ) (P : ℕ → ℕ → Prop) :
    (S.filter (fun a => ∃ j ∈ J, P a j)).card ≤
      ∑ j ∈ J, (S.filter (fun a => P a j)).card := by
  have heq : S.filter (fun a => ∃ j ∈ J, P a j) =
      J.biUnion (fun j => S.filter (fun a => P a j)) := by
    ext a
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨ha, j, hj, hp⟩
      exact ⟨j, hj, ha, hp⟩
    · rintro ⟨j, hj, ha, hp⟩
      exact ⟨ha, j, hj, hp⟩
  rw [heq]
  exact card_biUnion_le

theorem cappedSmallHeight_shift_bad_le_exp (G : ℕ → ℕ) (c K : ℕ)
    (hc : 1 ≤ c) (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    {s : ℝ} (hs : 0 < s) (hsmall : Real.exp (s * K) ≤ 3 / 2)
    {T Q : ℕ} {e : ℕ → ℕ} (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q)
    (j : ℕ) (H : ℝ) :
    (1 / (Q : ℝ)) * (((range Q).filter
      (fun a => H < (cappedSmallHeight G c T e (a + j) : ℝ))).card : ℝ) ≤
        Real.exp (9 - s * H) := by
  let f : ℕ → ℝ := fun a => Real.exp (s * cappedSmallHeight G c T e (a + j))
  have hm := residue_bad_mass_le_mean hQpos f (fun a ha => (Real.exp_pos _).le)
    (Real.exp_pos (s * H))
    (mean_exp_cappedSmallHeight_le G c K hc hG hs.le hsmall hQpos hQ j)
  have heq : (range Q).filter (fun a => H < (cappedSmallHeight G c T e (a + j) : ℝ)) =
      (range Q).filter (fun a => Real.exp (s * H) < f a) := by
    apply filter_congr
    intro a ha
    dsimp [f]
    rw [Real.exp_lt_exp]
    constructor
    · intro h
      exact mul_lt_mul_of_pos_left h hs
    · intro h
      nlinarith
  rw [heq]
  rw [← Real.exp_sub] at hm
  exact hm

theorem cappedSmallHeight_maximal_bad_le_exp (G : ℕ → ℕ) (c K : ℕ)
    (hc : 1 ≤ c) (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    {s : ℝ} (hs : 0 < s) (hsmall : Real.exp (s * K) ≤ 3 / 2)
    {T Q : ℕ} {e : ℕ → ℕ} (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q)
    (J : Finset ℕ) (H : ℝ) :
    (1 / (Q : ℝ)) * (((range Q).filter (fun a =>
      ∃ j ∈ J, H < (cappedSmallHeight G c T e (a + j) : ℝ))).card : ℝ) ≤
        (J.card : ℝ) * Real.exp (9 - s * H) := by
  have hu := height_union_card_le (range Q) J
    (fun a j => H < (cappedSmallHeight G c T e (a + j) : ℝ))
  have hur : (((range Q).filter (fun a =>
      ∃ j ∈ J, H < (cappedSmallHeight G c T e (a + j) : ℝ))).card : ℝ) ≤
      ∑ j ∈ J, (((range Q).filter
        (fun a => H < (cappedSmallHeight G c T e (a + j) : ℝ))).card : ℝ) := by
    exact_mod_cast hu
  calc
    _ ≤ (1 / (Q : ℝ)) * (∑ j ∈ J, (((range Q).filter
        (fun a => H < (cappedSmallHeight G c T e (a + j) : ℝ))).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hur (by positivity)
    _ = ∑ j ∈ J, (1 / (Q : ℝ)) * (((range Q).filter
        (fun a => H < (cappedSmallHeight G c T e (a + j) : ℝ))).card : ℝ) := by rw [mul_sum]
    _ ≤ ∑ _j ∈ J, Real.exp (9 - s * H) := sum_le_sum
      (fun j hj => cappedSmallHeight_shift_bad_le_exp G c K hc hG hs hsmall hQpos hQ j H)
    _ = _ := by simp

theorem exists_uniform_smallHeight_maximal_bound (G : ℕ → ℕ) (c : ℕ) (hc : 2 ≤ c)
    {C A : ℝ} (hA : 0 ≤ A)
    (hG : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v) :
    ∃ s : ℝ, 0 < s ∧ ∀ T Q : ℕ, ∀ e : ℕ → ℕ,
      0 < Q → SmallPrimeModulus T e Q → ∀ J : Finset ℕ, ∀ H : ℝ,
      (1 / (Q : ℝ)) * (((range Q).filter (fun a =>
        ∃ j ∈ J, H < (cappedSmallHeight G c T e (a + j) : ℝ))).card : ℝ) ≤
          (J.card : ℝ) * Real.exp (9 - s * H) := by
  obtain ⟨K, hK⟩ := exists_integer_power_majorant G c hc hA hG
  obtain ⟨s, hs, hsmall⟩ := exists_small_height_scale K
  exact ⟨s, hs, fun T Q e hQpos hQ J H =>
    cappedSmallHeight_maximal_bad_le_exp G c K (by omega) hK hs hsmall hQpos hQ J H⟩

end
end LambertDigits.Digits.Foundation.Resonant
