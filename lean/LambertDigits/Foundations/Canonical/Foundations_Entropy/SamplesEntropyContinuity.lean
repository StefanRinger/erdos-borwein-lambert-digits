import LambertDigits.Foundations.Canonical.Foundations_Entropy.Samples
import LambertDigits.Foundations.Canonical.Foundations_Entropy.EntropyContinuity

/-!
# Dimension-free entropy comparisons for actual samples

The interval estimates in the preparation apply to every observation.
We insert the indicator of the positive-deviation set. This yields a
total-variation bound without a factor for the number of words.
-/

open Finset Real
open scoped Classical

noncomputable section

namespace LambertDigits.Foundations.Entropy

theorem samples_law_zero_outside {ι α : Type*} [DecidableEq α]
    (S : LambertDigits.Averages.Sample ι) (X : ι → α) {a : α}
    (ha : a ∉ S.s.image X) : S.law X a = 0 := by
  unfold LambertDigits.Averages.Sample.law
  apply sum_eq_zero
  intro i hi
  have hi' := mem_filter.mp hi
  exact (ha (hi'.2 ▸ mem_image_of_mem X hi'.1)).elim

theorem samples_event_law {ι α : Type*} [Fintype α] [DecidableEq α]
    (S : LambertDigits.Averages.Sample ι) (X : ι → α) (F : α → Bool) :
    S.law (fun i => F (X i)) true =
      ∑ a : α, if F a = true then S.law X a else 0 := by
  have h := S.sum_law_mul X (fun a => if F a = true then 1 else 0)
  have hext : (∑ a : α, S.law X a * (if F a = true then 1 else 0)) =
      ∑ a ∈ S.s.image X, S.law X a * (if F a = true then 1 else 0) := by
    symm
    apply sum_subset (subset_univ _)
    intro a _ ha
    rw [samples_law_zero_outside S X ha, zero_mul]
  simp only [mul_ite, mul_one, mul_zero] at h hext
  rw [hext, h]
  simp only [LambertDigits.Averages.Sample.law, sum_filter]

theorem finite_tv_from_events {α : Type*} [Fintype α]
    (p q : α → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) {ε : ℝ}
    (h : ∀ F : α → Bool,
      |(∑ a, if F a = true then p a else 0) -
        (∑ a, if F a = true then q a else 0)| ≤ ε) :
    LambertDigits.Digits.Foundation.EntropyTransfer.finiteTV p q ≤ ε := by
  let F : α → Bool := fun a => decide (q a < p a)
  have heq : LambertDigits.Digits.Foundation.EntropyTransfer.finiteTV p q =
      (∑ a, if F a = true then p a else 0) -
        (∑ a, if F a = true then q a else 0) := by
    rw [← LambertDigits.Digits.Foundation.EntropyTransfer.couplingResidualMass_eq_finiteTV p q hp hq]
    unfold LambertDigits.Digits.Foundation.EntropyTransfer.couplingResidualMass LambertDigits.Digits.Foundation.EntropyTransfer.couplingResidual
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    by_cases ha : q a < p a
    · simp [F, ha, min_eq_right ha.le]
    · simp [F, ha, min_eq_left (le_of_not_gt ha)]
  rw [heq]
  exact (le_abs_self _).trans (h F)

/-- Universal atom tests include the event attaining total variation. -/
theorem samples_finite_tv_from_events {ι κ α : Type*}
    [Fintype α] [DecidableEq α]
    (S : LambertDigits.Averages.Sample ι) (T : LambertDigits.Averages.Sample κ)
    (X : ι → α) (Y : κ → α) {ε : ℝ}
    (h : ∀ F : α → Bool,
      |S.law (fun i => F (X i)) true - T.law (fun j => F (Y j)) true| ≤ ε) :
    LambertDigits.Digits.Foundation.EntropyTransfer.finiteTV (S.law X) (T.law Y) ≤ ε := by
  apply finite_tv_from_events _ _ (S.sum_law_univ X) (T.sum_law_univ Y)
  intro F
  simpa only [samples_event_law] using h F

theorem samples_entropy_coarse_from_events {ι κ α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    (S : LambertDigits.Averages.Sample ι) (T : LambertDigits.Averages.Sample κ)
    (X : ι → α) (Y : κ → α) {ε : ℝ}
    (h : ∀ F : α → Bool,
      |S.law (fun i => F (X i)) true - T.law (fun j => F (Y j)) true| ≤ ε) :
    |S.H X - T.H Y| ≤ 1 + ε * logb 2 (Fintype.card α) := by
  rw [S.H_eq_finiteEntropy X, T.H_eq_finiteEntropy Y]
  exact entropy_e2_coarse (S.law X) (T.law Y) (S.law_nonneg X) (T.law_nonneg Y)
    (S.sum_law_univ X) (T.sum_law_univ Y)
    (samples_finite_tv_from_events S T X Y h)

theorem samples_entropy_sharp_from_events {ι κ α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    (S : LambertDigits.Averages.Sample ι) (T : LambertDigits.Averages.Sample κ)
    (X : ι → α) (Y : κ → α) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (h : ∀ F : α → Bool,
      |S.law (fun i => F (X i)) true - T.law (fun j => F (Y j)) true| ≤ ε) :
    |S.H X - T.H Y| ≤ binEntropy ε / log 2 + ε * logb 2 (Fintype.card α) := by
  rw [S.H_eq_finiteEntropy X, T.H_eq_finiteEntropy Y]
  exact entropy_E2 (S.law X) (T.law Y) (S.law_nonneg X) (T.law_nonneg Y)
    (S.sum_law_univ X) (T.sum_law_univ Y) hε
    (samples_finite_tv_from_events S T X Y h)

theorem samples_entropy_subtype {ι α : Type*} [DecidableEq α]
    (S : LambertDigits.Averages.Sample ι) (X : ι → α) (C : Finset α)
    (hX : ∀ i, X i ∈ C) :
    S.H X = S.H (fun i => (⟨X i, hX i⟩ : ↥C)) := by
  apply le_antisymm
  · apply S.H_le_of_determined
    intro i _ j _ h
    exact congrArg Subtype.val h
  · apply S.H_le_of_determined
    intro i _ j _ h
    exact Subtype.ext h

/-- The common alphabet may be a finite subset of an infinite symbol type. -/
theorem samples_entropy_coarse_finite_alphabet {ι κ α : Type*} [DecidableEq α]
    (S : LambertDigits.Averages.Sample ι) (T : LambertDigits.Averages.Sample κ)
    (X : ι → α) (Y : κ → α) (C : Finset α)
    (hX : ∀ i, X i ∈ C) (hY : ∀ j, Y j ∈ C) {K : ℕ} (hC : C.card ≤ K)
    {ε : ℝ} (h : ∀ F : α → Bool,
      |S.law (fun i => F (X i)) true - T.law (fun j => F (Y j)) true| ≤ ε) :
    |S.H X - T.H Y| ≤ 1 + ε * logb 2 K := by
  obtain ⟨i, _hi⟩ := S.nonempty
  letI : Nonempty ↥C := ⟨⟨X i, hX i⟩⟩
  let Xf : ι → ↥C := fun i => ⟨X i, hX i⟩
  let Yf : κ → ↥C := fun j => ⟨Y j, hY j⟩
  have htest (F : ↥C → Bool) :
      |S.law (fun i => F (Xf i)) true - T.law (fun j => F (Yf j)) true| ≤ ε := by
    let F' : α → Bool := fun a => if ha : a ∈ C then F ⟨a, ha⟩ else false
    simpa only [F', hX, hY, ↓reduceDIte, Xf, Yf] using h F'
  have he := samples_entropy_coarse_from_events S T Xf Yf htest
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h (fun _ => false))
  have hc : (0 : ℝ) < C.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨X i, hX i⟩)
  have hlog : logb 2 C.card ≤ logb 2 K := by
    unfold logb
    exact div_le_div_of_nonneg_right
      (log_le_log hc (by exact_mod_cast hC)) (log_pos one_lt_two).le
  rw [samples_entropy_subtype S X C hX, samples_entropy_subtype T Y C hY]
  apply he.trans
  simpa only [Fintype.card_coe] using
    (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hlog hε))

theorem samples_entropy_sharp_finite_alphabet {ι κ α : Type*} [DecidableEq α]
    (S : LambertDigits.Averages.Sample ι) (T : LambertDigits.Averages.Sample κ)
    (X : ι → α) (Y : κ → α) (C : Finset α)
    (hX : ∀ i, X i ∈ C) (hY : ∀ j, Y j ∈ C) {K : ℕ} (hC : C.card ≤ K)
    {ε : ℝ} (hεhalf : ε ≤ 1 / 2) (h : ∀ F : α → Bool,
      |S.law (fun i => F (X i)) true - T.law (fun j => F (Y j)) true| ≤ ε) :
    |S.H X - T.H Y| ≤ binEntropy ε / log 2 + ε * logb 2 K := by
  obtain ⟨i, _hi⟩ := S.nonempty
  letI : Nonempty ↥C := ⟨⟨X i, hX i⟩⟩
  let Xf : ι → ↥C := fun i => ⟨X i, hX i⟩
  let Yf : κ → ↥C := fun j => ⟨Y j, hY j⟩
  have htest (F : ↥C → Bool) :
      |S.law (fun i => F (Xf i)) true - T.law (fun j => F (Yf j)) true| ≤ ε := by
    let F' : α → Bool := fun a => if ha : a ∈ C then F ⟨a, ha⟩ else false
    simpa only [F', hX, hY, ↓reduceDIte, Xf, Yf] using h F'
  have he := samples_entropy_sharp_from_events S T Xf Yf hεhalf htest
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h (fun _ => false))
  have hc : (0 : ℝ) < C.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨X i, hX i⟩)
  have hlog : logb 2 C.card ≤ logb 2 K := by
    unfold logb
    exact div_le_div_of_nonneg_right
      (log_le_log hc (by exact_mod_cast hC)) (log_pos one_lt_two).le
  rw [samples_entropy_subtype S X C hX, samples_entropy_subtype T Y C hY]
  apply he.trans
  simpa only [Fintype.card_coe] using
    (add_le_add (le_refl (binEntropy ε / log 2)) (mul_le_mul_of_nonneg_left hlog hε))

#print axioms samples_finite_tv_from_events
#print axioms samples_entropy_sharp_from_events

end LambertDigits.Foundations.Entropy
