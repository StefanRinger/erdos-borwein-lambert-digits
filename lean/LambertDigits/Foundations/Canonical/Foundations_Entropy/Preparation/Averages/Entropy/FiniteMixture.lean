import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Geometric
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Joint

/-! # Finite mixtures with varying component samples

The averages over residue classes in Theorem and over scales in the relevant section use
different finite samples. A finite mixture records both the component index and
the selected sample point. Its law and expectation are the weighted averages,
and Gibbs' inequality proves entropy concavity in the same `Sample` framework.
-/

open Finset Real

namespace LambertDigits.Averages.Sample

variable {κ ι α : Type*} [DecidableEq α]
variable (Q : Sample κ) (S : κ → Sample ι)

/-- First select a component according to `Q`, then sample that component
(Theorem and Lemma).
-/
noncomputable def mixture : Sample (Σ _k : κ, ι) where
  s := Q.s.sigma (fun k => (S k).s)
  w := fun p => Q.w p.1 * (S p.1).w p.2
  w_nonneg := fun p hp => mul_nonneg (Q.w_nonneg p.1 (mem_sigma.mp hp).1)
    ((S p.1).w_nonneg p.2 (mem_sigma.mp hp).2)
  sum_w := by
    rw [sum_sigma]
    simp only [← mul_sum, Sample.sum_w, mul_one]

/-- The law of a finite mixture is the weighted average of its component laws. -/
theorem mixture_law (X : (Σ _k : κ, ι) → α) (a : α) :
    (Q.mixture S).law X a =
      ∑ k ∈ Q.s, Q.w k * (S k).law (fun i => X ⟨k, i⟩) a := by
  simp only [law, mixture, sum_filter, sum_sigma, mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by
    split_ifs <;> simp

/-- Expectations in a finite mixture are the weighted component expectations. -/
theorem mixture_mean (X : (Σ _k : κ, ι) → ℝ) :
    (Q.mixture S).mean X = ∑ k ∈ Q.s, Q.w k * (S k).mean (fun i => X ⟨k, i⟩) := by
  simp only [mean, mixture, sum_sigma, mul_sum, mul_assoc]

/-- Every value seen by a component in the outer support is seen by the mixture. -/
theorem image_component_subset_mixture (X : (Σ _k : κ, ι) → α)
    {k : κ} (hk : k ∈ Q.s) :
    (S k).s.image (fun i => X ⟨k, i⟩) ⊆ (Q.mixture S).s.image X := by
  rintro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  exact mem_image_of_mem X (mem_sigma.mpr ⟨hk, hi⟩)

/-- A positive-weight component can use the mixture law as a Gibbs comparison. -/
theorem H_component_mul_log_two_le (X : (Σ _k : κ, ι) → α)
    {k : κ} (hk : k ∈ Q.s) (hw : 0 < Q.w k) :
    (S k).H (fun i => X ⟨k, i⟩) * log 2 ≤
      ∑ i ∈ (S k).s, (S k).w i * (-log ((Q.mixture S).law X (X ⟨k, i⟩))) := by
  apply (S k).H_mul_log_two_le _ ((Q.mixture S).law X)
  · exact fun a _ => (Q.mixture S).law_nonneg X a
  · calc ∑ a ∈ (S k).s.image (fun i => X ⟨k, i⟩), (Q.mixture S).law X a
        ≤ ∑ a ∈ (Q.mixture S).s.image X, (Q.mixture S).law X a :=
          sum_le_sum_of_subset_of_nonneg (Q.image_component_subset_mixture S X hk)
            (fun a _ _ => (Q.mixture S).law_nonneg X a)
      _ = 1 := (Q.mixture S).sum_law X
  · intro i hi hwi
    exact (mul_pos hw hwi).trans_le
      ((Q.mixture S).w_le_law X (i := ⟨k, i⟩) (mem_sigma.mpr ⟨hk, hi⟩))

/-- The mixture cross entropy equals the average component cross entropy. -/
theorem H_mixture_mul_log_two (X : (Σ _k : κ, ι) → α) :
    (Q.mixture S).H X * log 2 = ∑ k ∈ Q.s, Q.w k *
      (∑ i ∈ (S k).s, (S k).w i * (-log ((Q.mixture S).law X (X ⟨k, i⟩)))) := by
  rw [H_mul_log_two_eq_sum]
  simp only [mixture, sum_sigma, mul_sum, mul_assoc]

/-- Entropy concavity for an arbitrary finite mixture of finite samples.
This is the residue-class averaging step of Theorem and the scale-averaging
step of the relevant section, with all weights and samples explicit.
-/
theorem H_mixture_ge_average (X : (Σ _k : κ, ι) → α) :
    ∑ k ∈ Q.s, Q.w k * (S k).H (fun i => X ⟨k, i⟩) ≤ (Q.mixture S).H X := by
  have hsum := sum_le_sum (s := Q.s) (fun k hk => show
      Q.w k * ((S k).H (fun i => X ⟨k, i⟩) * log 2) ≤
        Q.w k * (∑ i ∈ (S k).s, (S k).w i *
          (-log ((Q.mixture S).law X (X ⟨k, i⟩)))) from by
    rcases (Q.w_nonneg k hk).eq_or_lt with hz | hpos
    · rw [← hz, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (Q.H_component_mul_log_two_le S X hk hpos) hpos.le)
  simp only [← mul_assoc, ← sum_mul, ← Q.H_mixture_mul_log_two S X] at hsum
  exact le_of_mul_le_mul_right hsum log_two_pos'

/-- Agreement on the finite support preserves every atom of an observable law. -/
theorem law_congr (S : Sample ι) (X Y : ι → α) (a : α)
    (h : ∀ i ∈ S.s, X i = Y i) : S.law X a = S.law Y a := by
  unfold law
  congr 1
  exact filter_congr fun i hi => by rw [h i hi]

/-- A shared lower entropy bound for all components is preserved by their mixture.
-/
theorem H_mixture_ge_of_component_lower (X : (Σ _k : κ, ι) → α) {A : ℝ}
    (h : ∀ k ∈ Q.s, A ≤ (S k).H (fun i => X ⟨k, i⟩)) :
    A ≤ (Q.mixture S).H X := by
  calc A = ∑ k ∈ Q.s, Q.w k * A := by rw [← sum_mul, Q.sum_w, one_mul]
    _ ≤ ∑ k ∈ Q.s, Q.w k * (S k).H (fun i => X ⟨k, i⟩) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k hk) (Q.w_nonneg k hk)
    _ ≤ _ := Q.H_mixture_ge_average S X

end LambertDigits.Averages.Sample
