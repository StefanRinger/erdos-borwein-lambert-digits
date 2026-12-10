import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteEntropy

/-! # Finite sample mixtures and entropy concavity in nats

Component sample supports and their actual weights remain explicit.
-/

open Finset Real
open scoped Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer.Sample

noncomputable section

variable {κ ι α : Type*} [DecidableEq α]

/-- The actual uniform law on a nonempty finite set. -/
def uniformOn (s : Finset ι) (hs : s.Nonempty) : Sample ι where
  s := s
  w := fun _ => 1/(s.card : ℝ)
  w_nonneg := fun _ _ => by positivity
  sum_w := by
    have hc0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    simp only [sum_const,nsmul_eq_mul,mul_one_div,div_self hc0]

theorem uniformOn_law (s : Finset ι) (hs : s.Nonempty) (X : ι → α) (a : α) :
    (uniformOn s hs).law X a = ((s.filter fun i => X i = a).card : ℝ)/(s.card : ℝ) := by
  simp only [law,uniformOn,sum_const,nsmul_eq_mul,mul_one_div]

theorem uniformOn_expectation (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    (uniformOn s hs).expectation f = (∑ i ∈ s, f i)/(s.card : ℝ) := by
  change (∑ i ∈ s, (1/(s.card : ℝ))*f i) = _
  rw [← mul_sum]
  ring

variable (Q : Sample κ) (S : κ → Sample ι)

/-- Select a component according to Q, then use its displayed finite sample. -/
def mixture : Sample (Σ _k : κ, ι) where
  s := Q.s.sigma (fun k => (S k).s)
  w := fun p => Q.w p.1 * (S p.1).w p.2
  w_nonneg := fun p hp => mul_nonneg (Q.w_nonneg p.1 (mem_sigma.mp hp).1)
    ((S p.1).w_nonneg p.2 (mem_sigma.mp hp).2)
  sum_w := by
    rw [sum_sigma]
    simp only [← mul_sum,Sample.sum_w,mul_one]

theorem mixture_law (X : (Σ _k : κ, ι) → α) (a : α) :
    (Q.mixture S).law X a =
      ∑ k ∈ Q.s, Q.w k * (S k).law (fun i => X ⟨k,i⟩) a := by
  simp only [law,mixture,sum_filter,sum_sigma,mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by
    split_ifs <;> simp

theorem mixture_expectation (X : (Σ _k : κ, ι) → ℝ) :
    (Q.mixture S).expectation X =
      ∑ k ∈ Q.s, Q.w k * (S k).expectation (fun i => X ⟨k,i⟩) := by
  simp only [expectation,mixture,sum_sigma,mul_sum,mul_assoc]

theorem image_component_subset_mixture (X : (Σ _k : κ, ι) → α)
    {k : κ} (hk : k ∈ Q.s) :
    (S k).s.image (fun i => X ⟨k,i⟩) ⊆ (Q.mixture S).s.image X := by
  rintro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact mem_image_of_mem X (mem_sigma.mpr ⟨hk,hi⟩)

/-- A positive component uses the actual mixture law as a Gibbs comparison. -/
theorem H_component_le_mixture_crossEntropy (X : (Σ _k : κ, ι) → α)
    {k : κ} (hk : k ∈ Q.s) (hw : 0 < Q.w k) :
    (S k).H (fun i => X ⟨k,i⟩) ≤
      ∑ i ∈ (S k).s, (S k).w i * (-log ((Q.mixture S).law X (X ⟨k,i⟩))) := by
  apply (S k).H_le_crossEntropy _ ((Q.mixture S).law X)
  · exact fun a _ => (Q.mixture S).law_nonneg X a
  · calc ∑ a ∈ (S k).s.image (fun i => X ⟨k,i⟩), (Q.mixture S).law X a
        ≤ ∑ a ∈ (Q.mixture S).s.image X, (Q.mixture S).law X a :=
          sum_le_sum_of_subset_of_nonneg (Q.image_component_subset_mixture S X hk)
            (fun a _ _ => (Q.mixture S).law_nonneg X a)
      _ = 1 := (Q.mixture S).sum_law X
  · intro i hi hwi
    exact (mul_pos hw hwi).trans_le
      ((Q.mixture S).w_le_law X (i := ⟨k,i⟩) (mem_sigma.mpr ⟨hk,hi⟩))

theorem H_mixture_crossEntropy (X : (Σ _k : κ, ι) → α) :
    (Q.mixture S).H X = ∑ k ∈ Q.s, Q.w k *
      (∑ i ∈ (S k).s, (S k).w i * (-log ((Q.mixture S).law X (X ⟨k,i⟩)))) := by
  rw [H_eq_expectation]
  simp only [expectation,mixture,sum_sigma,mul_sum,mul_assoc]

/-- Finite entropy concavity for the actual mixture, in the existing nats convention. -/
theorem H_mixture_ge_average (X : (Σ _k : κ, ι) → α) :
    ∑ k ∈ Q.s, Q.w k * (S k).H (fun i => X ⟨k,i⟩) ≤ (Q.mixture S).H X := by
  rw [Q.H_mixture_crossEntropy S X]
  apply sum_le_sum
  intro k hk
  rcases (Q.w_nonneg k hk).eq_or_lt with hz | hpos
  · rw [← hz,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (Q.H_component_le_mixture_crossEntropy S X hk hpos) hpos.le

end
end LambertDigits.Digits.Foundation.EntropyTransfer.Sample
