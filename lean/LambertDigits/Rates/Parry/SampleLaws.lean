import LambertDigits.Rates.Parry.FiniteObservations
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ModelTransfer

/-! Literal finite sample laws and their exact pushforwards. -/
noncomputable section
open Finset LambertDigits.Probability LambertDigits.Averages
namespace LambertDigits.Rates.Parry
variable {ι α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq ι] [DecidableEq α] [DecidableEq γ]

def sampleLaw (S : Sample ι) (f : ι→α) : Law α where
  mass := S.law f
  nonneg := S.law_nonneg f
  sum_eq_one := S.sum_law_univ f

theorem image_sampleLaw (S : Sample ι) (f : ι→α) (g : α→γ) (c : γ) :
    (imageLaw (sampleLaw S f) g).mass c = S.law (fun i=>g (f i)) c := by
  have hz (a : α) (ha : a ∉ S.s.image f) : S.law f a = 0 := by
    apply sum_eq_zero
    intro i hi
    exact (ha (mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)).elim
  calc
    _ = ∑ a, S.law f a * (if g a=c then 1 else 0) := by
      simp only [imageLaw,imageWeight,sampleLaw,mul_ite,mul_one,mul_zero]
      apply sum_congr rfl
      intro a _
      split_ifs <;> rfl
    _ = ∑ a ∈ S.s.image f, S.law f a * (if g a=c then 1 else 0) := by
      symm
      apply sum_subset (subset_univ _)
      intro a _ ha
      rw [hz a ha,zero_mul]
    _ = ∑ i ∈ S.s, S.w i * (if g (f i)=c then 1 else 0) := S.sum_law_mul _ _
    _ = _ := by simp only [Sample.law,sum_filter,mul_ite,mul_one,mul_zero]

theorem marginal_image_sampleLaw {n : ℕ} (S : Sample ι) (f : ι→α)
    (g : α→Fin n→γ) (j : Fin n) (c : γ) :
    pathMarginal (imageLaw (sampleLaw S f) g).mass j c =
      S.law (fun i=>g (f i) j) c := by
  change imageWeight (imageWeight (sampleLaw S f).mass g) (fun w=>w j) c = _
  rw [image_weight_comp]
  exact image_sampleLaw S f (fun a=>g a j) c
end LambertDigits.Rates.Parry
