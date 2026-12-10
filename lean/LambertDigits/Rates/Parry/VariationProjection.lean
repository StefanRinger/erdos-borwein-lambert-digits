import LambertDigits.Rates.Parry.MeanLaw

/-! Deterministic projections contract the literal finite total variation. -/
noncomputable section
open Finset LambertDigits.Probability LambertDigits.Averages
open scoped Classical
namespace LambertDigits.Rates.Parry

theorem finiteTV_image_le {α γ : Type*} [Fintype α] [Fintype γ]
    (p q : α→ℝ) (f : α→γ) :
    finiteTV (imageWeight p f) (imageWeight q f) ≤ finiteTV p q := by
  have ht (b : γ) : |imageWeight p f b-imageWeight q f b| ≤
      imageWeight (fun a=>|p a-q a|) f b := by
    have he : imageWeight p f b-imageWeight q f b =
        ∑ a, if f a=b then p a-q a else 0 := by
      simp only [imageWeight,←sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      split_ifs <;> ring
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans_eq
    unfold imageWeight
    apply sum_congr rfl
    intro a _
    split_ifs <;> simp
  have hsum:=sum_le_sum (s:=(univ:Finset γ)) (fun b _=>ht b)
  rw [image_weight_sum] at hsum
  unfold finiteTV finiteL1
  linarith

/-- The probability discrepancy of each atom is at most total variation. -/
theorem abs_atom_le_finiteTV {α : Type*} [Fintype α] (p q : Law α) (a : α) :
    |p.mass a-q.mass a|≤finiteTV p.mass q.mass := by
  let A:=univ.erase a
  have hz : (∑ b∈A,(p.mass b-q.mass b))=-(p.mass a-q.mass a) := by
    have hp:=sum_erase_add (univ:Finset α) (fun b=>p.mass b-q.mass b) (mem_univ a)
    have ht : (∑ b,(p.mass b-q.mass b))=0 := by
      rw [sum_sub_distrib,p.sum_eq_one,q.sum_eq_one,sub_self]
    rw [ht] at hp
    dsimp only [A]
    linarith
  have h:=abs_sum_le_sum_abs (fun b=>p.mass b-q.mass b) A
  rw [hz,abs_neg] at h
  have hs:=sum_erase_add (univ:Finset α) (fun b=>|p.mass b-q.mass b|) (mem_univ a)
  unfold finiteTV finiteL1
  dsimp only [A] at h
  linarith

#print axioms finiteTV_image_le
end LambertDigits.Rates.Parry
