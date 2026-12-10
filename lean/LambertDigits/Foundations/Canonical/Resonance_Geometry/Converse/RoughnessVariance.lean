import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughnessCRT
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.RoughRangeCount

/-!
# Positive divisor expansion and the exact short-interval variance

No variance estimate is an input. Each squarefree-divisor coefficient
is nonnegative, including the zero factor at the prime two. A congruence
class among K consecutive indices has at most K/q+1 members.
-/
namespace LambertDigits.Resonance.Geometry.Converse.RoughnessVariance

open Finset Real LambertDigits.Averages LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

def divisorCoefficient (P U : Finset ℕ) : ℝ :=
  (∏p∈U,(p:ℝ)⁻¹)*(∏p∈P\U,(1-2/(p:ℝ)))
def pairKernel (P : Finset ℕ) (i j : ℕ) : ℝ :=
  ∏p∈P,(1-2/(p:ℝ)+(if Nat.ModEq p i j then (p:ℝ)⁻¹ else 0))
def primeDensity (P : Finset ℕ) : ℝ := ∏p∈P,(1-(p:ℝ)⁻¹)

theorem divisorCoefficient_nonneg (P U : Finset ℕ)
    (hP : ∀p∈P,p.Prime) : 0≤divisorCoefficient P U := by
  apply mul_nonneg (by positivity)
  apply prod_nonneg
  intro p hp
  have hpP := hP p (mem_sdiff.mp hp).1
  have hp0 : (0:ℝ)<p := by exact_mod_cast hpP.pos
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hpP.two_le
  exact sub_nonneg.mpr ((div_le_one hp0).mpr hp2)

theorem modEq_primeProduct_iff (P : Finset ℕ) (hP : ∀p∈P,p.Prime) (i j : ℕ) :
    Nat.ModEq (primeProduct P) i j ↔ ∀p∈P,Nat.ModEq p i j := by
  rcases le_total i j with hij | hji
  · simp_rw [Nat.modEq_iff_dvd' hij]
    exact primeProduct_dvd_iff hP _
  · have he (q:ℕ) : Nat.ModEq q i j ↔ q∣i-j := Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hji)
    simp_rw [he]
    exact primeProduct_dvd_iff hP _

theorem pairKernel_expansion (P : Finset ℕ) (hP : ∀p∈P,p.Prime) (i j : ℕ) :
    pairKernel P i j = ∑U∈P.powerset,
      divisorCoefficient P U*(if Nat.ModEq (primeProduct U) i j then 1 else 0) := by
  unfold pairKernel
  have hf (p:ℕ) : (if Nat.ModEq p i j then (p:ℝ)⁻¹ else 0) =
      (p:ℝ)⁻¹*(if Nat.ModEq p i j then 1 else 0) := by split_ifs <;> simp
  calc
    _ = ∏p∈P,((if Nat.ModEq p i j then (p:ℝ)⁻¹ else 0)+(1-2/(p:ℝ))) := by
      apply prod_congr rfl
      intro p hp
      ring
    _ = ∑U∈P.powerset,(∏p∈U,(if Nat.ModEq p i j then (p:ℝ)⁻¹ else 0))*
        ∏p∈P\U,(1-2/(p:ℝ)) := prod_add _ _ _
    _ = _ := by
      apply sum_congr rfl
      intro U hU
      simp_rw [hf]
      rw [prod_mul_distrib,prod_boole]
      simp only [← modEq_primeProduct_iff U (fun p hp => hP p (mem_powerset.mp hU hp))]
      unfold divisorCoefficient
      ring

theorem divisorCoefficient_sum (P : Finset ℕ) :
    ∑U∈P.powerset,divisorCoefficient P U = primeDensity P := by
  unfold divisorCoefficient
  rw [← prod_add]
  apply prod_congr rfl
  intro p hp
  simp only [div_eq_mul_inv]
  ring

theorem divisorCoefficient_div_sum (P : Finset ℕ) :
    ∑U∈P.powerset,divisorCoefficient P U/(primeProduct U:ℝ) = (primeDensity P)^2 := by
  have he (U:Finset ℕ) : divisorCoefficient P U/(primeProduct U:ℝ) =
      (∏p∈U,((p:ℝ)⁻¹)^2)*(∏p∈P\U,(1-2/(p:ℝ))) := by
    simp only [divisorCoefficient,primeProduct,Nat.cast_prod,div_eq_mul_inv,prod_inv_distrib,prod_pow]
    ring
  simp_rw [he]
  rw [← prod_add]
  unfold primeDensity
  rw [← prod_pow]
  apply prod_congr rfl
  intro p hp
  simp only [div_eq_mul_inv]
  ring

theorem congruent_pair_sum_le {q:ℕ} (hq:0<q) (K:ℕ) :
    (∑i∈range K,∑j∈range K,if Nat.ModEq q i j then (1:ℝ) else 0) ≤
      (K:ℝ)^2/q+K := by
  have hinner (i:ℕ) : (∑j∈range K,if Nat.ModEq q i j then (1:ℝ) else 0) ≤ (K:ℝ)/q+1 := by
    have he := (abs_le.mp (range_modEq_card_error hq K i)).2
    have hi : (∑j∈range K,if Nat.ModEq q i j then (1:ℝ) else 0) =
        (((range K).filter fun j=>Nat.ModEq q j i).card:ℝ) := by
      simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      apply sum_congr rfl
      intro j hj
      simp only [Nat.ModEq.comm]
    rw [hi]
    linarith only [he]
  calc
    _ ≤ ∑_i∈range K,((K:ℝ)/q+1) := sum_le_sum fun i hi=>hinner i
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring

/-- Positive coefficients permit the sharp variance-size error K*rho. -/
theorem pairKernel_sum_le (P : Finset ℕ) (hP:∀p∈P,p.Prime) (K:ℕ) :
    (∑i∈range K,∑j∈range K,pairKernel P i j) ≤
      (K:ℝ)^2*(primeDensity P)^2+(K:ℝ)*primeDensity P := by
  simp_rw [pairKernel_expansion P hP]
  have hswitch : (∑i∈range K,∑j∈range K,∑U∈P.powerset,
      divisorCoefficient P U*(if Nat.ModEq (primeProduct U) i j then (1:ℝ) else 0)) =
      ∑U∈P.powerset,divisorCoefficient P U*
        (∑i∈range K,∑j∈range K,if Nat.ModEq (primeProduct U) i j then (1:ℝ) else 0) := by
    calc
      _ = ∑i∈range K,∑U∈P.powerset,∑j∈range K,
          divisorCoefficient P U*(if Nat.ModEq (primeProduct U) i j then (1:ℝ) else 0) := by
        apply sum_congr rfl
        intro i hi
        exact sum_comm
      _ = ∑U∈P.powerset,∑i∈range K,∑j∈range K,
          divisorCoefficient P U*(if Nat.ModEq (primeProduct U) i j then (1:ℝ) else 0) := sum_comm
      _ = _ := by simp only [mul_sum]
  rw [hswitch]
  calc
    _ ≤ ∑U∈P.powerset,divisorCoefficient P U*((K:ℝ)^2/(primeProduct U:ℝ)+K) := by
      apply sum_le_sum
      intro U hU
      apply mul_le_mul_of_nonneg_left
        (congruent_pair_sum_le (prod_pos fun p hp => (hP p (mem_powerset.mp hU hp)).pos) K)
        (divisorCoefficient_nonneg P U hP)
    _ = (K:ℝ)^2*(∑U∈P.powerset,divisorCoefficient P U/(primeProduct U:ℝ))+
        (K:ℝ)*(∑U∈P.powerset,divisorCoefficient P U) := by
      simp only [mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro U hU <;> ring
    _ = _ := by rw [divisorCoefficient_div_sum,divisorCoefficient_sum]

/-- Reusable final variance step for the actual CRT/ceiling pair means. -/
theorem count_centered_secondMoment_le {Ω:Type*} [Fintype Ω] [Nonempty Ω]
    (P : Finset ℕ) (hP:∀p∈P,p.Prime) (K:ℕ) (R:ℕ→Ω→ℝ)
    (hmean:∀j∈range K,uniformMean (R j)=primeDensity P)
    (hpair:∀i∈range K,∀j∈range K,
      uniformMean (fun x=>R i x*R j x)=pairKernel P i j) :
    uniformMean (fun x=>(∑j∈range K,R j x)-(K:ℝ)*primeDensity P |> fun y=>y^2) ≤
      (K:ℝ)*primeDensity P := by
  let X (x:Ω) : ℝ := ∑j∈range K,R j x
  have hm : uniformMean X=(K:ℝ)*primeDensity P := by
    rw [uniformMean_sum]
    rw [sum_congr rfl hmean]
    simp
  have hsecond : uniformMean (fun x=>X x^2) ≤
      (K:ℝ)^2*(primeDensity P)^2+(K:ℝ)*primeDensity P := by
    have hid (x:Ω) : X x^2=∑i∈range K,∑j∈range K,R i x*R j x := by
      dsimp [X]
      rw [pow_two,sum_mul_sum]
    simp_rw [hid]
    rw [uniformMean_sum]
    simp_rw [uniformMean_sum]
    have he : (∑i∈range K,∑j∈range K,uniformMean (fun x=>R i x*R j x))=
        ∑i∈range K,∑j∈range K,pairKernel P i j := by
      apply sum_congr rfl
      intro i hi
      exact sum_congr rfl (fun j hj=>hpair i hi j hj)
    rw [he]
    exact pairKernel_sum_le P hP K
  have hc : (Fintype.card Ω:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hcenter : uniformMean (fun x=>(X x-(K:ℝ)*primeDensity P)^2)=
      uniformMean (fun x=>X x^2)-2*((K:ℝ)*primeDensity P)*uniformMean X+
        ((K:ℝ)*primeDensity P)^2 := by
    have hp (x:Ω) : (X x-(K:ℝ)*primeDensity P)^2 =
        X x^2-2*((K:ℝ)*primeDensity P)*X x+((K:ℝ)*primeDensity P)^2 := by ring
    simp_rw [hp]
    simp only [uniformMean,sum_add_distrib,sum_sub_distrib,← mul_sum,
      sum_const,card_univ,nsmul_eq_mul]
    field_simp
  change uniformMean (fun x=>(X x-(K:ℝ)*primeDensity P)^2)≤_
  rw [hcenter,hm]
  nlinarith only [hsecond]

#print axioms pairKernel_expansion
#print axioms pairKernel_sum_le
#print axioms count_centered_secondMoment_le

end
end LambertDigits.Resonance.Geometry.Converse.RoughnessVariance
