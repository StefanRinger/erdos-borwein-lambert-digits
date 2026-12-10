import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointCoupling
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointExterior
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointDeletion
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowMeans

/-! # Absolute joint U-window transfer under the original weights -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def restorationError (r C R:ℕ) (Y η:ℝ)
    (F:ReadField (Fin (Q Y)) (cellCount r C Y η*((c^r)^R)) (k C Y))
    (W:ℕ) (theta:Fin (W*((c^r)^R))→ℝ) : ℝ :=
  ∑ s,initialWeight Y s*((∑ v∈PartiallyActiveWindow.windows r C ((c^r)^R) W Y η,
    ‖(LambertDigits.Probability.Coupling.toCore F).windowChar s v theta-fullWindowChar d r C R Y η s v theta‖)/
      (PartiallyActiveWindow.windows r C ((c^r)^R) W Y η).card)

theorem restorationError_nonneg (r C R:ℕ) (Y η:ℝ)
    (F:ReadField (Fin (Q Y)) (cellCount r C Y η*((c^r)^R)) (k C Y))
    (W:ℕ) (theta:Fin (W*((c^r)^R))→ℝ) : 0≤restorationError d r C R Y η F W theta :=
  sum_nonneg (fun s _=>mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg (fun _ _=>norm_nonneg _)) (Nat.cast_nonneg _)))

theorem fullWindowChar_difference_le (r C R:ℕ) (Y η:ℝ)
    (K:∀s:Fin (Q Y),DataSourceModel.Coupling d C Y s)
    (hdQ:∀a∈words Y η,a∣Q Y) (hPU:(P Y:ℝ)≤windowUpper Y)
    (hS:∀p∈d.factors.S₀,p≤P Y) (s:Fin (Q Y)) {W:ℕ}
    (v:Fin W→Fin (cellCount r C Y η*((c^r)^R))) (theta:Fin W→ℝ) :
    ‖(LambertDigits.Probability.Coupling.toCore (PartiallyActiveUField.field d r C R Y η (goodClass C Y) K)).windowChar s v theta-
      fullWindowChar d r C R Y η s v theta‖ ≤
      2*(4/lambda Y^4+
        (∑ n∈classSample Y s,sampleWeight Y s n*(if remainderCapping C Y n then 1 else 0))+
        ∑ n∈classSample Y s,sampleWeight Y s n*(if squareError C Y n then 1 else 0))+
      (∑ n∈classSample Y s,sampleWeight Y s n*
        ‖windowVectorTest theta (fun j=>ReadField.hits (keptPath d r C R Y η (goodClass C Y) s n) (v j))-
          windowVectorTest theta (fun j=>ReadField.hits (fullPath d r C R Y η s n) (v j))‖)+
      ∑ n∈classSample Y s,sampleWeight Y s n*
        ‖windowVectorTest theta (fun j=>ReadField.hits (fullPath d r C R Y η s n) (v j))-
          windowVectorTest theta (fun j=>fullCellCount d r C R Y η n (v j))‖ := by
  let A:=(LambertDigits.Probability.Coupling.toCore (PartiallyActiveUField.field d r C R Y η (goodClass C Y) K)).windowChar s v theta
  let B:=keptWindowChar d r C R Y η (goodClass C Y) s v theta
  let C₀:=∑ n∈classSample Y s,(sampleWeight Y s n:ℂ)*windowVectorTest theta
    (fun j=>ReadField.hits (fullPath d r C R Y η s n) (v j))
  let D₀:=fullWindowChar d r C R Y η s v theta
  have h1:=window_char_coupling_le d r C R Y η K hdQ hPU hS s v theta
  have h2:=norm_sum_mul_sub_sum_mul_le (classSample Y s) (sampleWeight Y s)
    (fun n _=>sample_weight_nonneg Y s n)
    (fun n=>windowVectorTest theta (fun j=>ReadField.hits (keptPath d r C R Y η (goodClass C Y) s n) (v j)))
    (fun n=>windowVectorTest theta (fun j=>ReadField.hits (fullPath d r C R Y η s n) (v j)))
  have h3:=norm_sum_mul_sub_sum_mul_le (classSample Y s) (sampleWeight Y s)
    (fun n _=>sample_weight_nonneg Y s n)
    (fun n=>windowVectorTest theta (fun j=>ReadField.hits (fullPath d r C R Y η s n) (v j)))
    (fun n=>windowVectorTest theta (fun j=>fullCellCount d r C R Y η n (v j)))
  change ‖A-B‖≤_ at h1
  change ‖B-C₀‖≤_ at h2
  change ‖C₀-D₀‖≤_ at h3
  change ‖A-D₀‖≤_
  linarith [norm_sub_le_norm_sub_add_norm_sub A B C₀,
    norm_sub_le_norm_sub_add_norm_sub A C₀ D₀]

theorem restorationError_transfer (r C R:ℕ) (Y η:ℝ)
    (K:∀s:Fin (Q Y),DataSourceModel.Coupling d C Y s)
    (hdQ:∀a∈words Y η,a∣Q Y) (hPU:(P Y:ℝ)≤windowUpper Y)
    (hS:∀p∈d.factors.S₀,p≤P Y) (W:ℕ)
    (hV:0<(PartiallyActiveWindow.windows r C ((c^r)^R) W Y η).card)
    (theta:Fin (W*((c^r)^R))→ℝ) :
    restorationError d r C R Y η
      (PartiallyActiveUField.field d r C R Y η (goodClass C Y) K) W theta ≤
      2*(4/lambda Y^4+restCapMass C Y+squareMass C Y)+
        deletionMean d r C R Y η W (windowVectorTest theta)+
        outsideMean d r C R Y η W (windowVectorTest theta) := by
  let V:=PartiallyActiveWindow.windows r C ((c^r)^R) W Y η
  let bad s:=2*(4/lambda Y^4+
    (∑ n∈classSample Y s,sampleWeight Y s n*(if remainderCapping C Y n then 1 else 0))+
    ∑ n∈classSample Y s,sampleWeight Y s n*(if squareError C Y n then 1 else 0))
  have hVne:(V.card:ℝ)≠0 := by exact_mod_cast hV.ne'
  have hs (s:Fin (Q Y)) :
      ((∑ v∈V,‖(LambertDigits.Probability.Coupling.toCore (PartiallyActiveUField.field d r C R Y η (goodClass C Y) K)).windowChar s v theta-
        fullWindowChar d r C R Y η s v theta‖)/V.card) ≤ bad s+
      (∑ n∈classSample Y s,sampleWeight Y s n*
        deletionWindowError d r C R Y η W (windowVectorTest theta) s n)+
      ∑ n∈classSample Y s,sampleWeight Y s n*
        outsideWindowError d r C R Y η W (windowVectorTest theta) s n := by
    have hh:=div_le_div_of_nonneg_right (sum_le_sum (fun v (_:v∈V)=>
      fullWindowChar_difference_le d r C R Y η K hdQ hPU hS s v theta)) (Nat.cast_nonneg V.card : (0:ℝ)≤V.card)
    simp only [sum_add_distrib,add_div] at hh
    rw [PartiallyActiveWindowTransfer.window_mean_swap,PartiallyActiveWindowTransfer.window_mean_swap] at hh
    simpa only [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hVne,
      deletionWindowError,outsideWindowError,V,bad] using hh
  have hrst:PartiallyActiveEmptyField.sampleMean Y (fun _ n=>if remainderCapping C Y n then (1:ℝ) else 0)=restCapMass C Y := by
    rw [PartiallyActiveEmptyField.sampleMean_source]
    unfold LambertDigits.Additive.Model.TameModel.restCapMass
    apply sum_congr rfl
    intro n hn
    congr 1
    unfold LambertDigits.Additive.Model.TameModel.remainderCapping
    split_ifs <;> rfl
  have hsq:PartiallyActiveEmptyField.sampleMean Y (fun _ n=>if squareError C Y n then (1:ℝ) else 0)=squareMass C Y := by
    rw [PartiallyActiveEmptyField.sampleMean_source]
    unfold squareMass
    apply sum_congr rfl
    intro n hn
    congr 1
    unfold LambertDigits.Additive.Model.TameModel.squareError
    split_ifs <;> rfl
  have hbad:(∑ s:Fin (Q Y),initialWeight Y s*bad s)=2*(4/lambda Y^4+restCapMass C Y+squareMass C Y) := by
    unfold bad
    simp_rw [mul_add,sum_add_distrib]
    rw [←sum_mul,initial_weight_sum,one_mul]
    rw [←hrst,←hsq]
    unfold PartiallyActiveEmptyField.sampleMean
    simp only [mul_sum,mul_assoc,mul_left_comm,mul_comm]
  have hh:=sum_le_sum (s:=univ) (fun s _=>mul_le_mul_of_nonneg_left (hs s) (initial_weight_nonneg Y s))
  change restorationError d r C R Y η _ W theta ≤ _ at hh
  simp only [mul_add,sum_add_distrib] at hh
  rw [hbad] at hh
  exact hh

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
