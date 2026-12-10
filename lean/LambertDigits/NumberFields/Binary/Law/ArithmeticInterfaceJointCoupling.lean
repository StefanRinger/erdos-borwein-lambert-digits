import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointArithmetic

/-! # One joint coupling error for the original U-field -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem model_window_char (r C R : ℕ) (Y η : ℝ) (good:Fin (Q Y)→Prop)
    (K:∀s:Fin (Q Y),DataSourceModel.Coupling d C Y s)
    (s:Fin (Q Y)) {W:ℕ} (v:Fin W→Fin (cellCount r C Y η*((c^r)^R))) (theta:Fin W→ℝ) :
    (LambertDigits.Probability.Coupling.toCore (PartiallyActiveUField.field d r C R Y η good K)).windowChar s v theta =
      meanC (K s).law (fun nz=>windowVectorTest theta
        (fun j=>ReadField.hits (coupledPath d r C R Y η good s nz) (v j))) := by
  rw [kernel_window_char_eq_vector_test]
  change (∑ x,((PartiallyActiveUField.field d r C R Y η good K).P s x:ℂ)*
    windowVectorTest theta (fun j=>ReadField.hits x (v j)))=_
  have hP (x:Fin (k C Y)→Finset (Fin (cellCount r C Y η*((c^r)^R)))) :
      (PartiallyActiveUField.field d r C R Y η good K).P s x =
        ((K s).law.image (coupledPath d r C R Y η good s)).mass x :=
    DataSourceModel.read_mass d (K s) (fun i=>read C Y η good s i.val)
      (readLists d r C R Y η good s) x
  simp_rw [hP]
  exact mean_c_image_fintype (K s).law (coupledPath d r C R Y η good s) _

def keptWindowChar (r C R : ℕ) (Y η : ℝ) (good:Fin (Q Y)→Prop)
    (s:Fin (Q Y)) {W:ℕ} (v:Fin W→Fin (cellCount r C Y η*((c^r)^R))) (theta:Fin W→ℝ) : ℂ :=
  ∑ n∈classSample Y s,(sampleWeight Y s n:ℂ)*windowVectorTest theta
    (fun j=>ReadField.hits (keptPath d r C R Y η good s n) (v j))

private theorem sample_test_error_le (C:ℕ) (Y:ℝ) (s:Fin (Q Y)) (f g:ℕ→ℂ)
    (hf:∀n,‖f n‖≤1) (hg:∀n,‖g n‖≤1)
    (he:∀n,n%Q Y=s.val→¬remainderCapping C Y n→¬squareError C Y n→f n=g n) :
    ‖(∑ n∈classSample Y s,(sampleWeight Y s n:ℂ)*f n)-
      ∑ n∈classSample Y s,(sampleWeight Y s n:ℂ)*g n‖ ≤
      2*((∑ n∈classSample Y s,sampleWeight Y s n*(if remainderCapping C Y n then 1 else 0))+
        ∑ n∈classSample Y s,sampleWeight Y s n*(if squareError C Y n then 1 else 0)) := by
  apply (norm_sum_mul_sub_sum_mul_le (classSample Y s) (sampleWeight Y s)
    (fun n _=>sample_weight_nonneg Y s n) f g).trans
  rw [mul_add,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hh:‖f n-g n‖≤2*(if remainderCapping C Y n then 1 else 0)+
      2*(if squareError C Y n then 1 else 0) := by
    have hb := (norm_sub_le (f n) (g n)).trans (add_le_add (hf n) (hg n))
    by_cases hr:remainderCapping C Y n
    · split_ifs <;> linarith
    by_cases hq:squareError C Y n
    · split_ifs <;> linarith
    · rw [he n (mem_filter.mp hn).2 hr hq,sub_self,norm_zero,if_neg hr,if_neg hq]
      norm_num
  have hp:=mul_le_mul_of_nonneg_left hh (sample_weight_nonneg Y s n)
  nlinarith

theorem window_char_coupling_le (r C R : ℕ) (Y η : ℝ)
    (K:∀s:Fin (Q Y),DataSourceModel.Coupling d C Y s)
    (hdQ:∀a∈words Y η,a∣Q Y) (hPU:(P Y:ℝ)≤windowUpper Y)
    (hS:∀p∈d.factors.S₀,p≤P Y) (s:Fin (Q Y)) {W:ℕ}
    (v:Fin W→Fin (cellCount r C Y η*((c^r)^R))) (theta:Fin W→ℝ) :
    ‖(LambertDigits.Probability.Coupling.toCore (PartiallyActiveUField.field d r C R Y η (goodClass C Y) K)).windowChar s v theta-
      keptWindowChar d r C R Y η (goodClass C Y) s v theta‖ ≤
      2*(4/lambda Y^4+
        (∑ n∈classSample Y s,sampleWeight Y s n*(if remainderCapping C Y n then 1 else 0))+
        ∑ n∈classSample Y s,sampleWeight Y s n*(if squareError C Y n then 1 else 0)) := by
  rw [model_window_char]
  let f:=fun n=>windowVectorTest theta (fun j=>ReadField.hits
    (empiricalPath d r C R Y η (goodClass C Y) s n) (v j))
  let g:=fun n=>windowVectorTest theta (fun j=>ReadField.hits
    (keptPath d r C R Y η (goodClass C Y) s n) (v j))
  have h1:=DataSourceModel.read_test_compare_complex d (K s)
    (fun i=>read C Y η (goodClass C Y) s i.val)
    (fun ys=>windowVectorTest theta (fun j=>ReadField.hits
      (readLists d r C R Y η (goodClass C Y) s ys) (v j)))
    1 (by norm_num) (fun _=>(norm_window_vector_test _ _).le)
  have h2:=sample_test_error_le C Y s f g
    (fun _=>(norm_window_vector_test _ _).le) (fun _=>(norm_window_vector_test _ _).le)
    (fun n hn hr hq=>by
      simp only [f,g,empiricalPath_eq_keptPath d r C R Y η s n hn hdQ hPU hS hr hq])
  have h3:=norm_sub_le_norm_sub_add_norm_sub
    (meanC (K s).law (fun nz=>windowVectorTest theta (fun j=>ReadField.hits
      (coupledPath d r C R Y η (goodClass C Y) s nz) (v j))))
    (∑ n∈classSample Y s,(sampleWeight Y s n:ℂ)*f n)
    (keptWindowChar d r C R Y η (goodClass C Y) s v theta)
  change ‖_-(∑ n∈classSample Y s,(sampleWeight Y s n:ℂ)*f n)‖≤_ at h1
  change ‖_-keptWindowChar d r C R Y η (goodClass C Y) s v theta‖≤_ at h2
  simp only [coupledPath] at h3 ⊢
  linarith

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
