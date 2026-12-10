import LambertDigits.Additive.GroupedCouplingRestoration

/-! # Original full class and independent residue averages for grouped voids -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace LambertDigits.Additive.GroupedTame
open PaperParameter PaperArray TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal independent uniform residue mean. -/
def residueMean (F : Finset ℕ) (h : Fin (patternSpan F)→ℝ) : ℝ :=
  (∑r,h r)/(patternSpan F : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), independent
residue averaging retains every original constant cost exactly. -/
theorem residueMeanConst (F : Finset ℕ) (c : ℝ) : residueMean F (fun _=>c)=c := by
  have h : (patternSpan F : ℝ)≠0 := by exact_mod_cast (patternSpanPositive F).ne'
  simp [residueMean,h]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), actual
residue averaging is additive. -/
theorem residueMeanAdd (F : Finset ℕ) (h g : Fin (patternSpan F)→ℝ) :
    residueMean F (fun r=>h r+g r)=residueMean F h+residueMean F g := by
  simp only [residueMean,sum_add_distrib,add_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), actual
residue averaging preserves a pointwise comparison. -/
theorem residueMeanMono (F : Finset ℕ) {h g : Fin (patternSpan F)→ℝ}
    (hle : ∀r,h r ≤ g r) : residueMean F h ≤ residueMean F g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun r _=>hle r)) (Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
initial class retains its actual conditional source law before the independent residue mean. -/
def retainedVoidMean (F : Finset ℕ) (f : ℕ→ℕ) (C : ℕ) (Y η : ℝ) : ℝ :=
  ∑a : Fin (Q Y),initialWeight Y a*residueMean F (fun r=>
    ∑n∈probe Y,sampleWeight Y a n*emptyProportion
      (sourcePath F f C Y η (goodClass C Y) a r n))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original deletion numerator is normalized by the true common group count. -/
def groupDeletionMass (F : Finset ℕ) (C : ℕ) (Y η : ℝ) : ℝ :=
  (∑a : Fin (Q Y),initialWeight Y a*deletionSum C Y η a)/cellCount F C Y η

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the grouped
field void is exactly the original coupling mean with its independent residue. -/
theorem fieldVoidEqMean (F : Finset ℕ) (f : ℕ→ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y)→Prop) (K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a) :
    (field F f C Y η good K).empty=
      ∑a : Fin (Q Y),initialWeight Y a*residueMean F (fun r=>
        (K a).law.mean (fun nz=>emptyProportion (modelPath F f C Y η good a r nz))) := by
  rw [ReadField.empty_eq_weighted]
  change (∑s,(field F f C Y η good K).π s*
    (field F f C Y η good K).expectation s (fun x=>emptyProportion x))=_
  simp_rw [fieldExpectation,fieldInitialWeight]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a ha
  simp only [residueMean,div_eq_mul_inv,mul_sum,sum_mul,initialWeight]
  apply sum_congr rfl
  intro r hr
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), averaging
the exact grouped model/source comparison pays the original common failure masses once. -/
theorem fieldVoidLeRetained (F : Finset ℕ) {f : ℕ→ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ) (K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a)
    (hdQ : ∀d∈words Y η,d∣Q Y) (hdP : ∀d∈words Y η,d ≤ P Y)
    (hcover : ∀d∈words Y η,∀p : ℕ,p.Prime→p ≤ P Y→p∣Q Y/d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (field F f C Y η (goodClass C Y) K).empty ≤ retainedVoidMean F f C Y η+
      4/lambda Y^4+restCapMass C Y+squareMass C Y := by
  rw [fieldVoidEqMean]
  calc
    _  ≤  ∑a : Fin (Q Y),initialWeight Y a*
      (residueMean F (fun r=>∑n∈probe Y,sampleWeight Y a n*
        emptyProportion (sourcePath F f C Y η (goodClass C Y) a r n))+
        4/lambda Y^4+
        (∑n∈probe Y,sampleWeight Y a n*(if remainderCapping C Y n then 1 else 0))+
        ∑n∈probe Y,sampleWeight Y a n*(if squareError C Y n then 1 else 0)) := by
      apply sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y a)
      have hh := residueMeanMono F (fun r=>modelVoidLeSource F hf C Y η a r (K a)
        hdQ hdP hcover hPU)
      simpa only [residueMeanAdd,residueMeanConst] using hh
    _ = _ := by
      simp only [mul_add,sum_add_distrib]
      rw [←sum_mul,initial_weight_sum,one_mul,class_mean_eq_assembly,class_mean_eq_assembly]
      simp only [retainedVoidMean,TameModel.restCapMass,TameModel.squareMass,
        TameModel.remainderCapping,TameModel.squareError]
      congr 1
      · congr 1
        apply sum_congr rfl
        intro n hn
        congr 1
        split_ifs <;> rfl
      · apply sum_congr rfl
        intro n hn
        congr 1
        split_ifs <;> rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), full
arithmetic group emptiness averages to the unchanged original AP inner-void statistic. -/
theorem fullSourceMeanEqInner (F : Finset ℕ) (f : ℕ→ℕ) (C : ℕ) (Y η : ℝ) :
    (∑a : Fin (Q Y),initialWeight Y a*residueMean F (fun r=>
      ∑n∈probe Y,sampleWeight Y a n*emptyProportion (fullSourcePath F f C Y η a r n)))=
      innerVoidSampleMean F f C Y η := by
  simp_rw [fullSourceVoidEqInner]
  have hswap (a : Fin (Q Y)) :
      residueMean F (fun r=>∑n∈probe Y,sampleWeight Y a n*
        groupedInnerVoidMean f F (words Y η) (TameParameters.x0 C Y) (ell Y)
          (TameParameters.LPrime C Y) r n)=
      ∑n∈probe Y,sampleWeight Y a n*
        residueMean F (fun r=>groupedInnerVoidMean f F (words Y η)
          (TameParameters.x0 C Y) (ell Y) (TameParameters.LPrime C Y) r n) := by
    simp only [residueMean,←mul_div_assoc,←sum_div,mul_sum]
    rw [sum_comm]
  simp_rw [hswap]
  rw [class_mean_eq_assembly]
  simp only [innerVoidSampleMean,groupedSampleInnerVoidMean,residueMean,
    sample_eq_sample,total_weight_eq_point_mass,sum_point_mass_mul (Q_pos Y)]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), original
bad-class and deleted-incidence masses restore the full grouped source mean. -/
theorem retainedVoidMeanLeInner (F : Finset ℕ) (f : ℕ→ℕ) (C : ℕ) (Y η : ℝ)
    (K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a) :
    retainedVoidMean F f C Y η ≤ innerVoidSampleMean F f C Y η+
      badClassMass C Y+groupDeletionMass F C Y η := by
  have hpoint (a : Fin (Q Y)) (r : Fin (patternSpan F)) :
      (∑n∈probe Y,sampleWeight Y a n*
        emptyProportion (sourcePath F f C Y η (goodClass C Y) a r n)) ≤ 
      (∑n∈probe Y,sampleWeight Y a n*emptyProportion (fullSourcePath F f C Y η a r n))+
        (if ¬goodClass C Y a then 1 else 0)+deletionSum C Y η a/cellCount F C Y η := by
    calc
      _  ≤  ∑n∈probe Y,sampleWeight Y a n*
        (emptyProportion (fullSourcePath F f C Y η a r n)+
          (if ¬goodClass C Y a then 1 else 0)+deletionSum C Y η a/cellCount F C Y η) :=
        sum_le_sum (fun n _=>mul_le_mul_of_nonneg_left
          (sourceVoidLeFull F f C Y η a r n) (sample_weight_nonneg Y a n))
      _ = _ := by
        simp only [mul_add,sum_add_distrib,←sum_mul,
          TameModel.model_coupling_sample_sum C Y a (K a),one_mul]
  unfold retainedVoidMean
  calc
    _  ≤  ∑a : Fin (Q Y),initialWeight Y a*
      (residueMean F (fun r=>∑n∈probe Y,sampleWeight Y a n*
        emptyProportion (fullSourcePath F f C Y η a r n))+
        (if ¬goodClass C Y a then 1 else 0)+deletionSum C Y η a/cellCount F C Y η) := by
      apply sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y a)
      simpa only [residueMeanAdd,residueMeanConst] using residueMeanMono F (hpoint a)
    _ = _ := by
      simp only [mul_add,sum_add_distrib]
      rw [fullSourceMeanEqInner]
      simp only [TameModel.badClassMass,groupDeletionMass,←mul_div_assoc,←sum_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the full
finite grouped restoration uses the actual source law and only the original
common exceptions and deleted-incidence cost. -/
theorem fieldVoidLeInner (F : Finset ℕ) {f : ℕ→ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ) (K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a)
    (hdQ : ∀d∈words Y η,d∣Q Y) (hdP : ∀d∈words Y η,d ≤ P Y)
    (hcover : ∀d∈words Y η,∀p : ℕ,p.Prime→p ≤ P Y→p∣Q Y/d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (field F f C Y η (goodClass C Y) K).empty ≤ innerVoidSampleMean F f C Y η+
      4/lambda Y^4+restCapMass C Y+squareMass C Y+badClassMass C Y+
        groupDeletionMass F C Y η := by
  have hm := fieldVoidLeRetained F hf C Y η K hdQ hdP hcover hPU
  have hs := retainedVoidMeanLeInner F f C Y η K
  linarith

end LambertDigits.Additive.GroupedTame
