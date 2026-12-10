import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointSources

/-! # Joint U-marks and heights under the original source decomposition -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def readLists (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (ys : Fin (k C Y) → ℕ) (i : Fin (k C Y)) :
    Finset (Fin (cellCount r C Y η*((c^r)^R))) :=
  marksListLift (PartiallyActiveUField.residueLabel d r C R Y η s i)
    ((sourceList d r C Y η good s i (ys i)).filter
      (PartiallyActiveUField.keepSupport d r C Y η s i))

def coupledPath (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × Fin (d.factors.maxMultiplier + 1) → ℕ)) :=
  readLists d r C R Y η good s (DataSourceModel.readPath d
    (fun i=>read C Y η good s i.val) nz)

def empiricalPath (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) :=
  readLists d r C R Y η good s (DataSourceModel.arithmeticReadPath d C Y
    (fun i=>read C Y η good s i.val) n)

def keptPath (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) :
    Finset (Fin (cellCount r C Y η*((c^r)^R))) :=
  if retained Y good s i.val then fullPath d r C R Y η s n i else ∅

theorem empiricalPath_eq_keptPath (r C R : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n%Q Y=s.val)
    (hdQ : ∀ a∈words Y η,a∣Q Y) (hPU : (P Y:ℝ)≤windowUpper Y)
    (hS : ∀ p∈d.factors.S₀,p≤P Y)
    (hrest : ¬remainderCapping C Y n) (hsquare : ¬squareError C Y n) :
    empiricalPath d r C R Y η (goodClass C Y) s n =
      keptPath d r C R Y η (goodClass C Y) s n := by
  funext i
  have hrst : ((n+i.val).primeFactors.filter (fun p:ℕ=>windowUpper Y<(p:ℝ))).card≤w Y := by
    by_contra h
    exact hrest ⟨i.val,mem_range.mpr i.isLt,Nat.lt_of_not_ge h⟩
  have hsq : ∀ p:ℕ,p.Prime→P Y<p→¬p^2∣n+i.val := by
    intro p hp hpP hp2
    exact hsquare ⟨i.val,mem_range.mpr i.isLt,p,hp,hpP,hp2⟩
  have hbase := empiricalList_eq_arithmetic_good d r C Y η s n i hn hdQ hPU hrst hsq hS
  change marksListLift _ ((sourceList d r C Y η (goodClass C Y) s i _).filter _) = _
  rw [hbase]
  by_cases hk : retained Y (goodClass C Y) s i.val
  · have hb : arithmeticList d r C Y η (goodClass C Y) s n i =
        PartiallyActiveWindowTransfer.fullHeightPath d r C Y η s n i := by
      simp only [arithmeticList,PartiallyActiveWindowTransfer.fullHeightPath,PureLists.list,
        LambertDigits.Certificates.PureDirectLists.list,LambertDigits.Certificates.PureDirectLists.rawList,if_pos hk,if_true]
    rw [hb,keptPath,if_pos hk]
    ext v
    obtain ⟨⟨b,γ⟩,rfl⟩ := finProdFinEquiv.surjective v
    simp only [fullPath,PairTransfer.mem_marked_cell,mem_filter]
    by_cases hm : b∈PartiallyActiveWindowTransfer.fullHeightPath d r C Y η s n i
    · obtain ⟨j,hj0,hj1,hji,_⟩ :=
        (PartiallyActiveWindowTransfer.fullHeightPath_mem_iff d r C Y η s n hn hdQ i b).mp hm
      have ha : (PartiallyActiveField.physicalCell r C Y η b).1∈words Y η :=
        (mem_product.mp ((cellsEncoding (words Y η) (r*LambertDigits.Additive.Model.TameParameters.x0 C Y)
          (r*ell Y)).symm b).property).1
      have hu := (source_landing_marks d C Y η (goodClass C Y) s n i
        (PartiallyActiveField.physicalCell r C Y η b).1 j hn ha hj0 hj1 hji hk (hdQ _ ha)
        hPU hrst (nonsaturation_on_source C Y s n i.val hn hk.1 (mem_range.mpr i.isLt)) hsq hS).2
      have hu' : actualUnit d r C Y η n i b = PartiallyActiveUField.sourceUnit d r C Y η s i b := hu
      have hl : actualLabel d r C R Y η n i b = PartiallyActiveUField.residueLabel d r C R Y η s i b := by
        apply Fin.ext
        change (actualUnit d r C Y η n i b%((c^r)^R:ℕ)).toNat =
          (PartiallyActiveUField.sourceUnit d r C Y η s i b%((c^r)^R:ℕ)).toNat
        rw [hu']
      simp only [hm,true_and,hl,hu',PartiallyActiveUField.keepSupport]
    · simp only [hm,false_and]
  · simp only [arithmeticList,PureLists.list,LambertDigits.Certificates.PureDirectLists.list,
      LambertDigits.Certificates.PureDirectLists.rawList,if_neg hk,encode_list_empty,filter_empty,
      marks_list_lift_empty,keptPath]

theorem fullPath_card_le (r C R : ℕ) (Y η : ℝ) (s:Fin (Q Y)) (n:ℕ) (i:Fin (k C Y)) :
    (fullPath d r C R Y η s n i).card ≤
      (shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val).card := by
  unfold fullPath
  rw [card_marks_list_lift]
  apply (card_filter_le _ _).trans
  have hh := PartiallyActiveWindowTransfer.fullPath_card_le d r C Y η
    (fun _ _ _=> (0:Fin 1)) s n i
  simpa only [PartiallyActiveWindowTransfer.fullPath,card_marks_list_lift] using hh

theorem fullPath_difference_le (r C R : ℕ) (Y η : ℝ) (good:Fin (Q Y)→Prop)
    (s:Fin (Q Y)) (n:ℕ) (i:Fin (k C Y)) :
    (fullPath d r C R Y η s n i \ keptPath d r C R Y η good s n i).card ≤
      if retained Y good s i.val then 0 else
        (shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val).card := by
  unfold keptPath
  split_ifs
  · simp
  · simpa only [sdiff_empty] using fullPath_card_le d r C R Y η s n i

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
