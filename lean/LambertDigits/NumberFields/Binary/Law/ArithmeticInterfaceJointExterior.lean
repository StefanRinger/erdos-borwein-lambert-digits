import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointFullSources
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowExterior

/-! # Exterior sources of the joint U-window filtered by support

The bad physical cells are the preimage of the integer exterior heights
already controlled. The original exterior majorant therefore still applies
even with zero local factors, without a new support assumption.
-/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem physical_outside_projects (r : ℕ) (hr : 0 < r) {m len z q : ℕ}
    (hz : 0 < z) (hq : 0 < q) (hU : d.unitMark q ≠ 0)
    (hout : q ∉ Ioc m (m+len)) (hh : physicalHeight d r q = (r : ℤ)*m+z) :
    PartiallyActiveEmptyField.outerHit d r m len (coverIndex r z) := by
  have hm : m < q := by
    have hE : (0 : ℤ) ≤ d.exponent q := by positivity
    have hrI : (0 : ℤ) < r := by exact_mod_cast hr
    have hzI : (0 : ℤ) < z := by exact_mod_cast hz
    unfold physicalHeight at hh
    by_contra hbad
    have hqm : (q : ℤ) ≤ m := by exact_mod_cast Nat.le_of_not_gt hbad
    have hmul := mul_le_mul_of_nonneg_left hqm hrI.le
    linarith
  have hland : z + d.exponent (m+(q-m)) = r*(q-m) := by
    rw [Nat.add_sub_of_le hm.le]
    unfold physicalHeight at hh
    have hc : (z : ℤ)+d.exponent q = (r : ℤ)*(q-m : ℕ) := by
      rw [Nat.cast_sub hm.le]
      nlinarith
    exact_mod_cast hc
  refine ⟨q,hq,hout,hU,?_⟩
  simpa only [Nat.add_sub_of_le hm.le] using d.height_of_physical_landing hr hland

def outsideCells (r C : ℕ) (Y η : ℝ) (n : ℕ) : Finset (Fin (cellCount r C Y η)) :=
  univ.filter fun b => PartiallyActiveEmptyField.outerHit d r
    (coverIndex (physicalCell r C Y η b).1 n) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
    (coverIndex r (physicalCell r C Y η b).2)

theorem outsideCells_ratio_le (r C : ℕ) (hr : 0 < r) (Y η : ℝ) (n : ℕ) :
    ((outsideCells d r C Y η n).card : ℝ) / cellCount r C Y η ≤
      PartiallyActiveEmptyField.outerCellTest d r C Y η n := by
  have hc : ((outsideCells d r C Y η n).card : ℝ) =
      ∑ a ∈ words Y η, ∑ z ∈ Ioc (r*LambertDigits.Additive.Model.TameParameters.x0 C Y) (r*ell Y),
        if PartiallyActiveEmptyField.outerHit d r (coverIndex a n)
          (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (coverIndex r z) then (1 : ℝ) else 0 := by
    simp only [outsideCells,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact PartiallyActiveClassField.sum_physicalCell r C Y η
      (fun az => if PartiallyActiveEmptyField.outerHit d r (coverIndex az.1 n)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (coverIndex r az.2) then (1 : ℝ) else 0)
  have hb : ((outsideCells d r C Y η n).card : ℝ) ≤
      r * ∑ az ∈ cells (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y),
        if PartiallyActiveEmptyField.outerHit d r (coverIndex az.1 n)
          (LambertDigits.Additive.Model.TameParameters.LPrime C Y) az.2 then (1 : ℝ) else 0 := by
    rw [hc,cells,sum_product,mul_sum]
    apply sum_le_sum
    intro a ha
    let B := PartiallyActiveEmptyField.outerHit d r (coverIndex a n) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
    have hh := PartiallyActiveWindowTransfer.projected_count_le
      (x₀ := LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell := ell Y) hr
      (fun z => B (coverIndex r z)) B (fun _ _ h => h)
    simpa only [B,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_mul]
      using (Nat.cast_le (α := ℝ)).mpr hh
  apply (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)).trans_eq
  rw [PartiallyActiveClassField.physical_cellCount,Nat.cast_mul,
    mul_div_mul_left _ _ (by exact_mod_cast hr.ne' : (r : ℝ) ≠ 0)]
  rfl

theorem fullPath_eq_outside_complement (r C R : ℕ) (hr : 0 < r) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n%Q Y=s.val)
    (hdQ : ∀ a∈words Y η,a∣Q Y)
    (v : Fin (cellCount r C Y η*((c^r)^R)))
    (hv : marksCellProjection v ∉ outsideCells d r C Y η n) :
    ReadField.hits (fullPath d r C R Y η s n) v = fullCellCount d r C R Y η n v := by
  obtain ⟨⟨b,γ⟩,rfl⟩ := finProdFinEquiv.surjective v
  simp only [marksCellProjection, Equiv.symm_apply_apply] at hv
  apply full_path_hits_eq_full_cell_count d r C R Y η s n hn hdQ b γ
  intro q hq hU hh
  by_contra hout
  apply hv
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have hz : 0 < (physicalCell r C Y η b).2 := by
    have hb := (mem_product.mp ((cellsEncoding (words Y η)
      (r*LambertDigits.Additive.Model.TameParameters.x0 C Y) (r*ell Y)).symm b).property).2
    exact lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hb).1
  exact physical_outside_projects d r hr hz hq hU hout hh

def outsideWindowError (r C R : ℕ) (Y η : ℝ) (W : ℕ)
    (Psi : (Fin (W*((c^r)^R))→ℕ)→ℂ) (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ v∈PartiallyActiveWindow.windows r C ((c^r)^R) W Y η,
    ‖Psi (fun j=>ReadField.hits (fullPath d r C R Y η s n) (v j))-
      Psi (fun j=>fullCellCount d r C R Y η n (v j))‖) /
    (PartiallyActiveWindow.windows r C ((c^r)^R) W Y η).card

theorem outsideWindowError_le (r C R : ℕ) (hr : 0 < r) (Y η : ℝ)
    (W : ℕ) (hW : 0 < W) (hJ : 0 < cellCount r C Y η)
    (hwide : 2*W≤r*ell Y-r*LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (Psi : (Fin (W*((c^r)^R))→ℕ)→ℂ) (hPsi : ∀v,‖Psi v‖≤1)
    (s : Fin (Q Y)) (n : ℕ) (hn : n%Q Y=s.val) (hdQ : ∀a∈words Y η,a∣Q Y) :
    outsideWindowError d r C R Y η W Psi s n ≤
      4*W*((outsideCells d r C Y η n).card : ℝ)/cellCount r C Y η := by
  let V := windowFamily (words Y η) (r*LambertDigits.Additive.Model.TameParameters.x0 C Y) (r*ell Y) W
  have hd : (1/2 : ℝ)*cellCount r C Y η≤(V.card : ℝ) :=
    window_family_density _ _ _ _ hW hwide
  have hJr : (0 : ℝ)<cellCount r C Y η := by exact_mod_cast hJ
  have hV : (0 : ℝ)<V.card := lt_of_lt_of_le (by positivity) hd
  have hb : outsideWindowError d r C R Y η W Psi s n ≤
      2*W*((outsideCells d r C Y η n).card : ℝ)/V.card := by
    unfold outsideWindowError PartiallyActiveWindow.windows
    erw [sum_marked_window_family _ _ _ _ _ (PartiallyActiveUField.modulus_pos d r R),
      card_marked_window_family _ _ _ _ _ (PartiallyActiveUField.modulus_pos d r R)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [mul_one] using marks_window_norm_differences_le V (outsideCells d r C Y η n) W
      (fun v _=>window_family_overlap _ _ _ _ hW v)
      (ReadField.hits (fullPath d r C R Y η s n)) (fullCellCount d r C R Y η n)
      Psi 1 (by norm_num) hPsi (fun v hv=>fullPath_eq_outside_complement d r C R hr Y η s n hn hdQ v hv)
  apply hb.trans
  apply (div_le_div_iff₀ hV hJr).mpr
  nlinarith [mul_le_mul_of_nonneg_left hd
    (by positivity : 0≤4*(W:ℝ)*(outsideCells d r C Y η n).card)]

def outsideMean (r C R : ℕ) (Y η : ℝ) (W : ℕ)
    (Psi : (Fin (W*((c^r)^R))→ℕ)→ℂ) : ℝ :=
  PartiallyActiveEmptyField.sampleMean Y (outsideWindowError d r C R Y η W Psi)

theorem outsideMean_le (r C R : ℕ) (hr : 0 < r) (Y η : ℝ)
    (W : ℕ) (hW : 0 < W) (hJ : 0 < cellCount r C Y η)
    (hwide : 2*W≤r*ell Y-r*LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (Psi : (Fin (W*((c^r)^R))→ℕ)→ℂ) (hPsi : ∀v,‖Psi v‖≤1)
    (hdQ : ∀a∈words Y η,a∣Q Y) :
    outsideMean d r C R Y η W Psi ≤4*W*PartiallyActiveEmptyField.outerMean d r C Y η := by
  have hh := PartiallyActiveEmptyField.sampleMean_mono Y (fun s n hn=>
    (outsideWindowError_le d r C R hr Y η W hW hJ hwide Psi hPsi s n
      (mem_filter.mp hn).2 hdQ).trans
      (show 4*(W:ℝ)*(outsideCells d r C Y η n).card/cellCount r C Y η≤
        4*W*PartiallyActiveEmptyField.outerCellTest d r C Y η n by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (outsideCells_ratio_le d r C hr Y η n) (by positivity)))
  apply hh.trans_eq
  rw [PartiallyActiveEmptyField.sampleMean_source]
  unfold PartiallyActiveEmptyField.outerMean
  rw [mul_sum]
  exact sum_congr rfl (fun n _=>by ring)

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
