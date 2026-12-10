import LambertDigits.Pisot.Effective.Bounds
import LambertDigits.Pisot.Rates.ConjugateExtraction
import Mathlib.Analysis.Polynomial.CauchyBound

/-! # Reading a uniform root bound from the minimal-polynomial code -/

open LambertDigits.Pisot.Geometry
open Encodable Polynomial
open scoped NNReal

namespace LambertDigits.Pisot.Rates.Effective

private theorem length_le_encode (l : List ℤ) : l.length ≤ encode l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons z l ih =>
    rw [List.length_cons, encode_list_cons]
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair _ _))

private theorem abs_le_encode {z : ℤ} {l : List ℤ} (hz : z ∈ l) : z.natAbs ≤ encode l := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    rw [encode_list_cons]
    rcases List.mem_cons.mp hz with rfl | hl
    · apply le_trans _ (Nat.le_succ_of_le (Nat.left_le_pair _ _))
      change z.natAbs ≤ Equiv.intEquivNat z
      rw [Equiv.intEquivNat, Equiv.trans_apply, Equiv.natSumNatEquivNat_apply]
      cases z with
      | ofNat n => change n ≤ 2 * n; omega
      | negSucc n => change n+1 ≤ 2 * n + 1; omega
    · exact Nat.le_succ_of_le ((ih hl).trans (Nat.right_le_pair _ _))

theorem degree_le (β : ℝ) : pisotDegree β ≤ R (minimalPolynomialCode β) := by
  have h := length_le_encode ((List.range ((minpoly ℤ β).natDegree + 1)).map
    (fun n => (minpoly ℤ β).coeff n))
  rw [List.length_map, List.length_range] at h
  exact (Nat.le_succ _).trans (h.trans (Nat.le_add_right _ 3))

variable {β : ℝ} {z : ℂ}

/-- Cauchy's bound applies to the same integer coefficients after passage to ℂ. -/
theorem root_le (hβ : IsPisot β) (hz : aeval z (minpoly ℤ β) = 0) :
    ‖z‖ ≤ (R (minimalPolynomialCode β) : ℝ) := by
  let p := (minpoly ℤ β).map (algebraMap ℤ ℂ)
  have hp : p.Monic := (minpoly.monic hβ.2.1).map _
  have hr : p.IsRoot z := by
    rw [IsRoot.def, eval_map]
    exact hz
  have hsup : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
      (minimalPolynomialCode β : ℝ≥0) := by
    apply Finset.sup_le
    intro i hi
    have hdeg : p.natDegree = (minpoly ℤ β).natDegree :=
      (minpoly.monic hβ.2.1).natDegree_map _
    have hlt := Finset.mem_range.mp hi
    rw [hdeg] at hlt
    have hcoeff : ((minpoly ℤ β).coeff i).natAbs ≤ minimalPolynomialCode β :=
      abs_le_encode (List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_lt hlt), rfl⟩)
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, NNReal.coe_natCast, coeff_map]
    change ‖((minpoly ℤ β).coeff i : ℂ)‖ ≤ _
    rw [Complex.norm_intCast, ← Int.cast_abs]
    simpa only [Nat.cast_natAbs] using (Nat.cast_le (α := ℝ)).mpr hcoeff
  have hbound : cauchyBound p ≤ (R (minimalPolynomialCode β) : ℝ≥0) := by
    rw [cauchyBound, hp, nnnorm_one, div_one, R, Nat.cast_add]
    exact add_le_add hsup (by norm_num)
  simpa only [coe_nnnorm, NNReal.coe_natCast] using
    NNReal.coe_le_coe.mpr ((hr.norm_lt_cauchyBound hp.ne_zero).le.trans hbound)

theorem beta_le (hβ : IsPisot β) : β ≤ (R (minimalPolynomialCode β) : ℝ) := by
  have hr : aeval (β : ℂ) (minpoly ℤ β) = 0 := by
    change aeval (Complex.ofRealHom.toIntAlgHom β) (minpoly ℤ β) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hβ.1)]
    using root_le hβ hr

end LambertDigits.Pisot.Rates.Effective
