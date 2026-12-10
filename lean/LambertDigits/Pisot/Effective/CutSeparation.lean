import LambertDigits.Pisot.Effective.CodeBounds
import LambertDigits.Pisot.Effective.CutLifts
import LambertDigits.Pisot.Effective.Norm

/-! # A lower bound on distances between consecutive Parry cuts -/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Rates.Pisot
namespace LambertDigits.Pisot.Rates.Effective

variable {β : ℝ} (hβ : IsPisot β)
local notation "n" => minimalPolynomialCode β

include hβ in
private theorem field_degree : Module.finrank ℚ (PisotField β) ≤ D n := by
  calc
    _ = (minpoly ℚ β).natDegree := IntermediateField.adjoin.finrank hβ.2.1.tower_top
    _ = pisotDegree β := (pisotDegree_eq_rat_minpoly hβ.2.1).symm
    _ ≤ R n := degree_le β
    _ ≤ D n := by
      rw [D, sq]
      exact Nat.le_mul_of_pos_right _ (R_pos n)

/-- Apply the norm to the difference after multiplying the cuts by the base. -/
theorem cut_separation
    (hgap : ∀ z : ℂ, Polynomial.aeval z (minpoly ℤ β) = 0 →
      z ≠ (β : ℂ) → 1 / (J n : ℝ) ≤ 1 - ‖z‖)
    {x y : ℝ} (hx : x ∈ (pisotPartition hβ).cuts)
    (hy : y ∈ (pisotPartition hβ).cuts) (hxy : y < x) :
    1 / (L n : ℝ) ≤ x - y := by
  let _ : NumberField (PisotField β) := { to_finiteDimensional := pisotField_finiteDimensional hβ }
  let r := (R n : ℝ)
  let j := (J n : ℝ)
  let U := 2 * r * (1 + r * j)
  have hb := zero_lt_one.trans hβ.1
  have hr : β ≤ r := beta_le hβ
  have hr' := hb.trans_le hr
  have hj : 0 < j := Nat.cast_pos.mpr (J_pos n)
  have hU : 1 ≤ U := by
    have h : 1 ≤ r := hβ.1.le.trans hr
    exact (show 1 ≤ 2 * r by linarith).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (mul_pos hr' hj).le))
  obtain ⟨u, hu, iu, su⟩ := cut_lift hβ hr hj hgap hx
  obtain ⟨v, hv, iv, sv⟩ := cut_lift hβ hr hj hgap hy
  have hd : ((u - v : PisotField β) : ℝ) = β * (x - y) := by
    change (PisotField β).val (u - v) = _
    rw [map_sub, mul_sub]
    exact congrArg₂ (· - ·) hu hv
  have hp := mul_pos hb (sub_pos.mpr hxy)
  have hne : u - v ≠ 0 := by
    intro he
    rw [he] at hd
    exact hp.ne' hd.symm
  have bound : ∀ σ : PisotField β →+* ℂ, ‖σ (u - v)‖ ≤ U := by
    intro σ
    rw [map_sub]
    apply (norm_sub_le _ _).trans
    unfold U
    linarith only [su σ, sv σ]
  have h := norm_lower (iu.sub iv) hne (pisotRealEmbedding β).toRingHom
    (field_degree hβ) hU bound
  change 1 / U ^ D n ≤ ‖(((u - v : PisotField β) : ℝ) : ℂ)‖ at h
  rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at h
  have hL : (L n : ℝ) = r * U ^ D n := by
    unfold L
    push_cast
    rfl
  rw [hL]
  calc
    _ = 1 / U ^ D n / r := by ring
    _ ≤ _ := (div_le_iff₀ hr').mpr (h.trans (by
      rw [mul_comm (x-y)]
      exact mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hxy.le)))

end LambertDigits.Pisot.Rates.Effective
