import LambertDigits.Primes.ShortSums.FejerFinite
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp

/-! # Quantitative geometric decay of the finite Fejér kernel -/

noncomputable section
open Complex Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem fourier_chord_lower (θ : UnitAddCircle) :
    4 * ‖θ‖ ≤ ‖fourier 1 θ - 1‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hr0 : (((round x : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    refine ⟨round x, ?_⟩
    simp
  have hrep : ((x - (round x : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [AddCircle.coe_sub, hr0, sub_zero]
  let a : ℝ := x - (round x : ℝ)
  have ha : |a| ≤ 1 / 2 := abs_sub_round x
  have harg : |Real.pi * a| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  have hcoef : 2 / Real.pi * (Real.pi * |a|) = 2 * |a| := by field_simp
  rw [hcoef] at hsin
  have hnorm : ‖fourier 1 (a : UnitAddCircle) - 1‖ = 2 * |Real.sin (Real.pi * a)| := by
    rw [fourier_coe_apply]
    have heq : (2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (a : ℂ) / (1 : ℝ)) =
        Complex.I * ((2 * Real.pi * a : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    have hang : (2 * Real.pi * a) / 2 = Real.pi * a := by ring
    rw [hang, abs_mul]
    norm_num
  rw [UnitAddCircle.norm_eq, ← hrep]
  change 4 * |a| ≤ ‖fourier 1 (a : UnitAddCircle) - 1‖
  rw [hnorm]
  linarith

theorem fourier_nat_pow (n : ℕ) (θ : UnitAddCircle) :
    fourier (n : ℤ) θ = (fourier 1 θ) ^ n := by
  induction n with
  | zero => simp [fourier_zero]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, fourier_add, ih, pow_succ]

theorem norm_fourier_sum_le_inv (L : ℕ) (θ : UnitAddCircle) (hθ : 0 < ‖θ‖) :
    ‖∑ a : Fin L, fourier (a.val : ℤ) θ‖ ≤ 1 / (2 * ‖θ‖) := by
  let z : ℂ := fourier 1 θ
  let S : ℂ := ∑ a : Fin L, fourier (a.val : ℤ) θ
  have hz : ‖z‖ = 1 := by
    rw [show z = fourier 1 θ by rfl, fourier_apply]
    exact Circle.norm_coe _
  have hS : S = ∑ n ∈ Finset.range L, z ^ n := by
    change (∑ a : Fin L, fourier (a.val : ℤ) θ) = _
    simp_rw [fourier_nat_pow]
    exact Fin.sum_univ_eq_sum_range (fun n => z ^ n) L
  have hgeo : S * (z - 1) = z ^ L - 1 := by
    rw [hS]
    exact geom_sum_mul z L
  have hbound : ‖S‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeo]
    calc
      ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hz]
  have hchord : 4 * ‖θ‖ ≤ ‖z - 1‖ := fourier_chord_lower θ
  have hprod := mul_le_mul_of_nonneg_left hchord (norm_nonneg S)
  apply (le_div_iff₀ (by positivity : 0 < 2 * ‖θ‖)).mpr
  change ‖S‖ * (2 * ‖θ‖) ≤ 1
  nlinarith

/-- Geometric Fejér decay with the explicit constant 1/4. -/
theorem fejer_kernel_le_inv_sq {L : ℕ} (hL : 1 ≤ L)
    (θ : UnitAddCircle) (hθ : 0 < ‖θ‖) :
    fejerKernel L θ ≤ 1 / (4 * (L : ℝ) * ‖θ‖ ^ (2 : ℕ)) := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hs := norm_fourier_sum_le_inv L θ hθ
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
  unfold fejerKernel
  calc
    _ ≤ (1 / (2 * ‖θ‖)) ^ (2 : ℕ) / (L : ℝ) :=
      div_le_div_of_nonneg_right hsq hL₀.le
    _ = 1 / (4 * (L : ℝ) * ‖θ‖ ^ (2 : ℕ)) := by
      field_simp
      ring

#print axioms fourier_chord_lower
#print axioms norm_fourier_sum_le_inv
#print axioms fejer_kernel_le_inv_sq

end LambertDigits.Primes.ShortSums
