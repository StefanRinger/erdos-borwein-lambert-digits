import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact cancellation of the Gamma pole in the Mellin kernel

The quotient `(Y₁^z-Y₀^z)/z` is represented as `dslope` of the entire
power difference. Multiplied by `Γ(z+1)`, it is holomorphic on
`Re z > -1`, including `z=0`.
-/

noncomputable section
open Complex Set
open scoped Topology

namespace LambertDigits.PrimeInputs

def powerDifference (Y₀ Y₁ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((Real.log Y₁ : ℂ) * z) - Complex.exp ((Real.log Y₀ : ℂ) * z)

def gammaWeightDifference (Y₀ Y₁ : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma (z + 1) * dslope (powerDifference Y₀ Y₁) 0 z

theorem power_difference_eq_cpow {Y₀ Y₁ : ℝ} (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁) (z : ℂ) :
    powerDifference Y₀ Y₁ z = (Y₁ : ℂ) ^ z - (Y₀ : ℂ) ^ z := by
  rw [powerDifference, Complex.cpow_def_of_ne_zero (by exact_mod_cast hY₁.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hY₀.ne'),
    ← Complex.ofReal_log hY₁.le, ← Complex.ofReal_log hY₀.le]

theorem power_difference_zero (Y₀ Y₁ : ℝ) : powerDifference Y₀ Y₁ 0 = 0 := by
  simp [powerDifference]

theorem power_difference_differentiable (Y₀ Y₁ : ℝ) :
    Differentiable ℂ (powerDifference Y₀ Y₁) := by
  unfold powerDifference
  fun_prop

theorem dslope_power_difference_differentiable (Y₀ Y₁ : ℝ) :
    Differentiable ℂ (dslope (powerDifference Y₀ Y₁) 0) := by
  apply differentiableOn_univ.mp
  exact (Complex.differentiableOn_dslope (by simp : (Set.univ : Set ℂ) ∈ 𝓝 0)).mpr
    (power_difference_differentiable Y₀ Y₁).differentiableOn

theorem gamma_weight_difference_eq {Y₀ Y₁ : ℝ} {z : ℂ} (hz : z ≠ 0) :
    gammaWeightDifference Y₀ Y₁ z = Complex.Gamma z * powerDifference Y₀ Y₁ z := by
  rw [gammaWeightDifference, Complex.Gamma_add_one z hz, dslope_of_ne _ hz,
    slope_def_field, power_difference_zero, sub_zero, sub_zero]
  field_simp

theorem gamma_weight_difference_eq_cpow {Y₀ Y₁ : ℝ}
    (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁) {z : ℂ} (hz : z ≠ 0) :
    gammaWeightDifference Y₀ Y₁ z =
      Complex.Gamma z * ((Y₁ : ℂ) ^ z - (Y₀ : ℂ) ^ z) := by
  rw [gamma_weight_difference_eq hz, power_difference_eq_cpow hY₀ hY₁]

theorem gamma_weight_difference_differentiable_at (Y₀ Y₁ : ℝ) {z : ℂ} (hz : -1 < z.re) :
    DifferentiableAt ℂ (gammaWeightDifference Y₀ Y₁) z := by
  have hgamma : DifferentiableAt ℂ Complex.Gamma (z + 1) := by
    apply Complex.differentiableAt_Gamma
    intro m h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact (hgamma.comp z (differentiableAt_id.add_const 1)).mul
    (dslope_power_difference_differentiable Y₀ Y₁ z)

theorem gamma_weight_difference_differentiable_on (Y₀ Y₁ : ℝ) :
    DifferentiableOn ℂ (gammaWeightDifference Y₀ Y₁) {z : ℂ | -1 < z.re} :=
  fun _ hz => (gamma_weight_difference_differentiable_at Y₀ Y₁ hz).differentiableWithinAt

#print axioms gamma_weight_difference_eq_cpow
#print axioms gamma_weight_difference_differentiable_on

end LambertDigits.PrimeInputs
