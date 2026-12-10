import LambertDigits.Additive.ResidueMassOne

/-! # The two explicit constants of the coloured nonvalue theorem -/
noncomputable section
open Finset Real LambertDigits.Additive.Model
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact
mean of the phase void probabilities. -/
def phaseVoidConstant (w : ℕ → ℕ) (g : ℕ) : ℝ :=
  (∑ b : Fin g, Real.exp (-(g : ℝ)*shiftResidueDensity w g b)) / g

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact
ordered-collision constant. -/
def phaseCollisionConstant (w : ℕ → ℕ) (g : ℕ) : ℝ :=
  (g : ℝ) * ∑ b : Fin g, (shiftResidueDensity w g b)^2

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
elementary exponential supporting-line bound at the mean rate one. -/
theorem phaseMeanExpLower {g : ℕ} (hg : 0 < g) (mass : Fin g → ℝ)
    (hmass : ∑ b : Fin g, mass b = 1) :
    Real.exp (-1) ≤ (∑ b : Fin g, Real.exp (-(g : ℝ)*mass b)) / g := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hpoint (b : Fin g) :
      Real.exp (-1) * (2-(g : ℝ)*mass b) ≤ Real.exp (-(g : ℝ)*mass b) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1-(g : ℝ)*mass b))
      (Real.exp_pos (-1)).le
    rw [←Real.exp_add] at h
    convert h using 1 <;> congr 1 <;> ring
  have hs := sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin g))) => hpoint b)
  have he : (∑ b : Fin g, Real.exp (-1)*(2-(g : ℝ)*mass b)) =
      (g : ℝ)*Real.exp (-1) := by
    rw [←mul_sum,sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,hmass]
    ring
  rw [he] at hs
  apply (le_div_iff₀ hgR).mpr
  simpa only [mul_comm] using hs

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
finite quadratic supporting-line bound at the mean phase mass. -/
theorem phaseMeanSquareLower {g : ℕ} (hg : 0 < g) (mass : Fin g → ℝ)
    (hmass : ∑ b : Fin g, mass b = 1) :
    1 ≤ (g : ℝ)*∑ b : Fin g, (mass b)^2 := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hpoint (b : Fin g) : 2*mass b/(g : ℝ)-(1/(g : ℝ))^2 ≤ (mass b)^2 := by
    have h := sq_nonneg (mass b-(g : ℝ)⁻¹)
    simp only [div_eq_mul_inv,one_mul]
    nlinarith
  have hs := sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin g))) => hpoint b)
  have he : (∑ b : Fin g, (2*mass b/(g : ℝ)-(1/(g : ℝ))^2)) = 1/(g : ℝ) := by
    rw [sum_sub_distrib,←sum_div,←mul_sum,hmass]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    <;> ring
  rw [he] at hs
  have h := mul_le_mul_of_nonneg_left hs hgR.le
  simpa only [mul_one_div_cancel hgR.ne'] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
phase void constant is at least e^{-1}. -/
theorem phaseVoidConstantLower {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g)) :
    Real.exp (-1) ≤ phaseVoidConstant w g := by
  apply phaseMeanExpLower hg
  rw [Fin.sum_univ_eq_sum_range]
  exact shiftResidueDensitiesSumOne hw hg hs

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
ordered-collision constant is at least one. -/
theorem phaseCollisionConstantLower {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g)) :
    1 ≤ phaseCollisionConstant w g := by
  apply phaseMeanSquareLower hg
  rw [Fin.sum_univ_eq_sum_range]
  exact shiftResidueDensitiesSumOne hw hg hs

end LambertDigits.Additive
#print axioms LambertDigits.Additive.phaseVoidConstantLower
#print axioms LambertDigits.Additive.phaseCollisionConstantLower
