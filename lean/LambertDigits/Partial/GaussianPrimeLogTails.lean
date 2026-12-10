import LambertDigits.Partial.GaussianUnitLocalBounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The literal logarithmic prime-product tail in Equation

A rational telescoping comparison proves the fourth-power tail bound;
no numerical integration or unproved product convergence is used.
-/
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

private theorem inverseFourthStep {x : ℝ} (hx : 0 < x) :
    1/(x+1)^4 ≤ (1/x^3-1/(x+1)^3)/3 := by
  have hy : 0 < x+1 := by linarith
  have ha : 1/(x+1) ≤ (3*x^2+3*x+1)/(3*x^3) := by
    apply (div_le_div_iff₀ hy (by positivity : 0 < 3*x^3)).mpr
    nlinarith [sq_nonneg x]
  calc
    1/(x+1)^4 = (1/(x+1))*(1/(x+1)^3) := by
      field_simp <;> ring
    _ ≤ ((3*x^2+3*x+1)/(3*x^3))*(1/(x+1)^3) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (1/x^3-1/(x+1)^3)/3 := by
      field_simp <;> ring

private theorem fourthTailPartial (P : ℕ) (hP : 0 < P) (N : ℕ) :
    (∑ k ∈ range N, 1/((P:ℝ)+(k:ℝ)+1)^4) ≤
      (1/(P:ℝ)^3-1/((P:ℝ)+(N:ℝ))^3)/3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hpR : (0 : ℝ) < P := by exact_mod_cast hP
    have hh := inverseFourthStep (x := (P:ℝ)+(N:ℝ)) (by positivity)
    simp only [← add_assoc] at *
    linarith

private theorem fourthTailPartialBound (P : ℕ) (hP : 0 < P) (N : ℕ) :
    (∑ k ∈ range N, 1/((P:ℝ)+(k:ℝ)+1)^4) ≤ 1/(3*(P:ℝ)^3) := by
  have h := fourthTailPartial P hP N
  have hn : (0:ℝ) ≤ 1/((P:ℝ)+(N:ℝ))^3 := by positivity
  calc
    _ ≤ (1/(P:ℝ)^3-1/((P:ℝ)+(N:ℝ))^3)/3 := h
    _ ≤ (1/(P:ℝ)^3)/3 := by linarith
    _ = _ := by ring

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact positive
fourth-power tail is summable, without any prime-density input.
-/
theorem gaussianFourthTailSummable (P : ℕ) (hP : 0 < P) :
    Summable (fun k : ℕ => 1/((P:ℝ)+(k:ℝ)+1)^4) :=
  summable_of_sum_range_le (fun k => by positivity) (fourthTailPartialBound P hP)

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the sharp rational
integral-sized tail bound follows from a telescoping inequality.
-/
theorem gaussianFourthTailBound (P : ℕ) (hP : 0 < P) :
    (∑' k : ℕ, 1/((P:ℝ)+(k:ℝ)+1)^4) ≤ 1/(3*(P:ℝ)^3) :=
  Real.tsum_le_of_sum_range_le (fun k => by positivity) (fourthTailPartialBound P hP)

/-- Paper: eq:gaussian-unit-mass (Equation G.6), precisely the inert
prime indices above the unchanged natural cutoff.
-/
def GaussianInertTail (P : ℕ) := {p : ℕ // p.Prime ∧ p % 4 = 3 ∧ P < p}

private theorem inertTailInjection (P : ℕ) :
    Function.Injective (fun p : GaussianInertTail P => p.val-P-1) := by
  intro p q hpq
  change p.val-P-1 = q.val-P-1 at hpq
  apply Subtype.ext
  have hp := p.property.2.2
  have hq := q.property.2.2
  omega

private theorem inertTailTermBound (P : ℕ) (p : GaussianInertTail P) :
    Real.log (gaussianUnitLocalSeries p.val 2) ≤
      2 * (1/((P:ℝ)+((p.val-P-1:ℕ):ℝ)+1)^4) := by
  have he : P+(p.val-P-1)+1 = p.val := by have hp := p.property.2.2; omega
  have heR : (P:ℝ)+((p.val-P-1:ℕ):ℝ)+1 = (p.val:ℝ) := by exact_mod_cast he
  rw [heR]
  simpa only [mul_one_div] using (gaussianUnitOddLogBound p.property.1.two_le).2

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the logarithmic
inert prime tail is an actual convergent series.
-/
theorem gaussianInertLogTailSummable (P : ℕ) (hP : 0 < P) :
    Summable (fun p : GaussianInertTail P => Real.log (gaussianUnitLocalSeries p.val 2)) := by
  have hg := (gaussianFourthTailSummable P hP).mul_left 2
  apply Summable.of_nonneg_of_le
    (fun p => (gaussianUnitOddLogBound p.property.1.two_le).1)
    (inertTailTermBound P)
  exact hg.comp_injective (inertTailInjection P)

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the literal
logarithmic product-tail constant is 2/(3P^3).
-/
theorem gaussianInertLogTailBound (P : ℕ) (hP : 0 < P) :
    (∑' p : GaussianInertTail P, Real.log (gaussianUnitLocalSeries p.val 2)) ≤
      2/(3*(P:ℝ)^3) := by
  have hf := gaussianInertLogTailSummable P hP
  have hg := (gaussianFourthTailSummable P hP).mul_left 2
  have hcomp := hf.tsum_le_tsum_of_inj (fun p : GaussianInertTail P => p.val-P-1)
    (inertTailInjection P) (fun k _ => by positivity) (inertTailTermBound P) hg
  apply hcomp.trans
  rw [tsum_mul_left]
  have hh := mul_le_mul_of_nonneg_left (gaussianFourthTailBound P hP) (by norm_num : (0:ℝ)≤2)
  simpa only [mul_one_div] using hh

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianFourthTailSummable
#print axioms LambertDigits.Partial.gaussianFourthTailBound
#print axioms LambertDigits.Partial.gaussianInertLogTailSummable
#print axioms LambertDigits.Partial.gaussianInertLogTailBound
