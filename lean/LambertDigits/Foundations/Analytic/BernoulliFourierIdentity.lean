import LambertDigits.Foundations.Analytic.BernoulliCharacteristic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Field

noncomputable section
open Finset MeasureTheory LambertDigits.Digits.Foundation.Resonant
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

/-- Paper: zero:local, expansion of the actual finite
characteristic function in the original Bernoulli subset weights.
-/
theorem bernoulliCharacteristicExpansion (q : ℕ → ℝ) (P : Finset ℕ) (θ : ℝ) :
    bernoulliCharacteristic q P θ =
      ∑d∈P.powerset,(bernoulliLawWeight q P d:ℂ)*
        Complex.exp ((θ:ℂ)*(d.card:ℂ)*Complex.I) := by
  unfold bernoulliCharacteristic
  have hform :
      (∏p∈P,(((1-q p:ℝ):ℂ)+(q p:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))) =
      ∏p∈P,((q p:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)+((1-q p:ℝ):ℂ)) := by
    apply prod_congr rfl
    intro p hp
    ring
  rw [hform,Finset.prod_add]
  apply sum_congr rfl
  intro d hd
  have he : (Complex.exp ((θ:ℂ)*Complex.I))^d.card =
      Complex.exp ((θ:ℂ)*(d.card:ℂ)*Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [prod_mul_distrib]
  simp only [prod_const,he,bernoulliLawWeight,Complex.ofReal_mul,Complex.ofReal_prod]
  ring

/-- Paper: zero:local, exact integer Fourier
orthogonality with the printed interval and its 2*pi normalization.
-/
theorem integerPhaseIntegral (k : ℤ) :
    (∫θ in -Real.pi..Real.pi,Complex.exp ((θ:ℂ)*(k:ℂ)*Complex.I)) =
      if k=0 then (2*Real.pi:ℝ) else 0 := by
  by_cases hk : k=0
  · subst k
    simp
    <;> ring
  rw [if_neg hk]
  let c : ℂ := (k:ℂ)*Complex.I
  have hc : c≠0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  have hf (θ:ℝ) : Complex.exp ((θ:ℂ)*(k:ℂ)*Complex.I) =
      Complex.exp (c*(θ:ℂ)) := by dsimp only [c]; congr 1; ring
  simp_rw [hf]
  rw [integral_exp_mul_complex hc]
  have hp : Complex.exp (c*(2*Real.pi:ℝ))=1 := by
    convert Complex.exp_int_mul_two_pi_mul_I k using 1 <;> dsimp only [c] <;> push_cast <;> ring
  have he : c*(Real.pi:ℂ)=c*((-Real.pi:ℝ):ℂ)+c*((2*Real.pi:ℝ):ℂ) := by
    push_cast
    ring
  rw [he,Complex.exp_add,hp,mul_one,sub_self,zero_div]
  simp

/-- Paper: zero:local, exact Fourier inversion for
the original cardinality atom of the finite independent Bernoulli law.
-/
theorem bernoulliAtomFourierIntegral (q : ℕ → ℝ) (P : Finset ℕ) (k : ℕ) :
    (bernoulliLawAtom q P k:ℂ) =
      (∫θ in -Real.pi..Real.pi,
        bernoulliCharacteristic q P θ * Complex.exp (-(θ:ℂ)*(k:ℂ)*Complex.I)) /
        ((2*Real.pi:ℝ):ℂ) := by
  have he (θ:ℝ) :
      bernoulliCharacteristic q P θ * Complex.exp (-(θ:ℂ)*(k:ℂ)*Complex.I) =
      ∑d∈P.powerset,(bernoulliLawWeight q P d:ℂ)*
        Complex.exp ((θ:ℂ)*(((d.card:ℤ)-(k:ℤ):ℤ):ℂ)*Complex.I) := by
    rw [bernoulliCharacteristicExpansion,sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul,integerPhaseIntegral]
    rw [sum_div]
    unfold bernoulliLawAtom
    rw [Complex.ofReal_sum]
    simp only [sum_filter]
    apply sum_congr rfl
    intro d hd
    have hdk : (d.card:ℤ)-(k:ℤ)=0 ↔ d.card=k := by omega
    by_cases h : d.card=k
    · simp [h,hdk,Real.pi_ne_zero]
    · simp [h,hdk]
  · intro d hd
    exact (by fun_prop : Continuous (fun θ:ℝ => (bernoulliLawWeight q P d:ℂ)*
      Complex.exp ((θ:ℂ)*(((d.card:ℤ)-(k:ℤ):ℤ):ℂ)*Complex.I))).intervalIntegrable _ _

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.bernoulliCharacteristicExpansion
#print axioms LambertDigits.Foundations.Analytic.integerPhaseIntegral
#print axioms LambertDigits.Foundations.Analytic.bernoulliAtomFourierIntegral
