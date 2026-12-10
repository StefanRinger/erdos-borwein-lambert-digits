import LambertDigits.Additive.ActiveReadDeletion
import LambertDigits.Arithmetic.Model.ClassesExceptions

/-! # The genuine small-source value cap on the original modulus classes -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every prime divisor of the actual saturated modulus lies below its actual cutoff. -/
theorem primeDivisorModulusLeCutoff (w : ℕ → ℕ) (Y : ℝ) {p : ℕ}
    (hp : p.Prime) (hpQ : p ∣ modulus w Y) : p ≤ primeCutoff w Y := by
  rw [modulusEqPaper] at hpQ
  simpa only [← primeCutoffEqPaper] using LambertDigits.Arithmetic.Model.PaperParameter.prime_dvd_Q_le_P (parameterIndex w Y) hp hpQ

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the full gcd factor count is exactly the restricted Omega in the existing finite moment. -/
theorem gcdFactorCountEqOmega (w : ℕ → ℕ) (Y : ℝ) (a t : ℕ) :
    ArithmeticFunction.cardFactors (Nat.gcd (modulus w Y) (a+t)) =
      OmegaIn {p : ℕ | p ≤ primeCutoff w Y} (Nat.gcd (modulus w Y) (a+t)) := by
  rw [← OmegaIn_univ_eq_cardFactors]
  exact OmegaIn_univ_gcd_eq_bounded (fun p hp hpQ => primeDivisorModulusLeCutoff w Y hp hpQ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual common gcd-factor cap exception on the unchanged modulus classes. -/
def smallSourceCapFailure (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) (a : ℕ) : Prop :=
  ∃ t ∈ offsets w C' g Y,
    cap w Y < ArithmeticFunction.cardFactors (Nat.gcd (modulus w Y) (a+t))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal original class mass of the actual common small-source cap exception. -/
def smallSourceCapMass (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) : ℝ :=
  residueAverage (modulus w Y) (fun a => if smallSourceCapFailure w C' g Y a then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual small-source cap exception has nonnegative class mass. -/
theorem smallSourceCapMassNonneg (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) :
    0 ≤ smallSourceCapMass w C' g Y := by
  unfold smallSourceCapMass residueAverage
  exact div_nonneg (sum_nonneg fun a _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the existing gcd-Omega moment bounds the actual original-class exception on all real read offsets. -/
theorem smallSourceCapMassBoundAtScale (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) :
    smallSourceCapMass w C' g Y ≤ (offsets w C' g Y).card * (3/2 : ℝ)^(-(cap w Y : ℝ)) *
      Real.exp ((1/2 : ℝ)*(∑ p ∈ (primeCutoff w Y).primesLE, (p : ℝ)⁻¹)+momentError (3/2)) := by
  have h := residueAverage_capped_union_tail_le {p : ℕ | p ≤ primeCutoff w Y}
    (modulusPos w Y) (z := (3/2 : ℝ)) (by norm_num) (by norm_num)
    (fun p _ h => h) (offsets w C' g Y) (cap w Y : ℝ)
  have he (a : ℕ) : smallSourceCapFailure w C' g Y a ↔
      ∃ t ∈ offsets w C' g Y, (cap w Y : ℝ) <
        (OmegaIn {p : ℕ | p ≤ primeCutoff w Y} (Nat.gcd (modulus w Y) (a+t)) : ℝ) := by
    simp only [smallSourceCapFailure,gcdFactorCountEqOmega,Nat.cast_lt]
  have hfun : (fun a => if smallSourceCapFailure w C' g Y a then (1 : ℝ) else 0) =
      (fun a => if ∃ t ∈ offsets w C' g Y, (cap w Y : ℝ) <
        (OmegaIn {p : ℕ | p ≤ primeCutoff w Y} (Nat.gcd (modulus w Y) (a+t)) : ℝ) then (1 : ℝ) else 0) := by
    funext a
    by_cases ha : smallSourceCapFailure w C' g Y a
    · simp only [if_pos ha,if_pos ((he a).mp ha)]
    · simp only [if_neg ha,if_neg (fun h => ha ((he a).mpr h))]
  rw [smallSourceCapMass,hfun]
  convert h using 1 <;> norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the existing small-prime reciprocal bound applies at the exact active parameter. -/
theorem smallPrimeReciprocalMassBound {w : ℕ → ℕ} {Y : ℝ}
    (hξ : 1 ≤ activeScale w Y) (hν : 1 ≤ logScale w Y) :
    (∑ p ∈ (primeCutoff w Y).primesLE, (p : ℝ)⁻¹) ≤ 14*logScale w Y := by
  simpa only [← primeCutoffEqPaper,parameterIndexNu] using
    LambertDigits.Arithmetic.Model.PaperArray.small_prime_reciprocal_le (parameterIndex w Y)
      (by simpa only [parameterIndexLambda] using hξ)
      (by simpa only [parameterIndexNu] using hν)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true common gcd cap has an explicit vanishing envelope including the full offset count. -/
theorem smallSourceCapMassEventuallyBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop,
      smallSourceCapMass w C' g Y ≤ Real.exp 3 *
        (activeScale w Y^3 * (3/2 : ℝ)^(-(cap w Y : ℝ)) * Real.exp (7*logScale w Y)) := by
  filter_upwards [offsetsCardBound hdiv hC' hg,(activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1] with Y hcard hξ hν
  have hrecip := smallPrimeReciprocalMassBound hξ hν
  have he : Real.exp ((1/2 : ℝ)*(∑ p ∈ (primeCutoff w Y).primesLE, (p : ℝ)⁻¹)+momentError (3/2)) ≤
      Real.exp (7*logScale w Y+3) := by
    apply Real.exp_le_exp.mpr
    norm_num [momentError]
    linarith
  calc
    _ ≤ (offsets w C' g Y).card * (3/2 : ℝ)^(-(cap w Y : ℝ)) *
        Real.exp ((1/2 : ℝ)*(∑ p ∈ (primeCutoff w Y).primesLE, (p : ℝ)⁻¹)+momentError (3/2)) :=
      smallSourceCapMassBoundAtScale w C' g Y
    _ ≤ activeScale w Y^3 * (3/2 : ℝ)^(-(cap w Y : ℝ)) * Real.exp (7*logScale w Y+3) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hcard (by positivity)) he (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the real common small-source cap exception has vanishing mass under the original modulus classes. -/
theorem smallSourceCapMassTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    Tendsto (smallSourceCapMass w C' g) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (smallSourceCapMassNonneg w C' g))
    (smallSourceCapMassEventuallyBound hdiv hC' hg)
  simpa only [mul_zero] using (activeCubicCapRate hdiv 7).const_mul (Real.exp 3)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual gcd cap bounds any additive prime-power-bounded small quotient, including the prime-preserving truncation used by the paper. -/
theorem smallSourceValueAtOffset {f w : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f) {Csmall : ℕ}
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    {C' : ℝ} {g : ℕ} {Y : ℝ} {a d t : ℕ}
    (hgood : ¬smallSourceCapFailure w C' g Y a) (ht : t ∈ offsets w C' g Y)
    (hdQ : d ∣ modulus w Y) (hdt : d ∣ a+t) :
    f (Nat.gcd (modulus w Y) (a+t)/d) ≤ Csmall*cap w Y := by
  have hcap : ArithmeticFunction.cardFactors (Nat.gcd (modulus w Y) (a+t)) ≤ cap w Y :=
    le_of_not_gt (fun h => hgood ⟨t,ht,h⟩)
  have hA : Nat.gcd (modulus w Y) (a+t) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (modulusPos w Y)).ne'
  have h := LambertDigits.Additive.Model.model_kappa_le hf hpow (fun t => Nat.gcd (modulus w Y) (a+t)) hA
    (Nat.dvd_gcd hdQ hdt)
  exact h.trans (Nat.mul_le_mul_left Csmall hcap)

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.smallSourceCapMassTendsto
#print axioms LambertDigits.Additive.Active.smallSourceValueAtOffset
