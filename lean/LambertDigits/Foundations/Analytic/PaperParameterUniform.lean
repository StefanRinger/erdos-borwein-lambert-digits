import LambertDigits.Foundations.Analytic.PaperCappedDecomposition
import LambertDigits.Arithmetic.Model.ModulusBounds
import LambertDigits.Collision.GlobalMertens

/-! # Literal outer parameters, uniform at every real inner scale

The finite cutoff and modulus bounds are uniform at the literal
outer parameter and every original real inner source scale.

The modulus is exactly LambertDigits.Arithmetic.Model.PaperParameter.Q X. The source remains
the independent real u; no substitution N = D*Y is made.

Provenance: the finite exceptional-prime proof is the short argument of
LambertDigits.Partial.dynamicMarkExceptionalPrimesBound. The logarithmic
comparison and the square-root absorption adapt
LambertDigits.Partial.dynamicMarkPeriodLeInnerPower / FourLeInner to the
literal Q, using LambertDigits.Arithmetic.Model.PaperParameter.log_Q_le (degree 13).
-/

noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:res-capped-decomposition (Equation C.10), the printed
small-prime cutoff eventually contains every fixed exceptional prime. -/
theorem paperExceptionalPrimesBound {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) :
    ∀ᶠ X : ℝ in atTop, ∀ p ∈ d.factors.S₀, p ≤ P X := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop
    (d.factors.S₀.sup id)] with X hP
  intro p hp
  exact (Finset.le_sup (f := id) hp).trans hP

/-- Paper: eq:res-capped-decomposition (Equation C.10), the printed
small-prime cutoff lies below the actual middle-window endpoint at
every inner real scale, with one outer threshold. -/
theorem paperPrimeCutoffLeInnerWindow :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      (P X : ℝ) ≤ meanBound X u := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop 5).comp lambda_tendsto).eventually_ge_atTop 26]
    with X hlam hnu hX hexp
  intro u hu
  have hlam0 : 0 < lambda X := by linarith
  have hX0 : 0 < X := by linarith
  have hP1 : (1 : ℝ) ≤ P X :=
    (one_le_pow₀ hlam).trans (Nat.le_ceil (lambda X ^ (12 : ℕ)))
  have hPpos : (0 : ℝ) < P X := by linarith
  have hpow : 26 * lambda X ^ (5 : ℕ) ≤ Real.exp (lambda X) :=
    (le_div_iff₀ (pow_pos hlam0 5)).mp hexp
  rw [show Real.exp (lambda X) = Real.log X from
    Real.exp_log (Real.log_pos hX)] at hpow
  have hlogP : Real.log (P X : ℝ) ≤ 13 * lambda X := by
    calc
      _ ≤ 13 * LambertDigits.Arithmetic.Model.PaperParameter.nu X :=
        LambertDigits.Arithmetic.Model.PaperParameter.log_P_le_thirteen_nu hlam hnu
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.log_le_self hlam0.le) (by norm_num)
  have hscale : 13 * lambda X ≤
      Real.log X / (2 * lambda X ^ (4 : ℕ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * lambda X ^ (4 : ℕ))).mpr
    calc
      13 * lambda X * (2 * lambda X ^ (4 : ℕ)) =
          26 * lambda X ^ (5 : ℕ) := by ring
      _ ≤ Real.log X := hpow
  calc
    (P X : ℝ) = Real.exp (Real.log (P X : ℝ)) := (Real.exp_log hPpos).symm
    _ ≤ Real.exp (Real.log X / (2 * lambda X ^ (4 : ℕ))) :=
      Real.exp_le_exp.mpr (hlogP.trans hscale)
    _ ≤ meanBound X u := mean_lower_bound_le hX0 hu

/-- Paper: eq:res-capped-decomposition (Equation C.10), every fixed
positive phase period eventually divides the printed modulus itself. -/
theorem paperFixedDivisorModulusEventually (t : ℕ) (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, t ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q X := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto.eventually_ge_atTop t]
    with X hlam hnu htD
  exact LambertDigits.Arithmetic.Model.PaperParameter.dvd_Q_of_le_D_sq hlam hnu ht
    (htD.trans (le_self_pow
      (Nat.succ_le_of_lt (LambertDigits.Arithmetic.Model.PaperParameter.D_pos X))
      (by decide : (2 : ℕ) ≠ 0)))

/-- Paper: eq:res-low-weighted (Equation C.12), the literal paper
modulus fits every fixed positive inner-scale power simultaneously
for all real u at least the square root of the outer parameter. -/
theorem paperModulusLeInnerPower (a : ℝ) (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℝ) ≤ u ^ a := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop 13).comp lambda_tendsto).eventually_ge_atTop
      (172 / a)] with X hlam hnu hX hexp
  intro u hu
  have hlam0 : 0 < lambda X := by linarith
  have hX0 : 0 < X := by linarith
  have hsqrt : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hu0 : 0 < u := hsqrt.trans_le hu
  have hpow : (172 / a) * lambda X ^ (13 : ℕ) ≤ Real.exp (lambda X) :=
    (le_div_iff₀ (pow_pos hlam0 13)).mp hexp
  rw [show Real.exp (lambda X) = Real.log X from
    Real.exp_log (Real.log_pos hX)] at hpow
  have hlogscale : 172 * lambda X ^ (13 : ℕ) ≤ a * Real.log X := by
    calc
      _ = a * ((172 / a) * lambda X ^ (13 : ℕ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow ha.le
  have hlogu := Real.log_le_log hsqrt hu
  rw [Real.log_sqrt hX0.le] at hlogu
  have hlogQ : Real.log (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℝ) ≤ a * Real.log u := by
    calc
      _ ≤ 86 * lambda X ^ (13 : ℕ) :=
        LambertDigits.Arithmetic.Model.PaperParameter.log_Q_le hlam hnu
      _ ≤ a * (Real.log X / 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogu ha.le
  have hQpos : (0 : ℝ) < LambertDigits.Arithmetic.Model.PaperParameter.Q X := by
    exact_mod_cast LambertDigits.Arithmetic.Model.PaperParameter.Q_pos X
  rw [Real.rpow_def_of_pos hu0]
  calc
    (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℝ) =
        Real.exp (Real.log (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℝ)) :=
      (Real.exp_log hQpos).symm
    _ ≤ Real.exp (a * Real.log u) := Real.exp_le_exp.mpr hlogQ
    _ = _ := by rw [mul_comm a]

/-- Paper: eq:res-low-weighted (Equation C.12), all literal
Q-classes have room in every real inner source interval. -/
theorem paperModulusTwoLeInner :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      2 * (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℝ) ≤ u := by
  filter_upwards [paperModulusLeInnerPower (1 / 2) (by norm_num),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 4] with X hQ hX
  intro u hu
  have hu4 : 4 ≤ u := hX.trans hu
  have hu0 : 0 ≤ u := by linarith
  have hQ' : (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℝ) ≤ Real.sqrt u := by
    simpa only [Real.sqrt_eq_rpow] using hQ u hu
  have hs : 2 ≤ Real.sqrt u := by
    have he : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [he] using Real.sqrt_le_sqrt hu4
  have hsu : 2 * Real.sqrt u ≤ u := by
    nlinarith [Real.sq_sqrt hu0,
      mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg u)]
  linarith

/-- Paper: eq:res-low-weighted (Equation C.12), each prime beyond
the printed small-prime cutoff is coprime to the literal modulus. -/
theorem paperPrimeCoprimeModulus (X : ℝ) {p : ℕ}
    (hp : p.Prime) (hPp : P X < p) :
    p.Coprime (LambertDigits.Arithmetic.Model.PaperParameter.Q X) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  exact (not_lt_of_ge (paperModulusPrimeDivisorBound X hp hdiv)) hPp

/-- Paper: eq:res-low-weighted (Equation C.12), coprimality holds
for every prime in the original middle window, without enlarging Q. -/
theorem paperWindowPrimesCoprimeModulus (X u : ℝ) {p : ℕ}
    (hp : p ∈ twoShiftPrimeWindow X u) :
    p.Coprime (LambertDigits.Arithmetic.Model.PaperParameter.Q X) := by
  obtain ⟨hpTop, hpLow⟩ := Finset.mem_filter.mp hp
  exact paperPrimeCoprimeModulus X (Nat.prime_of_mem_primesLE hpTop) hpLow

/-- Paper: eq:res-low-weighted (Equation C.12), restricting the
middle window to the actual active prime set preserves coprimality. -/
theorem paperActiveWindowPrimesCoprimeModulus (P₀ : Set ℕ) (X u : ℝ) {p : ℕ}
    (hp : p ∈ LambertDigits.NumberFields.Galois.middleActiveWindow P₀ X u) :
    p.Coprime (LambertDigits.Arithmetic.Model.PaperParameter.Q X) :=
  paperWindowPrimesCoprimeModulus X u (Finset.mem_filter.mp hp).1

/-- Paper: eq:res-capped-decomposition (Equation C.10) and
eq:res-low-weighted (Equation C.12), the concrete printed parameters
satisfy all finite-period conditions after one threshold, uniformly
over the entire unchanged real inner-scale interval. -/
theorem paperParametersUniform {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) :
    ∀ᶠ X : ℝ in atTop,
      (∀ p ∈ d.factors.S₀, p ≤ P X) ∧
      t ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q X ∧
      0 < LambertDigits.Arithmetic.Model.PaperParameter.Q X ∧
      ∀ u ∈ Set.Icc (Real.sqrt X) X,
        (P X : ℝ) ≤ meanBound X u ∧
        (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℝ) ≤ u ^ (1 / 8 : ℝ) ∧
        2 * (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℝ) ≤ u ∧
        ∀ p ∈ LambertDigits.NumberFields.Galois.middleActiveWindow d.factors.P₀ X u,
          p.Coprime (LambertDigits.Arithmetic.Model.PaperParameter.Q X) := by
  filter_upwards [paperExceptionalPrimesBound d,
    paperFixedDivisorModulusEventually t
      (lt_of_lt_of_le Nat.zero_lt_one d.one_le_t),
    paperPrimeCutoffLeInnerWindow,
    paperModulusLeInnerPower (1 / 8) (by norm_num),
    paperModulusTwoLeInner] with X hS ht hP hQ htwo
  refine ⟨hS, ht, LambertDigits.Arithmetic.Model.PaperParameter.Q_pos X, ?_⟩
  intro u hu
  refine ⟨hP u hu.1, hQ u hu.1, htwo u hu.1, ?_⟩
  intro p hp
  exact paperActiveWindowPrimesCoprimeModulus d.factors.P₀ X u hp

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.paperExceptionalPrimesBound
#print axioms LambertDigits.Foundations.Analytic.paperPrimeCutoffLeInnerWindow
#print axioms LambertDigits.Foundations.Analytic.paperFixedDivisorModulusEventually
#print axioms LambertDigits.Foundations.Analytic.paperModulusLeInnerPower
#print axioms LambertDigits.Foundations.Analytic.paperModulusTwoLeInner
#print axioms LambertDigits.Foundations.Analytic.paperPrimeCoprimeModulus
#print axioms LambertDigits.Foundations.Analytic.paperWindowPrimesCoprimeModulus
#print axioms LambertDigits.Foundations.Analytic.paperActiveWindowPrimesCoprimeModulus
#print axioms LambertDigits.Foundations.Analytic.paperParametersUniform
