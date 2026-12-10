import LambertDigits.Entropy.FiniteGibbs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# An exponential moment from a second moment

For a real measurable random variable `Y` with `|Y| ≤ 1`, mean zero
and second moment at most `v`,
`log ∫ exp (lam Y) ≤ lam² exp lam · v` for every `lam ≥ 0`.

The global Taylor estimate comes from Mathlib. The slightly coarser
constant without factor `1/2` suffices for the later limit at fixed `lam`.
Every integrability and positivity statement is established.
-/

noncomputable section
open Finset MeasureTheory
open scoped Topology BigOperators

namespace LambertDigits.Entropy

/-- The real specialization of the existing global Taylor-remainder bound. -/
theorem real_exp_le_one_add_add_sq_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have hs : (∑ m ∈ Finset.range 2, (x : ℂ) ^ m / (m.factorial : ℂ)) =
      1 + (x : ℂ) := by
    norm_num [Finset.sum_range_succ]
  rw [hs, ← Complex.ofReal_exp] at h
  have hc : (Real.exp x : ℂ) - (1 + (x : ℂ)) =
      ((Real.exp x - (1 + x) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have hh := (le_abs_self (Real.exp x - (1 + x))).trans h
  linarith

/-- Along a bounded test, the Taylor-remainder constant is uniform. -/
theorem real_exp_mul_le_quadratic (lam y : ℝ) (hlam : 0 ≤ lam) (hy : |y| ≤ 1) :
    Real.exp (lam * y) ≤ 1 + lam * y + (lam ^ 2 * Real.exp lam) * y ^ 2 := by
  have hnorm : |lam * y| ≤ lam := by
    rw [abs_mul, abs_of_nonneg hlam]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hlam
  have he := Real.exp_le_exp.mpr hnorm
  have hs : (lam * y) ^ 2 * Real.exp |lam * y| ≤
      (lam ^ 2 * Real.exp lam) * y ^ 2 := by
    calc
      _ ≤ (lam * y) ^ 2 * Real.exp lam :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = _ := by ring
  exact (real_exp_le_one_add_add_sq_exp_abs (lam * y)).trans
    (add_le_add (le_refl _) hs)

/-- The finite moment estimate, suited to the cell averages in
the finite Gibbs inequality. -/
theorem log_sum_exp_le_of_secondMoment
    {α : Type*} [Fintype α] (q Y : α → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hqs : ∑ a, q a = 1)
    (hbound : ∀ a, |Y a| ≤ 1) (hmean : (∑ a, q a * Y a) = 0)
    (v : ℝ) (hsecond : (∑ a, q a * (Y a) ^ 2) ≤ v)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Real.log (∑ a, q a * Real.exp (lam * Y a)) ≤
      (lam ^ 2 * Real.exp lam) * v := by
  let K : ℝ := lam ^ 2 * Real.exp lam
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hpoly : (∑ a, q a * (1 + lam * Y a + K * (Y a) ^ 2)) =
      1 + K * (∑ a, q a * (Y a) ^ 2) := by
    calc
      _ = ∑ a, (q a + lam * (q a * Y a) + K * (q a * (Y a) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hqs, hmean]
        ring
  have hupper : (∑ a, q a * Real.exp (lam * Y a)) ≤ 1 + K * v := by
    calc
      _ ≤ ∑ a, q a * (1 + lam * Y a + K * (Y a) ^ 2) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
          (real_exp_mul_le_quadratic lam (Y a) hlam (hbound a)) (hq a))
      _ = 1 + K * (∑ a, q a * (Y a) ^ 2) := hpoly
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsecond hK)
  have hpos := finiteExponentialSum_pos q (fun a => lam * Y a) hq hqs
  have hlog := Real.log_le_sub_one_of_pos hpos
  change Real.log (∑ a, q a * Real.exp (lam * Y a)) ≤ K * v
  linarith

/-- The finite combination needed for the Fourier conclusion: a test
centered under the reference has only entropy and moment error under `p`. -/
theorem finite_gibbs_secondMoment_bound
    {α : Type} [Fintype α] (p q Y : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hps : ∑ a, p a = 1) (hqs : ∑ a, q a = 1)
    (hac : ∀ a, p a ≠ 0 → q a ≠ 0)
    (hbound : ∀ a, |Y a| ≤ 1) (hmean : (∑ a, q a * Y a) = 0)
    (v : ℝ) (hsecond : (∑ a, q a * (Y a) ^ 2) ≤ v)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    lam * (∑ a, p a * Y a) ≤ finiteRelativeEntropyNat p q +
      (lam ^ 2 * Real.exp lam) * v := by
  have hg := finite_gibbs_donsker_varadhan p q (fun a => lam * Y a)
    hp hq hps hqs hac
  have hm := log_sum_exp_le_of_secondMoment q Y hq hqs hbound hmean v hsecond lam hlam
  have he : (∑ a, p a * (lam * Y a)) = lam * (∑ a, p a * Y a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he] at hg
  exact hg.trans (add_le_add (le_refl _) hm)

/-- The uncentered finite form keeps the first moment explicit;
it fits arbitrary cell representatives. -/
theorem log_sum_exp_le_testMoments
    {α : Type*} [Fintype α] (q Y : α → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hqs : ∑ a, q a = 1)
    (hbound : ∀ a, |Y a| ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam) :
    Real.log (∑ a, q a * Real.exp (lam * Y a)) ≤
      lam * (∑ a, q a * Y a) +
        (lam ^ 2 * Real.exp lam) * (∑ a, q a * (Y a) ^ 2) := by
  let K : ℝ := lam ^ 2 * Real.exp lam
  have hpoly : (∑ a, q a * (1 + lam * Y a + K * (Y a) ^ 2)) =
      1 + lam * (∑ a, q a * Y a) + K * (∑ a, q a * (Y a) ^ 2) := by
    calc
      _ = ∑ a, (q a + lam * (q a * Y a) + K * (q a * (Y a) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hqs]
  have hupper : (∑ a, q a * Real.exp (lam * Y a)) ≤
      1 + lam * (∑ a, q a * Y a) + K * (∑ a, q a * (Y a) ^ 2) := by
    calc
      _ ≤ ∑ a, q a * (1 + lam * Y a + K * (Y a) ^ 2) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
          (real_exp_mul_le_quadratic lam (Y a) hlam (hbound a)) (hq a))
      _ = _ := hpoly
  have hpos := finiteExponentialSum_pos q (fun a => lam * Y a) hq hqs
  have hlog := Real.log_le_sub_one_of_pos hpos
  change Real.log (∑ a, q a * Real.exp (lam * Y a)) ≤
    lam * (∑ a, q a * Y a) + K * (∑ a, q a * (Y a) ^ 2)
  linarith

/-- The finite Gibbs bound with the actual first and second reference
moments. Centering is not built in as an assumption. -/
theorem finite_gibbs_test_bound
    {α : Type} [Fintype α] (p q Y : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hps : ∑ a, p a = 1) (hqs : ∑ a, q a = 1)
    (hac : ∀ a, p a ≠ 0 → q a ≠ 0)
    (hbound : ∀ a, |Y a| ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam) :
    lam * (∑ a, p a * Y a) ≤ finiteRelativeEntropyNat p q +
      lam * (∑ a, q a * Y a) +
        (lam ^ 2 * Real.exp lam) * (∑ a, q a * (Y a) ^ 2) := by
  have hg := finite_gibbs_donsker_varadhan p q (fun a => lam * Y a)
    hp hq hps hqs hac
  have hm := log_sum_exp_le_testMoments q Y hq hqs hbound lam hlam
  have he : (∑ a, p a * (lam * Y a)) = lam * (∑ a, p a * Y a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he] at hg
  exact hg.trans (by linarith)

/-- A bounded measurable real test is integrable under a probability
measure; its pointwise absolute value is the normalization needed later. -/
theorem integrable_of_abs_le_one {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (Y : X → ℝ) (hY : Measurable Y)
    (hbound : ∀ x, |Y x| ≤ 1) : Integrable Y (ν : Measure X) := by
  apply (integrable_const (1 : ℝ)).mono' hY.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hbound x)

/-- The exponential moment of a bounded centered test is controlled
solely by its second moment. -/
theorem log_integral_exp_le_of_secondMoment
    {X : Type*} [MeasurableSpace X] (ν : ProbabilityMeasure X)
    (Y : X → ℝ) (hY : Measurable Y) (hbound : ∀ x, |Y x| ≤ 1)
    (hmean : (∫ x, Y x ∂(ν : Measure X)) = 0)
    (v : ℝ) (hsecond : (∫ x, (Y x) ^ 2 ∂(ν : Measure X)) ≤ v)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Real.log (∫ x, Real.exp (lam * Y x) ∂(ν : Measure X)) ≤
      (lam ^ 2 * Real.exp lam) * v := by
  have hiY : Integrable Y (ν : Measure X) := integrable_of_abs_le_one ν Y hY hbound
  have hiY2 : Integrable (fun x => (Y x) ^ 2) (ν : Measure X) := by
    apply (integrable_const (1 : ℝ)).mono' (hY.pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hbound x)
  have hmexp : Measurable (fun x => Real.exp (lam * Y x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hY)
  have hiexp : Integrable (fun x => Real.exp (lam * Y x)) (ν : Measure X) := by
    apply (integrable_const (Real.exp lam)).mono' hmexp.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hy := (abs_le.mp (hbound x)).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hlam
  let K : ℝ := lam ^ 2 * Real.exp lam
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hione : Integrable (fun x => 1 + lam * Y x) (ν : Measure X) :=
    (integrable_const (1 : ℝ)).add (hiY.const_mul lam)
  have hipoly : Integrable (fun x => 1 + lam * Y x + K * (Y x) ^ 2)
      (ν : Measure X) :=
    ((integrable_const (1 : ℝ)).add (hiY.const_mul lam)).add (hiY2.const_mul K)
  have hupper : (∫ x, Real.exp (lam * Y x) ∂(ν : Measure X)) ≤ 1 + K * v := by
    calc
      _ ≤ ∫ x, (1 + lam * Y x + K * (Y x) ^ 2) ∂(ν : Measure X) :=
        integral_mono hiexp hipoly (fun x => real_exp_mul_le_quadratic lam (Y x) hlam (hbound x))
      _ = 1 + K * (∫ x, (Y x) ^ 2 ∂(ν : Measure X)) := by
        rw [integral_add hione (hiY2.const_mul K), integral_add (integrable_const (1 : ℝ)) (hiY.const_mul lam),
          integral_const_mul, integral_const_mul, hmean]
        simp
      _ ≤ 1 + K * v := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsecond hK)
  have hlower : Real.exp (-lam) ≤ ∫ x, Real.exp (lam * Y x) ∂(ν : Measure X) := by
    calc
      _ = ∫ _x : X, Real.exp (-lam) ∂(ν : Measure X) := by simp
      _ ≤ _ := integral_mono (integrable_const _) hiexp (fun x => by
        apply Real.exp_le_exp.mpr
        have hy := mul_le_mul_of_nonneg_left (abs_le.mp (hbound x)).1 hlam
        linarith)
  have hpos : 0 < ∫ x, Real.exp (lam * Y x) ∂(ν : Measure X) :=
    (Real.exp_pos _).trans_le hlower
  have hlog := Real.log_le_sub_one_of_pos hpos
  change Real.log (∫ x, Real.exp (lam * Y x) ∂(ν : Measure X)) ≤ K * v
  linarith

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.real_exp_le_one_add_add_sq_exp_abs
#print axioms LambertDigits.Entropy.real_exp_mul_le_quadratic
#print axioms LambertDigits.Entropy.log_sum_exp_le_of_secondMoment
#print axioms LambertDigits.Entropy.finite_gibbs_secondMoment_bound
#print axioms LambertDigits.Entropy.log_sum_exp_le_testMoments
#print axioms LambertDigits.Entropy.finite_gibbs_test_bound
#print axioms LambertDigits.Entropy.log_integral_exp_le_of_secondMoment
