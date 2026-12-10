import LambertDigits.Probability.InitialCompensator
import LambertDigits.Probability.WindowInterface

/-!
# Measurable window families fixed in advance

Membership of each possible finite window is measurable. The absolute
characteristic-function error is taken before every average.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Finset
namespace LambertDigits.Probability

/-- Finite sums over a measurably varying subset. -/
theorem measurable_finset_sum {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (A : Ω → Finset α) (hA : ∀ a, MeasurableSet {s | a ∈ A s})
    (f : Ω → α → ℝ) (hf : ∀ a, Measurable (fun s => f s a)) :
    Measurable (fun s => ∑ a ∈ A s, f s a) := by
  have he (s : Ω) : (∑ a ∈ A s, f s a) = ∑ a, if a ∈ A s then f s a else 0 := by
    symm
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp
  simp_rw [he]
  exact Finset.measurable_sum _ (fun a _ => Measurable.ite (hA a) (hf a) measurable_const)

theorem measurable_finset_cardinality {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (A : Ω → Finset α) (hA : ∀ a, MeasurableSet {s | a ∈ A s}) :
    Measurable (fun s => ((A s).card : ℝ)) := by
  simpa using measurable_finset_sum A hA (fun _ _ => (1 : ℝ)) (fun _ => measurable_const)

/-- A measurable family of the unchanged finite window schemes. -/
structure MeasurableWindowScheme {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ}
    (F : MeasurableReadField Ω J k) (r : ℕ) (κ bw : ℝ) where
  schema : ∀ s, WindowScheme (F.field s) r κ bw
  memberMeasurable : ∀ w, MeasurableSet {s | w ∈ (schema s).window ()}

namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)

theorem window_char_measurable {r : ℕ} (w : Fin r → Fin J) (theta : Fin r → ℝ) :
    Measurable (fun s => (F.field s).windowChar () w theta) := by
  unfold ReadField.windowChar ReadField.expectationC
  exact Finset.measurable_sum _ (fun x _ => (F.pMeasurable x).complex_ofReal.mul measurable_const)

theorem poisson_kernel_measurable {r : ℕ} (w : Fin r → Fin J) (theta : Fin r → ℝ)
    (lam : Ω → Fin J → ℝ) (hlam : ∀ a, Measurable (fun s => lam s a)) :
    Measurable (fun s => (F.field s).poissonKernel () w (fun _ => lam s) theta) := by
  unfold ReadField.poissonKernel
  apply Complex.measurable_exp.comp
  exact Finset.measurable_sum _ (fun j _ => (hlam (w j)).complex_ofReal.mul measurable_const)

theorem window_error_measurable {r : ℕ} {κ bw : ℝ}
    (W : MeasurableWindowScheme F r κ bw) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) (theta : Fin r → ℝ) :
    Measurable (fun s => (F.field s).windowError (W.schema s) (fun _ => lam s) theta) := by
  simp only [ReadField.windowError, Fintype.sum_unique, F.unit_π, one_mul]
  change Measurable (fun s => (∑ w ∈ (W.schema s).window (),
    ‖(F.field s).windowChar () w theta - (F.field s).poissonKernel () w (fun _ => lam s) theta‖) /
      ((W.schema s).window ()).card)
  exact (measurable_finset_sum (fun s => (W.schema s).window ()) W.memberMeasurable _
    (fun w => ((F.window_char_measurable w theta).sub (F.poisson_kernel_measurable w theta lam hlam)).norm)).div
      (measurable_finset_cardinality (fun s => (W.schema s).window ()) W.memberMeasurable)

theorem window_error_fiber_nonneg {r : ℕ} {κ bw : ℝ}
    (W : MeasurableWindowScheme F r κ bw) (lam : Ω → Fin J → ℝ)
    (theta : Fin r → ℝ) (s : Ω) :
    0 ≤ (F.field s).windowError (W.schema s) (fun _ => lam s) theta := by
  simp only [ReadField.windowError, Fintype.sum_unique, F.unit_π, one_mul]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)

/-- The finite window estimate is used in each actual initial fiber. -/
theorem window_error_fiber_le {r : ℕ} {κ bw L : ℝ} (hJ : 0 < J)
    (W : MeasurableWindowScheme F r κ bw) (hκ : 0 < κ) (hbw : 0 ≤ bw)
    (lam : Ω → Fin J → ℝ) (hL : 0 ≤ L)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (theta : Fin r → ℝ) (s : Ω) :
    (F.field s).windowError (W.schema s) (fun _ => lam s) theta ≤
      windowConstant r L * (bw / κ) *
        ((F.field s).compensatorError (fun _ => lam s) + (F.field s).S2 / (J : ℝ)) := by
  have hU := (F.field s).window_u_le (W.schema s) hJ hκ hbw (fun _ => lam s)
  have hV := (F.field s).window_v_le (W.schema s) hJ hκ hbw
  calc
    _ ≤ windowConstant r L *
        ((F.field s).windowU (W.schema s) (fun _ => lam s) + (F.field s).windowV (W.schema s)) :=
      (F.field s).window_error_le_uv (W.schema s) theta (fun _ => lam s) hL
        (fun _ a => hlam0 s a) (fun _ a => hlamL s a)
    _ ≤ windowConstant r L *
        ((bw / κ) * (F.field s).compensatorError (fun _ => lam s) +
          (bw / κ) * ((F.field s).S2 / (J : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hU hV) (window_constant_pos r L).le
    _ = _ := by ring

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The original initial integral of the absolute conditional window error. -/
def windowErrorMean {r : ℕ} {κ bw : ℝ}
    (W : MeasurableWindowScheme F r κ bw) (lam : Ω → Fin J → ℝ)
    (theta : Fin r → ℝ) : ℝ :=
  ∫ s, (F.field s).windowError (W.schema s) (fun _ => lam s) theta ∂μ

theorem window_error_mean_nonneg {r : ℕ} {κ bw : ℝ}
    (W : MeasurableWindowScheme F r κ bw) (lam : Ω → Fin J → ℝ) (theta : Fin r → ℝ) :
    0 ≤ F.windowErrorMean μ W lam theta :=
  integral_nonneg (F.window_error_fiber_nonneg W lam theta)

theorem window_error_integrable {r : ℕ} {κ bw L : ℝ} (hJ : 0 < J)
    (W : MeasurableWindowScheme F r κ bw) (hκ : 0 < κ) (hbw : 0 ≤ bw)
    (lam : Ω → Fin J → ℝ) (hlam : ∀ a, Measurable (fun s => lam s a))
    (hL : 0 ≤ L) (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (theta : Fin r → ℝ) :
    Integrable (fun s => (F.field s).windowError (W.schema s) (fun _ => lam s) theta) μ := by
  have hD : 0 ≤ windowConstant r L * (bw / κ) :=
    mul_nonneg (window_constant_pos r L).le (div_nonneg hbw hκ.le)
  apply integrable_of_abs_bound μ (F.window_error_measurable W lam hlam theta)
    (windowConstant r L * (bw / κ) * (1 + (k : ℝ)))
  intro s
  rw [abs_of_nonneg (F.window_error_fiber_nonneg W lam theta s)]
  apply (F.window_error_fiber_le hJ W hκ hbw lam hL hlam0 hlamL theta s).trans
  apply mul_le_mul_of_nonneg_left _ hD
  apply add_le_add (F.compensator_error_fiber_le_one hJ lam s)
  apply (div_le_iff₀ (show 0 < (J : ℝ) by exact_mod_cast hJ)).mpr
  simpa only [mul_comm] using F.s2_bound s

/-- Averaging over all initial fibers precedes the quadratic conclusion. -/
theorem window_error_mean_le_basis {r : ℕ} {κ bw L : ℝ} (hJ : 0 < J)
    (W : MeasurableWindowScheme F r κ bw) (hκ : 0 < κ) (hbw : 0 ≤ bw)
    (lam : Ω → Fin J → ℝ) (hlam : ∀ a, Measurable (fun s => lam s a))
    (hL : 0 ≤ L) (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (theta : Fin r → ℝ) :
    F.windowErrorMean μ W lam theta ≤ windowConstant r L * (bw / κ) *
      (F.compensatorErrorMean μ lam + F.s2Mean μ / (J : ℝ)) := by
  have hC := F.compensator_error_integrable μ hJ lam hlam
  have hQ := (F.S2_integrable μ).div_const (J : ℝ)
  calc
    _ ≤ ∫ s, (windowConstant r L * (bw / κ)) *
        ((F.field s).compensatorError (fun _ => lam s) + (F.field s).S2 / (J : ℝ)) ∂μ :=
      integral_mono (F.window_error_integrable μ hJ W hκ hbw lam hlam hL hlam0 hlamL theta)
        ((hC.add hQ).const_mul _) (F.window_error_fiber_le hJ W hκ hbw lam hL hlam0 hlamL theta)
    _ = _ := by
      rw [integral_const_mul, integral_add hC hQ]
      simp only [compensatorErrorMean, s2Mean, div_eq_mul_inv, integral_mul_const]

#print axioms window_error_measurable
#print axioms window_error_mean_le_basis
end MeasurableReadField
end LambertDigits.Probability
