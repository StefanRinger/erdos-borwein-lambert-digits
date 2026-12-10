import LambertDigits.Arithmetic.Model.RecoveryMean
import Mathlib.Analysis.Complex.Basic

/-!
# Bounded complex tests on the actual discrete laws

All absolute values are taken before the later class and dilation
averages. The global coupling inequality pays only for the mass of
its bad event, with unchanged weights.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits

def meanC {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A) (f : A → ℂ) : ℂ :=
  ∑' a, (p.mass a : ℂ) * f a

theorem mean_c_summable {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (f : A → ℂ) (C : ℝ) (hf : ∀ a, ‖f a‖ ≤ C) :
    Summable (fun a => (p.mass a : ℂ) * f a) := by
  apply (p.sum.summable.mul_right C).of_norm_bounded
  intro a
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg a)]
  exact mul_le_mul_of_nonneg_left (hf a) (p.nonneg a)

theorem norm_mean_c_le {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (f : A → ℂ) (C : ℝ) (hf : ∀ a, ‖f a‖ ≤ C) : ‖meanC p f‖ ≤ C := by
  have h := tsum_of_norm_bounded (p.sum.mul_right C)
    (f := fun a => (p.mass a : ℂ) * f a) (fun a => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg a)]
      exact mul_le_mul_of_nonneg_left (hf a) (p.nonneg a))
  simpa only [one_mul, meanC] using h

/-- Two sided global coupling costs for complex tests. -/
theorem mean_c_global_error {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (f g : A → ℂ) (schlecht : A → Prop) (C : ℝ)
    (hf : ∀ a, ‖f a‖ ≤ C) (hg : ∀ a, ‖g a‖ ≤ C)
    (hgleich : ∀ a, p.mass a ≠ 0 → ¬schlecht a → f a = g a) :
    ‖meanC p f - meanC p g‖ ≤ 2 * C * p.eventMass schlecht := by
  have hsf := mean_c_summable p f C hf
  have hsg := mean_c_summable p g C hg
  unfold meanC
  rw [← hsf.tsum_sub hsg]
  have hb := (p.event_summable schlecht).hasSum.mul_right (2 * C)
  have hh := tsum_of_norm_bounded hb
    (f := fun a => (p.mass a : ℂ) * f a - (p.mass a : ℂ) * g a) (fun a => by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (p.nonneg a)]
      by_cases ha : schlecht a
      · rw [if_pos ha]
        apply mul_le_mul_of_nonneg_left _ (p.nonneg a)
        exact (norm_sub_le _ _).trans (by linarith [hf a, hg a])
      · rw [if_neg ha, zero_mul]
        by_cases hp : p.mass a = 0
        · simp [hp]
        · rw [hgleich a hp ha, sub_self, norm_zero, mul_zero])
  simpa only [LambertDigits.Arithmetic.Model.DiscreteDistribution.eventMass, mul_comm] using hh

/-- Finite pushforward distributions retain arbitrary complex test averages. -/
theorem mean_c_image_fintype {A B : Type} [Fintype B]
    (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A) (land : A → B) (f : B → ℂ) :
    (∑ b, ((p.image land).mass b : ℂ) * f b) = meanC p (fun a => f (land a)) := by
  have hs (b : B) : Summable (fun a => ((if land a = b then p.mass a else 0 : ℝ) : ℂ)) :=
    Complex.summable_ofReal.mpr (p.fiber_summable land b)
  calc
    _ = ∑ b, ∑' a, ((if land a = b then p.mass a else 0 : ℝ) : ℂ) * f b := by
      apply sum_congr rfl
      intro b _
      change ((∑' a, if land a = b then p.mass a else 0 : ℝ) : ℂ) * f b = _
      rw [Complex.ofReal_tsum]
      exact (hs b).tsum_mul_right (f b) |>.symm
    _ = ∑' a, ∑ b, ((if land a = b then p.mass a else 0 : ℝ) : ℂ) * f b :=
      (Summable.tsum_finsetSum (fun b _ => (hs b).mul_right (f b))).symm
    _ = _ := by
      apply tsum_congr
      intro a
      rw [sum_eq_single (land a)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

/-- The complex transfer to the arithmetic marginal distribution of the coupling. -/
theorem model_coupling_mean_c_n (Y : ℝ) (s : Fin (LambertDigits.Arithmetic.Model.PaperParameter.Q Y))
    (K : LambertDigits.Arithmetic.Model.PaperParameter.ModelCoupling Y s)
    (f : ℕ → ℂ) (C : ℝ) (hf : ∀ n, ‖f n‖ ≤ C) :
    meanC K.law (fun nz => f nz.1) =
      ∑ n ∈ LambertDigits.Arithmetic.Model.PaperParameter.probe Y,
        (LambertDigits.Arithmetic.Model.PaperParameter.sampleWeight Y s n : ℂ) * f n := by
  have hs := mean_c_summable K.law (fun nz => f nz.1) C (fun nz => hf nz.1)
  unfold meanC
  rw [hs.tsum_prod]
  calc
    _ = ∑' n, (((K.law.image Prod.fst).mass n : ℝ) : ℂ) * f n := by
      apply tsum_congr
      intro n
      rw [K.law.image_fst_mass, Complex.ofReal_tsum]
      exact (Complex.summable_ofReal.mpr (K.law.sum.summable.prod_factor n)).tsum_mul_right (f n)
    _ = ∑' n, (LambertDigits.Arithmetic.Model.PaperParameter.sampleWeight Y s n : ℂ) * f n := by
      simp_rw [LambertDigits.Arithmetic.Model.PaperArray.model_coupling_arith_image]
    _ = _ := tsum_eq_sum (fun n hn => by
      simp [LambertDigits.Arithmetic.Model.PaperParameter.sampleWeight, LambertDigits.Arithmetic.Model.PaperParameter.classSample, hn])

/-- A complex average normalized by cardinality, including the empty family. -/
def meanFinC {A : Type*} (s : Finset A) (f : A → ℂ) : ℂ :=
  (∑ a ∈ s, f a) / (s.card : ℂ)

theorem norm_mean_fin_c_le {A : Type*} (s : Finset A) (f : A → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a ∈ s, ‖f a‖ ≤ C) : ‖meanFinC s f‖ ≤ C := by
  by_cases hs : s = ∅
  · simp [meanFinC, hs, hC]
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  unfold meanFinC
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  calc
    ‖∑ a ∈ s, f a‖ ≤ ∑ a ∈ s, ‖f a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, C := sum_le_sum hf
    _ = C * s.card := by simp [mul_comm]

theorem norm_mean_fin_c_sub_le {A : Type*} (s : Finset A) (hs : s.Nonempty)
    (f : A → ℂ) (b : ℂ) :
    ‖meanFinC s f - b‖ ≤ (∑ a ∈ s, ‖f a - b‖) / s.card := by
  have hc : (s.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  have heq : meanFinC s f - b = meanFinC s (fun a => f a - b) := by
    simp only [meanFinC, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ b hc]
  rw [heq, meanFinC, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

/-- Jensen with the original initial weights. -/
theorem norm_weighted_mean_sub_le {A : Type*} [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (f : A → ℂ) (b : ℂ) :
    ‖(∑ a, (p a : ℂ) * f a) - b‖ ≤ ∑ a, p a * ‖f a - b‖ := by
  have heq : (∑ a, (p a : ℂ) * f a) - b =
      ∑ a, (p a : ℂ) * (f a - b) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul]
  rw [heq]
  calc
    _ ≤ ∑ a, ‖(p a : ℂ) * (f a - b)‖ := norm_sum_le _ _
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp a)]

/-- Jensen for the difference of two tests with the same finite weights. -/
theorem norm_sum_mul_sub_sum_mul_le {A : Type*} (T : Finset A)
    (p : A → ℝ) (hp : ∀ a ∈ T, 0 ≤ p a) (f g : A → ℂ) :
    ‖(∑ a ∈ T, (p a : ℂ) * f a) - ∑ a ∈ T, (p a : ℂ) * g a‖ ≤
      ∑ a ∈ T, p a * ‖f a - g a‖ := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ T, ‖(p a : ℂ) * f a - (p a : ℂ) * g a‖ := norm_sum_le _ _
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hp a ha)]

/-- Complex rearrangement of the original initial and sample weights. -/
theorem class_mean_c_eq_assembly (Y : ℝ) (f : ℕ → ℂ) :
    (∑ s : Fin (LambertDigits.Arithmetic.Model.PaperParameter.Q Y),
      (LambertDigits.Arithmetic.Model.PaperParameter.initialWeight Y s : ℂ) *
        ∑ n ∈ LambertDigits.Arithmetic.Model.PaperParameter.probe Y,
          (LambertDigits.Arithmetic.Model.PaperParameter.sampleWeight Y s n : ℂ) * f n) =
      ∑ n ∈ LambertDigits.Arithmetic.Model.PaperParameter.probe Y,
        (LambertDigits.Arithmetic.Model.PaperParameter.totalWeight Y n : ℂ) * f n := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  simp only [← mul_assoc, ← sum_mul, LambertDigits.Arithmetic.Model.PaperParameter.totalWeight,
    Complex.ofReal_sum, Complex.ofReal_mul]

#print axioms mean_c_global_error
#print axioms mean_c_image_fintype
#print axioms model_coupling_mean_c_n
#print axioms norm_weighted_mean_sub_le

end LambertDigits.Poisson.Hits
