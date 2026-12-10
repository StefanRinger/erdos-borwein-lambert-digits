import LambertDigits.Probability.InitialMeasurable

/-!
# Relative entropy under mixing over a measurable initial space

The mixed law consists of the actual coordinatewise integrals.
The log-sum inequality is established in integral form, including zero
fibers; the initial space is not discretized.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Finset Filter Real
namespace LambertDigits.Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]

/-- Each atom of a finite probability law has mass at most one. -/
theorem Law.mass_le_one (p : Law α) (a : α) : p.mass a ≤ 1 := by
  simpa only [p.sum_eq_one] using
    (Finset.single_le_sum (fun b (_ : b ∈ (univ : Finset α)) => p.nonneg b) (mem_univ a))

theorem law_atom_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (p : Ω → Law α) (hp : ∀ a, Measurable (fun s => (p s).mass a)) (a : α) :
    Integrable (fun s => (p s).mass a) μ :=
  integrable_of_abs_bound μ (hp a) 1
    (fun s => by rw [abs_of_nonneg ((p s).nonneg a)]; exact (p s).mass_le_one a)

/-- Normalization is not assumed: it follows by integrating the fiber weights. -/
def mixedLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Law α) (hp : ∀ a, Measurable (fun s => (p s).mass a)) : Law α where
  mass a := ∫ s, (p s).mass a ∂μ
  nonneg a := integral_nonneg (fun s => (p s).nonneg a)
  sum_eq_one := by
    rw [← integral_finsetSum univ (fun a _ => law_atom_integrable μ p hp a)]
    simp only [Law.sum_eq_one]
    simp

/-- Finite event masses commute exactly with the initial average. -/
theorem mixed_law_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Law α) (hp : ∀ a, Measurable (fun s => (p s).mass a)) (D : Finset α) :
    (∑ a ∈ D, (mixedLaw μ p hp).mass a) =
      ∫ s, ∑ a ∈ D, (p s).mass a ∂μ := by
  exact (integral_finsetSum D (fun a _ => law_atom_integrable μ p hp a)).symm

/-- Integration of nonnegative weights preserves the direction of absolute continuity. -/
theorem integral_absolute_continuous (μ : Measure Ω) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ s, 0 ≤ f s) (hg0 : ∀ s, 0 ≤ g s)
    (hac : ∀ s, f s ≠ 0 → g s ≠ 0) :
    (∫ s, f s ∂μ) ≠ 0 → (∫ s, g s ∂μ) ≠ 0 := by
  intro hF hG
  have hgzero : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg0 hg).mp hG
  have hfzero : f =ᵐ[μ] 0 := by
    filter_upwards [hgzero] with s hs
    dsimp only [Pi.zero_apply] at hs ⊢
    by_contra hn
    exact hac s hn hs
  apply hF
  rw [integral_congr_ae hfzero]
  simp only [Pi.zero_apply, integral_zero]

/-- The direction p≪q is preserved also under general measurable mixing. -/
theorem mixed_absolute_continuous (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p q : Ω → Law α)
    (hp : ∀ a, Measurable (fun s => (p s).mass a))
    (hq : ∀ a, Measurable (fun s => (q s).mass a))
    (hac : ∀ s, absoluteContinuous (p s).mass (q s).mass) :
    absoluteContinuous (mixedLaw μ p hp).mass (mixedLaw μ q hq).mass := by
  intro a
  exact integral_absolute_continuous μ (law_atom_integrable μ p hp a)
    (law_atom_integrable μ q hq a) (fun s => (p s).nonneg a)
    (fun s => (q s).nonneg a) (fun s => hac s a)

/-- The integral log-sum inequality, including cases of vanishing integrated masses. -/
theorem integral_log_sum (μ : Measure Ω) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ s, 0 ≤ f s) (hg0 : ∀ s, 0 ≤ g s)
    (hac : ∀ s, f s ≠ 0 → g s ≠ 0)
    (ht : Integrable (fun s => f s * log (f s / g s)) μ) :
    (∫ s, f s ∂μ) * log ((∫ s, f s ∂μ) / (∫ s, g s ∂μ)) ≤
      ∫ s, f s * log (f s / g s) ∂μ := by
  let F := ∫ s, f s ∂μ
  let G := ∫ s, g s ∂μ
  have hF0 : 0 ≤ F := integral_nonneg hf0
  have hG0 : 0 ≤ G := integral_nonneg hg0
  by_cases hFz : F = 0
  · have hfzero : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf0 hf).mp hFz
    have hzero : (fun s => f s * log (f s / g s)) =ᵐ[μ] 0 := by
      filter_upwards [hfzero] with s hs
      simp only [Pi.zero_apply] at hs ⊢
      rw [hs, zero_mul]
    change F * log (F / G) ≤ _
    rw [hFz, zero_mul, integral_congr_ae hzero]
    simp only [Pi.zero_apply, integral_zero, le_refl]
  have hF : 0 < F := lt_of_le_of_ne hF0 (Ne.symm hFz)
  have hGz : G ≠ 0 := integral_absolute_continuous μ hf hg hf0 hg0 hac hFz
  have hG : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hGz)
  let r := F / G
  have hr : 0 < r := div_pos hF hG
  have htangent (s : Ω) : f s * log r + f s - r * g s ≤ f s * log (f s / g s) := by
    have hl := mul_log_div_lower (hf0 s) (mul_nonneg (hg0 s) hr.le)
      (fun hfs => mul_ne_zero (hac s hfs) hr.ne')
    have he : f s * log (f s / (g s * r)) =
        f s * log (f s / g s) - f s * log r := by
      by_cases hfs : f s = 0
      · simp [hfs]
      · rw [log_div hfs (mul_ne_zero (hac s hfs) hr.ne'),
          log_mul (hac s hfs) hr.ne', log_div hfs (hac s hfs)]
        ring
    rw [he] at hl
    nlinarith
  have hi := integral_mono (((hf.mul_const (log r)).add hf).sub (hg.const_mul r)) ht htangent
  change (∫ s, f s * log r + f s - r * g s ∂μ) ≤ _ at hi
  rw [integral_sub (f := fun s => f s * log r + f s) (g := fun s => r * g s)
      ((hf.mul_const (log r)).add hf) (hg.const_mul r),
    integral_add (f := fun s => f s * log r) (g := f) (hf.mul_const (log r)) hf,
    integral_mul_const, integral_const_mul] at hi
  change F * log r + F - r * G ≤ _ at hi
  have hrG : r * G = F := div_mul_cancel₀ F hGz
  rw [hrG, add_sub_cancel_right] at hi
  exact hi

/-- Each individual KL summand is integrable under the total nonnegative budget. -/
theorem kl_summand_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p q : Ω → Law α)
    (hp : ∀ a, Measurable (fun s => (p s).mass a))
    (hq : ∀ a, Measurable (fun s => (q s).mass a))
    (hac : ∀ s, absoluteContinuous (p s).mass (q s).mass)
    (hK : Integrable (fun s => kl (p s).mass (q s).mass) μ) (a : α) :
    Integrable (fun s => (p s).mass a * log ((p s).mass a / (q s).mass a)) μ := by
  have hlower (s : Ω) (b : α) : -1 ≤ (p s).mass b * log ((p s).mass b / (q s).mass b) := by
    have h := mul_log_div_lower ((p s).nonneg b) ((q s).nonneg b) (hac s b)
    have hq1 := (q s).mass_le_one b
    linarith [(p s).nonneg b]
  have hbound (s : Ω) : |(p s).mass a * log ((p s).mass a / (q s).mass a)| ≤
      kl (p s).mass (q s).mass + (Fintype.card α : ℝ) + 1 := by
    have hK0 := kl_nonneg (p s).nonneg (q s).nonneg (p s).sum_eq_one (q s).sum_eq_one (hac s)
    have hsum := Finset.single_le_sum
      (f := fun b => (p s).mass b * log ((p s).mass b / (q s).mass b) + 1)
      (fun b (_ : b ∈ (univ : Finset α)) => by linarith [hlower s b]) (mem_univ a)
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
    change (p s).mass a * log ((p s).mass a / (q s).mass a) + 1 ≤
      kl (p s).mass (q s).mass + (Fintype.card α : ℝ) at hsum
    rw [abs_le]
    constructor <;> linarith [hlower s a, Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
  apply ((hK.add (integrable_const (Fintype.card α : ℝ))).add (integrable_const (1 : ℝ))).mono'
  · exact ((hp a).mul (((hp a).div (hq a)).log)).aestronglyMeasurable
  · exact Eventually.of_forall (fun s => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound s)

/-- Relative entropy can only decrease when mixing over the initial space. -/
theorem kl_mixed_law_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p q : Ω → Law α)
    (hp : ∀ a, Measurable (fun s => (p s).mass a))
    (hq : ∀ a, Measurable (fun s => (q s).mass a))
    (hac : ∀ s, absoluteContinuous (p s).mass (q s).mass)
    (hK : Integrable (fun s => kl (p s).mass (q s).mass) μ) :
    kl (mixedLaw μ p hp).mass (mixedLaw μ q hq).mass ≤
      ∫ s, kl (p s).mass (q s).mass ∂μ := by
  have hterm (a : α) := integral_log_sum μ
    (law_atom_integrable μ p hp a) (law_atom_integrable μ q hq a)
    (fun s => (p s).nonneg a) (fun s => (q s).nonneg a) (fun s => hac s a)
    (kl_summand_integrable μ p q hp hq hac hK a)
  unfold kl mixedLaw
  calc
    _ ≤ ∑ a, ∫ s, (p s).mass a * log ((p s).mass a / (q s).mass a) ∂μ :=
      Finset.sum_le_sum (fun a _ => hterm a)
    _ = _ := (integral_finsetSum univ (fun a _ => kl_summand_integrable μ p q hp hq hac hK a)).symm

#print axioms mixed_absolute_continuous
#print axioms integral_log_sum
#print axioms kl_mixed_law_le
end LambertDigits.Probability
