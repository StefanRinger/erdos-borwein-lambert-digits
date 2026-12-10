import LambertDigits.Foundations.Canonical.Poisson_Hits.PositionsWindow
import LambertDigits.Additive.Model.TamePoissonFamily

/-! # Centered actual source positions and absolute removal of dilation

A physical window of width 2*r*H starting at r*x has center
ceil(n/a)+x+H. This fixed time shift remains within the existing position
budget. The norm is taken for each dilation word before averaging over
the full half-word family.
-/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.PartiallyActiveWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

def centeredSourceMean (C : ℕ) (Y : ℝ) (H : ℕ) (f : ℕ → ℂ) (a : ℕ) : ℂ :=
  (∑ x : {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)},
    ∑ n ∈ probe Y, (totalWeight Y n : ℂ) * f (coverIndex a n + x.val + H)) /
      ((ell Y - 2 * H - LambertDigits.Additive.Model.TameParameters.x0 C Y : ℕ) : ℂ)

theorem centered_source_mean_near (C : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hN : 2 * (Q Y : ℝ) ≤ N Y) (H : ℕ)
    (hX : LambertDigits.Additive.Model.TameParameters.x0 C Y < ell Y - 2 * H)
    {a : ℕ} (ha : 0 < a) (haD : a ≤ D Y) :
    ‖centeredSourceMean C Y H f a - LambertDigits.Digits.Laws.scaleMean f (N Y / a)‖ ≤
      positionsErrorFull Y := by
  let X := {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)}
  letI : Fintype X := inferInstanceAs
    (Fintype {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)})
  have hc : 0 < Fintype.card X := by
    simpa only [X, Fintype.card_coe, Nat.card_Ioc] using Nat.sub_pos_of_lt hX
  have hpoint (x : X) :
      ‖(∑ n ∈ probe Y, (totalWeight Y n : ℂ) * f (coverIndex a n + x.val + H)) -
        LambertDigits.Digits.Laws.scaleMean f (N Y / a)‖ ≤ positionsErrorFull Y := by
    have hx : x.val + H ≤ ell Y := by
      have hh := mem_Ioc.mp x.property
      omega
    have hh := norm_sampleShift_sub_scaleMean_le f hf hY hN ha haD (x.val + H)
    simp only [← Nat.add_assoc] at hh
    apply hh.trans
    unfold positionsErrorFull
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (by linarith)
    have hxr : ((x.val + H : ℕ) : ℝ) ≤ ell Y := by exact_mod_cast hx
    linarith
  have hj := norm_finite_mean_sub_le hc
    (fun x : X => ∑ n ∈ probe Y,
      (totalWeight Y n : ℂ) * f (coverIndex a n + x.val + H))
    (LambertDigits.Digits.Laws.scaleMean f (N Y / a))
  have hmean : (∑ x : X,
      ‖(∑ n ∈ probe Y, (totalWeight Y n : ℂ) * f (coverIndex a n + x.val + H)) -
        LambertDigits.Digits.Laws.scaleMean f (N Y / a)‖) / (Fintype.card X : ℝ) ≤ positionsErrorFull Y := by
    apply (div_le_iff₀ (by exact_mod_cast hc : (0 : ℝ) < Fintype.card X)).mpr
    exact (sum_le_sum (fun x _ => hpoint x)).trans_eq (by simp [mul_comm])
  simpa only [centeredSourceMean, X, Fintype.card_coe, Nat.card_Ioc] using hj.trans hmean

def centeredSourceError (C : ℕ) (Y : ℝ) (H : ℕ) (f : ℕ → ℂ) (b : ℂ) : ℝ :=
  (∑ a : {a // a ∈ words Y (1 / 2)}, ‖centeredSourceMean C Y H f a.val - b‖) /
    M Y (1 / 2)

theorem centeredSourceError_nonneg (C : ℕ) (Y : ℝ) (H : ℕ) (f : ℕ → ℂ) (b : ℂ) :
    0 ≤ centeredSourceError C Y H f b :=
  div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

theorem dilation_error_le_centered_source_error (C : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 2 * (Q Y : ℝ) ≤ N Y) (H : ℕ)
    (hX : LambertDigits.Additive.Model.TameParameters.x0 C Y < ell Y - 2 * H) (b : ℂ) :
    LambertDigits.Probability.dilationError f (D Y) Y b ≤
      centeredSourceError C Y H f b + positionsErrorFull Y := by
  rw [kernel_dilation_error_eq f (by linarith)]
  have hM : (M Y (1 / 2) : ℝ) ≠ 0 := by
    exact_mod_cast (M_pos Y (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).ne'
  calc
    _ ≤ (∑ a : {a // a ∈ words Y (1 / 2)},
        (‖centeredSourceMean C Y H f a.val - b‖ + positionsErrorFull Y)) / M Y (1 / 2) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro a ha
      have hp := centered_source_mean_near C f hf hY hN H hX
        (dilations_pos a.property) (dilations_le a.property)
      have ht := norm_sub_le_norm_sub_add_norm_sub
        (LambertDigits.Digits.Laws.scaleMean f (N Y / a.val)) (centeredSourceMean C Y H f a.val) b
      rw [norm_sub_rev] at hp
      linarith
    _ = _ := by
      simp only [centeredSourceError, sum_add_distrib, sum_const, card_univ,
        Fintype.card_coe, nsmul_eq_mul, add_div]
      change _ + (M Y (1 / 2) : ℝ) * positionsErrorFull Y / M Y (1 / 2) = _
      rw [mul_div_cancel_left₀ _ hM]

theorem centered_dilatations_error_tendsto (C H : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (b : ℂ) {l : Filter ℝ} (hl : l ≤ atTop)
    (herror : Tendsto (fun Y => centeredSourceError C Y H f b) l (𝓝 0)) :
    Tendsto (fun Y => LambertDigits.Probability.dilationError f (D Y) Y b) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun Y => LambertDigits.Probability.dilation_error_nonneg _ _ _ _)
    _ (by simpa only [zero_add] using herror.add (positions_error_full_tendsto.mono_left hl))
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl,
    eventually_four_Q_le_N.filter_mono hl,
    (LambertDigits.Additive.Model.TameModel.poisson_window_width_eventually C (2 * H + 1)).filter_mono hl]
    with Y hY hN hwide
  exact dilation_error_le_centered_source_error C f hf hY
    (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) H (by omega) b

/-- Full dyadic scale mean, on exactly the same set of good scales. -/
theorem centered_source_scale_tendsto (C H : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (b : ℂ) (Ys : Set ℝ)
    (herror : Tendsto (fun Y => centeredSourceError C Y H f b) (atTop ⊓ 𝓟 Ys) (𝓝 0)) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean f) (atTop ⊓ 𝓟 Ys) (𝓝 b) :=
  undilation_on f hf Ys b (centered_dilatations_error_tendsto C H f hf b inf_le_left herror)

#print axioms centered_source_mean_near
#print axioms dilation_error_le_centered_source_error
#print axioms centered_source_scale_tendsto
end LambertDigits.NumberFields.Galois.PartiallyActiveWindowTransfer
