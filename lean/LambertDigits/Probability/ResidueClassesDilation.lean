import LambertDigits.Probability.ResidueClassesComparison

/-! Finite absolute and one-sided dilation formulations for fixed residue classes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean absolute error over all dilations in the upper half. -/
def residueClassesDilationError (a : ℕ → E) (q : ℕ) (r : Fin q)
    (D : ℕ) (u : ℝ) (b : E) : ℝ :=
  (∑ d ∈ dilationFamily D (1 / 2),
    ‖residueClassesMean a q r ((D : ℝ) * u / d) - b‖) /
      ((dilationFamily D (1 / 2)).card : ℝ)

theorem residue_classes_dilation_error_nonneg (a : ℕ → E) (q : ℕ) (r : Fin q)
    (D : ℕ) (u : ℝ) (b : E) : 0 ≤ residueClassesDilationError a q r D u b := by
  unfold residueClassesDilationError
  positivity

/-- The absolute finite transfer, with actual cardinality normalization. -/
theorem residue_classes_dilation_abs_finite (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    (q : ℕ) (r : Fin q) {u : ℝ} {D : ℕ} {eta : ℝ}
    (hu : 2 * (q : ℝ) ≤ u) (hD : 0 < D) (heta0 : 0 < eta) (heta : eta ≤ 1 / 2) (b : E) :
    ‖residueClassesMean a q r u - b‖ ≤
      10 * eta + 12 * (q : ℝ) / u + residueClassesDilationError a q r D u b / eta := by
  let U := dilationFamily D eta
  let V := dilationFamily D (1 / 2)
  have hU : U.Nonempty := dilation_family_nonempty hD heta0 (by linarith)
  have hV : V.Nonempty := dilation_family_nonempty hD (by norm_num) (by norm_num)
  have hcardV : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have hUV : U ⊆ V := dilation_family_mono heta
  have hlocal : ∀ d ∈ U,
      ‖residueClassesMean a q r ((D : ℝ) * u / d) - residueClassesMean a q r u‖ ≤
        10 * eta + 12 * (q : ℝ) / u := by
    intro d hd
    have hd' := mem_Ioc.mp hd
    have hb0 : 0 ≤ (1 - eta) * (D : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hnear : (1 - eta) * (D : ℝ) ≤ d := (Nat.floor_lt hb0).mp hd'.1 |>.le
    exact residue_classes_mean_near_dilation a ha q r hu (Nat.cast_pos.mpr hD) heta0.le heta
      (by exact_mod_cast hd'.2) hnear
  have hmain := mean_abs_of_subfamily U V hUV hU
    (fun d => residueClassesMean a q r ((D : ℝ) * u / d)) (residueClassesMean a q r u) b
    (10 * eta + 12 * (q : ℝ) / u) hlocal
  have hVle : (V.card : ℝ) ≤ D := by
    dsimp [V, dilationFamily]
    simp only [Nat.card_Ioc]
    exact_mod_cast Nat.sub_le D _
  have hden : (V.card : ℝ) * eta ≤ U.card := by
    have hlow := dilation_family_card_lower (D := D) heta0.le (show eta ≤ 1 by linarith)
    change eta * D ≤ (U.card : ℝ) at hlow
    nlinarith [mul_le_mul_of_nonneg_left hVle heta0.le]
  have hsum : 0 ≤ ∑ d ∈ V, ‖residueClassesMean a q r ((D : ℝ) * u / d) - b‖ :=
    sum_nonneg (fun _ _ => norm_nonneg _)
  have herr : (∑ d ∈ V, ‖residueClassesMean a q r ((D : ℝ) * u / d) - b‖) / (U.card : ℝ) ≤
      residueClassesDilationError a q r D u b / eta := by
    unfold residueClassesDilationError
    rw [div_div]
    exact div_le_div_of_nonneg_left hsum (mul_pos hcardV heta0) hden
  linarith

/-- The real average over the family restricted in advance to the upper eta fraction. -/
def residueClassesDilationMean (a : ℕ → ℝ) (q : ℕ) (r : Fin q)
    (D : ℕ) (u eta : ℝ) : ℝ :=
  (∑ d ∈ dilationFamily D eta, residueClassesMean a q r ((D : ℝ) * u / d)) /
    ((dilationFamily D eta).card : ℝ)

/-- The finite one-sided transfer. The upper subfamily is part of the assumption. -/
theorem residue_classes_dilation_one_sided_finite (a : ℕ → ℝ) (ha : ∀ m, ‖a m‖ ≤ 1)
    (q : ℕ) (r : Fin q) {u : ℝ} {D : ℕ} {eta : ℝ}
    (hu : 2 * (q : ℝ) ≤ u) (hD : 0 < D) (heta0 : 0 < eta) (heta : eta ≤ 1 / 2) :
    residueClassesDilationMean a q r D u eta - 10 * eta - 12 * (q : ℝ) / u ≤
      residueClassesMean a q r u := by
  have hU := dilation_family_nonempty hD heta0 (show eta ≤ 1 by linarith)
  have hc : (0 : ℝ) < (dilationFamily D eta).card := by exact_mod_cast hU.card_pos
  have hlocal : ∀ d ∈ dilationFamily D eta,
      residueClassesMean a q r ((D : ℝ) * u / d) ≤
        residueClassesMean a q r u + 10 * eta + 12 * (q : ℝ) / u := by
    intro d hd
    have hd' := mem_Ioc.mp hd
    have hb0 : 0 ≤ (1 - eta) * (D : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hnear : (1 - eta) * (D : ℝ) ≤ d := (Nat.floor_lt hb0).mp hd'.1 |>.le
    have h := residue_classes_mean_near_dilation a ha q r hu (Nat.cast_pos.mpr hD) heta0.le heta
      (by exact_mod_cast hd'.2) hnear
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self (residueClassesMean a q r ((D : ℝ) * u / d) - residueClassesMean a q r u)]
  have hs : (∑ d ∈ dilationFamily D eta, residueClassesMean a q r ((D : ℝ) * u / d)) ≤
      ((dilationFamily D eta).card : ℝ) *
        (residueClassesMean a q r u + 10 * eta + 12 * (q : ℝ) / u) := by
    calc
      _ ≤ ∑ _d ∈ dilationFamily D eta,
          (residueClassesMean a q r u + 10 * eta + 12 * (q : ℝ) / u) := sum_le_sum hlocal
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hm : residueClassesDilationMean a q r D u eta ≤
      residueClassesMean a q r u + 10 * eta + 12 * (q : ℝ) / u := by
    unfold residueClassesDilationMean
    apply (div_le_iff₀ hc).mpr
    simpa only [mul_comm] using hs
  linarith

/-- The averages restricted in advance stay in [-1,1] because their normalization is actual. -/
theorem residue_classes_dilation_mean_abs_le_one (a : ℕ → ℝ) (ha : ∀ m, ‖a m‖ ≤ 1)
    (q : ℕ) (r : Fin q) {D : ℕ} {u eta : ℝ}
    (hD : 0 < D) (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    |residueClassesDilationMean a q r D u eta| ≤ 1 := by
  have hU := dilation_family_nonempty hD heta0 heta1
  have hc : (0 : ℝ) < (dilationFamily D eta).card := by exact_mod_cast hU.card_pos
  have hb (d : ℕ) : |residueClassesMean a q r ((D : ℝ) * u / d)| ≤ 1 :=
    residue_classes_mean_norm a ha q r _
  unfold residueClassesDilationMean
  rw [abs_div, abs_of_pos hc]
  calc
    _ ≤ (∑ d ∈ dilationFamily D eta, |residueClassesMean a q r ((D : ℝ) * u / d)|) /
        ((dilationFamily D eta).card : ℝ) := by
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
    _ ≤ (∑ _d ∈ dilationFamily D eta, (1 : ℝ)) / ((dilationFamily D eta).card : ℝ) := by
      exact div_le_div_of_nonneg_right (sum_le_sum (fun d _ => hb d)) hc.le
    _ = 1 := by simp [hc.ne']

#print axioms residue_classes_dilation_abs_finite
#print axioms residue_classes_dilation_one_sided_finite
end LambertDigits.Probability
