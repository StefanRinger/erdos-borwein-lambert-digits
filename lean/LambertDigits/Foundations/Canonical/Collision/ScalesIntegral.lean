import LambertDigits.Foundations.Canonical.Collision.ScalesBasis
import LambertDigits.Collision.ScalesParameter
import LambertDigits.Foundations.Canonical.Collision.ScalesLocal
import LambertDigits.Collision.ScalesSubstitution

/-!
# Logarithmic substitution and finite dilation transfer

For fixed `D,d`, the map
`Y ↦ D*Y/d` is a positive linear scaling. Logarithmic measure is invariant;
the change-of-variable prefactor cancels exactly against the weight `1/Y`.
In particular, no factor `D` appears.
-/
noncomputable section
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology Classical ENNReal
namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- The dilation mean for a fixed integer `D`. -/
def fixedDilationMean (G : ℝ → ℝ) (D : ℕ) (Y : ℝ) : ℝ :=
  (∑ d ∈ Finset.Ioc (D / 2) D, G ((D : ℝ) * Y / d)) /
    ((Finset.Ioc (D / 2) D).card : ℝ)

@[simp] theorem dilation_mean_eq_fixed (G : ℝ → ℝ) (Y : ℝ) :
    dilationMean G Y = fixedDilationMean G (LambertDigits.Arithmetic.Model.PaperParameter.D Y) Y := rfl

theorem fixed_dilation_mean_nonneg {G : ℝ → ℝ} (hG : ∀ u, 0 ≤ G u)
    (D : ℕ) (Y : ℝ) : 0 ≤ fixedDilationMean G D Y := by
  unfold fixedDilationMean
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => hG _)) (Nat.cast_nonneg _)

theorem measurable_fixed_dilation_mean {G : ℝ → ℝ} (hG : Measurable G) (D : ℕ) :
    Measurable (fixedDilationMean G D) := by
  unfold fixedDilationMean
  apply Measurable.div _ measurable_const
  exact Finset.measurable_sum _ (fun d _ =>
    hG.comp ((measurable_const.mul measurable_id).div_const (d : ℝ)))

/-- The full dilation family has scaling factors between one and two.
The inequalities account for integer halving. -/
theorem full_dilation_factor {D d : ℕ} (hd : d ∈ Finset.Ioc (D / 2) D) :
    0 < d ∧ 1 ≤ (D : ℝ) / d ∧ (D : ℝ) / d ≤ 2 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hd
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hD : (d : ℝ) ≤ D := by exact_mod_cast hhi
  have htwo : (D : ℝ) ≤ 2 * d := by
    have hn : D ≤ 2 * d := by omega
    exact_mod_cast hn
  exact ⟨hd0, (one_le_div hdr).mpr hD, (div_le_iff₀ hdr).mpr htwo⟩

/-- The finite normalization is preserved when interchanging the sum and
integral. Each fixed dilation factor is weighted exactly once. -/
theorem lintegral_fixed_dilation_mean {G : ℝ → ℝ} (hG : Measurable G)
    (hG0 : ∀ u, 0 ≤ G u) {D : ℕ} (hD : 0 < D) (A : Set ℝ) :
    (∫⁻ Y in A, ENNReal.ofReal (fixedDilationMean G D Y) ∂LambertDigits.Probability.logScalesMass) =
      (∑ d ∈ Finset.Ioc (D / 2) D,
        ∫⁻ Y in A, ENNReal.ofReal (G ((D : ℝ) * Y / d)) ∂LambertDigits.Probability.logScalesMass) /
          ENNReal.ofReal ((Finset.Ioc (D / 2) D).card : ℝ) := by
  have hcard : 0 < (Finset.Ioc (D / 2) D).card := by
    apply Finset.card_pos.mpr
    exact ⟨D, Finset.mem_Ioc.mpr ⟨Nat.div_lt_self hD (by decide), le_rfl⟩⟩
  have hcardR : (0 : ℝ) < (Finset.Ioc (D / 2) D).card := by exact_mod_cast hcard
  unfold fixedDilationMean
  simp_rw [ENNReal.ofReal_div_of_pos hcardR,
    ENNReal.ofReal_sum_of_nonneg (fun d hd => hG0 _), div_eq_mul_inv]
  have hterm (d : ℕ) : Measurable (fun Y : ℝ => ENNReal.ofReal (G ((D : ℝ) * Y * (d : ℝ)⁻¹))) :=
    (hG.comp ((measurable_const.mul measurable_id).mul_const ((d : ℝ)⁻¹))).ennreal_ofReal
  have hsum : Measurable (fun Y : ℝ => ∑ d ∈ Finset.Ioc (D / 2) D,
      ENNReal.ofReal (G ((D : ℝ) * Y * (d : ℝ)⁻¹))) :=
    Finset.measurable_sum _ (fun d _ => hterm d)
  rw [lintegral_mul_const _ hsum, lintegral_finsetSum _ (fun d _ => hterm d)]

/-- In the logarithmic integral, each fixed dilation mean costs at most
one copy of the original interval. -/
theorem lintegral_fixed_dilation_mean_le {G : ℝ → ℝ} (hG : Measurable G)
    (hG0 : ∀ u, 0 ≤ G u) (D : ℕ) {a b A B : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hAa : A ≤ a) (hbB : 2 * b ≤ B) :
    (∫⁻ Y in Set.Ioc a b, ENNReal.ofReal (fixedDilationMean G D Y)
      ∂LambertDigits.Probability.logScalesMass) ≤
      ∫⁻ u in Set.Ioc A B, ENNReal.ofReal (G u) ∂LambertDigits.Probability.logScalesMass := by
  by_cases hD : D = 0
  · simp [hD, fixedDilationMean]
  have hD0 : 0 < D := Nat.pos_of_ne_zero hD
  rw [lintegral_fixed_dilation_mean hG hG0 hD0]
  have hterm (d : ℕ) (hd : d ∈ Finset.Ioc (D / 2) D) :
      (∫⁻ Y in Set.Ioc a b, ENNReal.ofReal (G ((D : ℝ) * Y / d))
        ∂LambertDigits.Probability.logScalesMass) ≤
      ∫⁻ u in Set.Ioc A B, ENNReal.ofReal (G u) ∂LambertDigits.Probability.logScalesMass := by
    obtain ⟨hd0, hc1, hc2⟩ := full_dilation_factor hd
    have hc0 : 0 < (D : ℝ) / d := lt_of_lt_of_le zero_lt_one hc1
    have heq (Y : ℝ) : (D : ℝ) * Y / d = ((D : ℝ) / d) * Y := by ring
    simp_rw [heq]
    rw [lintegral_log_mul hG hG0 hc0]
    apply lintegral_mono_set
    apply Set.Ioc_subset_Ioc
    · calc
        A ≤ a := hAa
        _ = 1 * a := by ring
        _ ≤ ((D : ℝ) / d) * a := mul_le_mul_of_nonneg_right hc1 ha0
    · exact (mul_le_mul_of_nonneg_right hc2 hb0).trans hbB
  have hcard : 0 < (Finset.Ioc (D / 2) D).card := by
    exact Finset.card_pos.mpr
      ⟨D, Finset.mem_Ioc.mpr ⟨Nat.div_lt_self hD0 (by decide), le_rfl⟩⟩
  have hc0 : ENNReal.ofReal ((Finset.Ioc (D / 2) D).card : ℝ) ≠ 0 := by
    apply ENNReal.ofReal_ne_zero_iff.mpr
    exact_mod_cast hcard
  calc
    _ ≤ (∑ _d ∈ Finset.Ioc (D / 2) D,
        ∫⁻ u in Set.Ioc A B, ENNReal.ofReal (G u) ∂LambertDigits.Probability.logScalesMass) /
          ENNReal.ofReal ((Finset.Ioc (D / 2) D).card : ℝ) :=
      ENNReal.div_le_div_right (Finset.sum_le_sum hterm) _
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, mul_comm, ENNReal.mul_div_cancel_right hc0 ENNReal.ofReal_ne_top]

/-- When `D(Y)` has two possible values, the sum of the two fixed means
dominates the variable mean pointwise. -/
theorem dilation_mean_le_two_fixed {G : ℝ → ℝ} (hG0 : ∀ u, 0 ≤ G u)
    {D₀ : ℕ} {Y : ℝ}
    (hD : LambertDigits.Arithmetic.Model.PaperParameter.D Y = D₀ ∨ LambertDigits.Arithmetic.Model.PaperParameter.D Y = D₀ + 1) :
    dilationMean G Y ≤ fixedDilationMean G D₀ Y +
      fixedDilationMean G (D₀ + 1) Y := by
  rw [dilation_mean_eq_fixed]
  rcases hD with hD | hD
  · rw [hD]
    exact le_add_of_nonneg_right (fixed_dilation_mean_nonneg hG0 _ _)
  · rw [hD]
    exact le_add_of_nonneg_left (fixed_dilation_mean_nonneg hG0 _ _)

/-- The exact finite transfer with factor two for two possible dilation
upper bounds; the factor does not depend on their magnitude. -/
theorem lintegral_dilation_mean_le_two {G : ℝ → ℝ} (hG : Measurable G)
    (hG0 : ∀ u, 0 ≤ G u) {a b A B : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hAa : A ≤ a) (hbB : 2 * b ≤ B) {D₀ : ℕ}
    (hD : ∀ Y ∈ Set.Ioc a b,
      LambertDigits.Arithmetic.Model.PaperParameter.D Y = D₀ ∨ LambertDigits.Arithmetic.Model.PaperParameter.D Y = D₀ + 1) :
    (∫⁻ Y in Set.Ioc a b, ENNReal.ofReal (dilationMean G Y) ∂LambertDigits.Probability.logScalesMass) ≤
      2 * ∫⁻ u in Set.Ioc A B, ENNReal.ofReal (G u) ∂LambertDigits.Probability.logScalesMass := by
  calc
    _ ≤ ∫⁻ Y in Set.Ioc a b, ENNReal.ofReal
        (fixedDilationMean G D₀ Y + fixedDilationMean G (D₀ + 1) Y)
          ∂LambertDigits.Probability.logScalesMass := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with Y hY
      exact ENNReal.ofReal_le_ofReal (dilation_mean_le_two_fixed hG0 (hD Y hY))
    _ = (∫⁻ Y in Set.Ioc a b, ENNReal.ofReal (fixedDilationMean G D₀ Y)
          ∂LambertDigits.Probability.logScalesMass) +
        ∫⁻ Y in Set.Ioc a b, ENNReal.ofReal (fixedDilationMean G (D₀ + 1) Y)
          ∂LambertDigits.Probability.logScalesMass := by
      simp_rw [ENNReal.ofReal_add (fixed_dilation_mean_nonneg hG0 _ _)
        (fixed_dilation_mean_nonneg hG0 _ _)]
      exact lintegral_add_left (measurable_fixed_dilation_mean hG D₀).ennreal_ofReal _
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (lintegral_fixed_dilation_mean_le hG hG0 D₀ ha0 hb0 hAa hbB)
        (lintegral_fixed_dilation_mean_le hG hG0 (D₀ + 1) ha0 hb0 hAa hbB)

/-- The images under all factors `1 ≤ D/d ≤ 2` eventually lie in the
original window `[sqrt X,X]`. -/
theorem paper_transfer_window :
    ∀ᶠ X : ℝ in atTop,
      0 ≤ X ^ (3 / 5 : ℝ) ∧ 0 ≤ X ^ (9 / 10 : ℝ) ∧
      Real.sqrt X ≤ X ^ (3 / 5 : ℝ) ∧ 2 * X ^ (9 / 10 : ℝ) ≤ X := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop 2]
    with X hX hpow
  have hX0 : 0 < X := by linarith
  refine ⟨Real.rpow_nonneg hX0.le _, Real.rpow_nonneg hX0.le _, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  · calc
      2 * X ^ (9 / 10 : ℝ) ≤ X ^ (1 / 10 : ℝ) * X ^ (9 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hX0.le _)
      _ = X := by rw [← Real.rpow_add hX0, show (1 / 10 + 9 / 10 : ℝ) = 1 by norm_num,
        Real.rpow_one]

/-- In the normalized window size, exactly the constant factor two remains. -/
theorem dilation_mean_window_le {G : ℝ → ℝ} (hG : Measurable G)
    (hG0 : ∀ u, 0 ≤ G u) :
    ∀ᶠ X : ℝ in atTop,
      LambertDigits.Probability.logScalesWindowMean (dilationMean G) X ≤
        2 * rootWindowMean G X := by
  filter_upwards [paperD_two_values, paper_transfer_window] with X hD hwin
  obtain ⟨D₀, hD⟩ := hD
  have h := lintegral_dilation_mean_le_two hG hG0 hwin.1 hwin.2.1
    hwin.2.2.1 hwin.2.2.2 hD
  unfold LambertDigits.Probability.logScalesWindowMean rootWindowMean
  exact (ENNReal.div_le_div_right h _).trans_eq (by rw [mul_div_assoc])

/-- The full scale mean vanishes as soon as the absolute original integral vanishes. -/
theorem dilation_mean_window_tendsto {G : ℝ → ℝ} (hG : Measurable G)
    (hG0 : ∀ u, 0 ≤ G u) (hroot : Tendsto (rootWindowMean G) atTop (𝓝 0)) :
    Tendsto (LambertDigits.Probability.logScalesWindowMean (dilationMean G)) atTop (𝓝 0) := by
  have htwo : Tendsto (fun X => (2 : ℝ≥0∞) * rootWindowMean G X) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hroot
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo
    (Eventually.of_forall (fun _ => bot_le)) (dilation_mean_window_le hG hG0)

/-- General transfer directly from the real, absolutely integrated deviation.
Local integrability remains visible in the general theorem; for the concrete
collision counts it is established in `ScalesLocal`. -/
theorem dilation_mean_window_tendsto_of_real {G : ℝ → ℝ} (hG : Measurable G)
    (hG0 : ∀ u, 0 ≤ G u)
    (hi : ∀ a b : ℝ, 1 ≤ a → IntegrableOn (fun u => G u / u) (Set.Icc a b))
    (hlim : Tendsto (fun X : ℝ =>
      (∫ u in Set.Icc (Real.sqrt X) X, G u / u) / Real.log X) atTop (𝓝 0)) :
    Tendsto (LambertDigits.Probability.logScalesWindowMean (dilationMean G)) atTop (𝓝 0) :=
  dilation_mean_window_tendsto hG hG0
    (root_window_mean_tendsto_of_real hG hG0 hi hlim)

end LambertDigits.Collision
