import LambertDigits.Normality.Divergence.ActiveScales
import LambertDigits.Pisot.Transfer.ActiveModelParameter

/-! literal real scale growth. Shared genuine real scale facts for
the corresponding statement/F.3. The arbitrary positive exponent proof is the existing active
eighth-power proof with its numerical threshold generalized from 688 to
86/epsilon; no modulus or scale definition changes.
-/
noncomputable section
open Finset Filter Real
open LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest, lem:Q (Lemmas F.9/the corresponding statement), the literal frame
modulus contains every positive dilation at most D, in particular D itself.
-/
theorem dilationLeFrameModulus (D : ℕ) : D ≤ LambertDigits.Foundations.Entropy.frameworkModulus D := by
  by_cases hD : D = 0
  · simp only [hD, Nat.zero_le]
  have hdiv : D ∣ LambertDigits.Arithmetic.Model.divisorModulus D :=
    LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hframe : D ∣ LambertDigits.Foundations.Entropy.frameworkModulus D := dvd_mul_of_dvd_left hdiv _
  exact Nat.le_of_dvd (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hframe

/-- Paper: lem:rest, lem:Frest (Lemmas F.3/the corresponding statement), the literal
active frame modulus is below every positive power of the real sample size.
-/
theorem realActiveFrameModulusLeRpow {a : ℕ} (d : MStarDataDiv a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤ d.activeSampleSize Y ^ ε := by
  let f := primeIndicator d.P₀
  have hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f := d.activeIndicator_divergence
  have hpow := LambertDigits.Pisot.Transfer.exp_half_div_pow_tendsto (LambertDigits.Pisot.Transfer.active_mass_tendsto_at_top hdiv) 13
  filter_upwards [LambertDigits.Pisot.Transfer.eventually_active_mass_le_two_log_log f,
    (LambertDigits.Pisot.Transfer.active_nu_tendsto hdiv).eventually_ge_atTop 1,
    hpow.eventually_ge_atTop (86 / ε),
    eventually_gt_atTop (1 : ℝ)] with Y hA hnu hexp hY
  have hA0 : 0 < LambertDigits.Pisot.Transfer.activeMass f Y :=
    lt_of_lt_of_le (by norm_num) (LambertDigits.Pisot.Transfer.active_mass_ge_two f Y)
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hN0 := LambertDigits.Pisot.Transfer.active_n_pos f hY0
  have hexp' : (86 / ε) * LambertDigits.Pisot.Transfer.activeMass f Y ^ (13 : ℕ) ≤
      exp (LambertDigits.Pisot.Transfer.activeMass f Y / 2) :=
    (le_div_iff₀ (pow_pos hA0 13)).mp hexp
  have hexplog : exp (LambertDigits.Pisot.Transfer.activeMass f Y / 2) ≤ log Y := by
    calc
      _ ≤ exp (log (log Y)) := exp_le_exp.mpr (by linarith)
      _ = _ := exp_log (log_pos hY)
  have hlogYN : log Y ≤ log (LambertDigits.Pisot.Transfer.activeN f Y) :=
    log_le_log hY0 (LambertDigits.Pisot.Transfer.y_le_active_n f hY0.le)
  have hbound : 86 * LambertDigits.Pisot.Transfer.activeMass f Y ^ (13 : ℕ) ≤
      ε * log (LambertDigits.Pisot.Transfer.activeN f Y) := by
    calc
      _ = ε * ((86 / ε) * LambertDigits.Pisot.Transfer.activeMass f Y ^ (13 : ℕ)) := by
        field_simp [hε.ne']
      _ ≤ ε * exp (LambertDigits.Pisot.Transfer.activeMass f Y / 2) :=
        mul_le_mul_of_nonneg_left hexp' hε.le
      _ ≤ ε * log Y := mul_le_mul_of_nonneg_left hexplog hε.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogYN hε.le
  have hQ0 : (0 : ℝ) < LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Pisot.Transfer.activeD f Y) := by
    exact_mod_cast LambertDigits.Foundations.Entropy.framework_modulus_pos (LambertDigits.Pisot.Transfer.activeD f Y)
  change (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Pisot.Transfer.activeD f Y) : ℝ) ≤ LambertDigits.Pisot.Transfer.activeN f Y ^ ε
  apply (log_le_log_iff hQ0 (rpow_pos_of_pos hN0 _)).mp
  rw [log_rpow hN0]
  exact (LambertDigits.Pisot.Transfer.log_active_modulus_le hnu).trans hbound

/-- Paper: lem:Frest, lem:Q (Lemmas F.9/the corresponding statement), the actual active
dilation is below every positive power of the unchanged real sample size.
-/
theorem realActiveDilationLeRpow {a : ℕ} (d : MStarDataDiv a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, (d.activeDilation Y : ℝ) ≤ d.activeSampleSize Y ^ ε := by
  filter_upwards [realActiveFrameModulusLeRpow d ε hε] with Y hQ
  have hD : (d.activeDilation Y : ℝ) ≤
      LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) := by
    exact_mod_cast dilationLeFrameModulus (d.activeDilation Y)
  exact hD.trans hQ

/-- Paper: lem:Frest, lem:Q (Lemmas F.9/the corresponding statement), the literal additive
dilation satisfies the same arbitrary-power bound over all real scales.
-/
theorem realAdditiveDilationLeRpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) ≤
      LambertDigits.Arithmetic.Model.PaperParameter.N Y ^ ε := by
  filter_upwards [LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_le_n_rpow ε hε] with Y hQ
  have hD : (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) ≤
      LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y) := by
    exact_mod_cast dilationLeFrameModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y)
  exact hD.trans hQ

/-- Paper: lem:Frest (Lemma F.3), taking the integer floor in D
loses at most half the exponential parameter once that parameter exceeds two. -/
theorem logFloorExpLower {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ log (⌊exp x⌋₊ : ℝ) := by
  have hu : 2 ≤ exp (x / 2) := by
    calc
      2 ≤ x / 2 + 1 := by linarith
      _ ≤ exp (x / 2) := add_one_le_exp _
  have he : exp x = exp (x / 2) * exp (x / 2) := by
    rw [← exp_add]
    congr 1
    ring
  have hgap : exp (x / 2) + 1 ≤ exp x := by
    rw [he]
    nlinarith
  have hf := Nat.lt_floor_add_one (exp x)
  have hbound : exp (x / 2) ≤ (⌊exp x⌋₊ : ℝ) := by linarith
  have hh := log_le_log (exp_pos (x / 2)) hbound
  simpa only [log_exp] using hh

/-- Paper: lem:Frest (Lemma F.3), a generic real-scale logarithmic
lower bound for exactly the prescribed floor(exp(sqrt nu)). -/
theorem logFloorExpSqrtEventually {α : Type*} {l : Filter α}
    (ν : α → ℝ) (hν : Tendsto ν l atTop) :
    ∀ᶠ x in l, sqrt (ν x) / 2 ≤ log (⌊exp (sqrt (ν x))⌋₊ : ℝ) := by
  filter_upwards [(tendsto_sqrt_atTop.comp hν).eventually_ge_atTop 2] with x hx
  exact logFloorExpLower hx

/-- Paper: lem:Frest (Lemma F.3), the actual active dilation has
the required logarithmic lower bound through all real scales. -/
theorem realActiveLogDilationLower {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop, sqrt (d.activeNu Y) / 2 ≤ log (d.activeDilation Y : ℝ) := by
  simpa only [d.activeDilation_eq] using
    logFloorExpSqrtEventually d.activeNu d.activeNu_tendsto

/-- Paper: lem:Frest (Lemma F.3), the true additive dilation has
the same lower bound with nu=log(log(log Y)), still over real Y. -/
theorem realAdditiveLogDilationLower :
    ∀ᶠ Y : ℝ in atTop, sqrt (LambertDigits.Arithmetic.Model.PaperParameter.nu Y) / 2 ≤
      log (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) := by
  simpa only [LambertDigits.Arithmetic.Model.PaperParameter.D] using
    logFloorExpSqrtEventually LambertDigits.Arithmetic.Model.PaperParameter.nu LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto

end LambertDigits.Foundations.Analytic
