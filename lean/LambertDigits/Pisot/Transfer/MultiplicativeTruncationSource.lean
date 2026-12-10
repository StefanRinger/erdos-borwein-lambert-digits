import LambertDigits.Pisot.Transfer.MultiplicativeTruncationClass
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticModel
import LambertDigits.Pisot.Transfer.AdditiveTruncation

/-! # The literal arithmetic sample for the fractional bilateral cut -/

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

theorem eventually_four_multiplicative_modulus_le :
    ∀ᶠ Y : ℕ in atTop,
      4 * (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y) : ℝ) ≤ multiplicativeN Y := by
  filter_upwards [multiplicative_modulus_div_n_tendsto.eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 4), multiplicative_n_tendsto.eventually_gt_atTop 0]
    with Y hQ hN
  have hh := (div_le_iff₀ hN).mp hQ
  linarith

def multiplicativeArithmeticSourceSample (Y : ℕ) : LambertDigits.Averages.Sample ℕ :=
  if h : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y) : ℝ) ≤ multiplicativeN Y then
    arithmeticSourceSample (multiplicativeN Y) (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y))
      (LambertDigits.Foundations.Entropy.framework_modulus_pos _) h
  else LambertDigits.Averages.Sample.uniformOn {0} (by simp)

theorem eventually_multiplicativeArithmeticSourceSample :
    ∀ᶠ Y : ℕ in atTop,
      (multiplicativeArithmeticSourceSample Y).s = LambertDigits.Arithmetic.Model.sample (multiplicativeN Y) ∧
      (multiplicativeArithmeticSourceSample Y).w =
        LambertDigits.Arithmetic.Model.pointMass (multiplicativeN Y) (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y)) := by
  filter_upwards [eventually_four_multiplicative_modulus_le] with Y hQ
  have hQ2 : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y) : ℝ) ≤ multiplicativeN Y := by
    have hQ0 : (0 : ℝ) ≤ LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y) := Nat.cast_nonneg _
    linarith
  simp only [multiplicativeArithmeticSourceSample, dif_pos hQ2, arithmeticSourceSample, and_self]

theorem eventually_multiplicative_cut_lengths {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, multiplicativeEll Y + 2 * multiplicativeH η c Y + 2 ≤ Y := by
  have hsmall : Tendsto (fun Y : ℕ => multiplicativeLambda Y ^ (2 : ℕ) / Y)
      atTop (𝓝 0) := LambertDigits.Arithmetic.Model.PaperParameter.lambda_sq_div_Y_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_multiplicative_read_length hη hc,
    hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (1 : ℕ)]
    with Y hlen hratio hY
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hh := (div_le_iff₀ hY0).mp hratio
  have hle : ((multiplicativeEll Y + 2 * multiplicativeH η c Y + 2 : ℕ) : ℝ) ≤ Y := by linarith
  exact_mod_cast hle

theorem multiplicative_actual_ceiling_bounds {Y d n : ℕ}
    (hd : d ∈ LambertDigits.Foundations.Entropy.dilations (multiplicativeD Y))
    (hn : n ∈ LambertDigits.Arithmetic.Model.sample (multiplicativeN Y)) :
    (Y : ℝ) < LambertDigits.Arithmetic.Model.coverIndex d n ∧ (LambertDigits.Arithmetic.Model.coverIndex d n : ℝ) < 4 * Y + 1 := by
  have hd0 := LambertDigits.Foundations.Entropy.dilatation_pos hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdD : (d : ℝ) ≤ multiplicativeD Y := by exact_mod_cast LambertDigits.Foundations.Entropy.dilatation_le hd
  have hD2 : multiplicativeD Y ≤ 2 * d := by
    have hmem := (mem_Ioc.mp hd).1
    omega
  have hD2R : (multiplicativeD Y : ℝ) ≤ 2 * d := by exact_mod_cast hD2
  have hnlo : (multiplicativeN Y : ℝ) < n := Nat.lt_of_floor_lt (mem_Ioc.mp hn).1
  have hnhi : (n : ℝ) ≤ 2 * multiplicativeN Y :=
    (show (n : ℝ) ≤ ⌊2 * (multiplicativeN Y : ℝ)⌋₊ from by exact_mod_cast (mem_Ioc.mp hn).2).trans
      (Nat.floor_le (by positivity))
  have hlow : (Y : ℝ) < (n : ℝ) / d := by
    apply (lt_div_iff₀ hdR).mpr
    have hm := mul_le_mul_of_nonneg_left hdD (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)
    simp only [multiplicativeN, Nat.cast_mul] at hnlo
    nlinarith
  have hhigh : (n : ℝ) / d ≤ 4 * Y := by
    apply (div_le_iff₀ hdR).mpr
    have hm := mul_le_mul_of_nonneg_right hD2R (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)
    simp only [multiplicativeN, Nat.cast_mul] at hnhi
    nlinarith
  have hceil := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hdR.le)
  change (LambertDigits.Arithmetic.Model.coverIndex d n : ℝ) < (n : ℝ) / d + 1 at hceil
  exact ⟨hlow.trans_le (Nat.le_ceil _), by linarith⟩

theorem eventually_multiplicative_commonCut_source_bounds {η c : ℝ}
    (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop,
      2 * multiplicativeEll Y ≤ multiplicativeN Y ∧
      ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (multiplicativeD Y),
        ∀ n ∈ LambertDigits.Arithmetic.Model.sample (multiplicativeN Y),
          multiplicativeH η c Y < LambertDigits.Arithmetic.Model.coverIndex d n ∧
          LambertDigits.Arithmetic.Model.coverIndex d n ≤ multiplicativeN Y := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), multiplicative_d_tendsto.eventually_ge_atTop 5,
    eventually_multiplicative_cut_lengths hη hc] with Y hY hD hlen
  constructor
  · dsimp [multiplicativeN]
    nlinarith
  · intro d hd n hn
    obtain ⟨hlo, hhi⟩ := multiplicative_actual_ceiling_bounds hd hn
    have hloN : Y < LambertDigits.Arithmetic.Model.coverIndex d n := by exact_mod_cast hlo
    have hhiN : LambertDigits.Arithmetic.Model.coverIndex d n < 4 * Y + 1 := by exact_mod_cast hhi
    constructor
    · omega
    · dsimp [multiplicativeN]
      nlinarith

theorem fractional_prefix_pointwise_le_square {u : ℕ → ℤ} {η C : ℝ}
    (hC : 0 ≤ C)
    (hprefix : ∀ X : ℕ, 0 < X → (∑ n ∈ Ioc 0 X, |(u n : ℝ)| ^ η) ≤ C * X * (1 + Real.log X))
    (n : ℕ) (hn : 0 < n) : |(u n : ℝ)| ^ η ≤ C * (n : ℝ) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∑ j ∈ Ioc 0 n, |(u j : ℝ)| ^ η :=
      single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (mem_Ioc.mpr ⟨hn, le_rfl⟩)
    _ ≤ C * n * (1 + Real.log n) := hprefix n hn
    _ ≤ _ := by
      have hlog := Real.log_le_sub_one_of_pos hnR
      calc
        _ ≤ C * n * (n : ℝ) := mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg hC hnR.le)
        _ = _ := by ring

theorem zeroExtendedCoefficient_fractional (u : ℕ → ℤ) {η : ℝ} (hη : 0 < η) (j : ℤ) :
    |zeroExtendedCoefficient (fun n => (u n : ℝ)) j| ^ η =
      |zeroExtendedCoefficient (fun n => |(u n : ℝ)| ^ η) j| := by
  by_cases hj : 0 < j
  · simp only [zeroExtendedCoefficient, if_pos hj,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  · simp only [zeroExtendedCoefficient, if_neg hj, abs_zero, Real.zero_rpow hη.ne']

def multiplicativeSourceMoment (C : ℝ) (Y : ℕ) : ℝ :=
  8 * C * (multiplicativeD Y : ℝ) * (1 + Real.log (4 * (multiplicativeN Y : ℝ)))

/-- The full signed shift window uses the actual two-stage arithmetic
law, by the previously proved ceiling-fiber estimate. -/
theorem multiplicative_source_fractional_shift_moment_le {u : ℕ → ℤ} {η C : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C)
    (hprefix : ∀ X : ℕ, 0 < X → (∑ n ∈ Ioc 0 X, |(u n : ℝ)| ^ η) ≤ C * X * (1 + Real.log X))
    {Y d : ℕ} {j : ℤ} (hN : 0 < multiplicativeN Y) (hd : 0 < d) (hdD : d ≤ multiplicativeD Y)
    (hQ : 4 * (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y) : ℝ) ≤ multiplicativeN Y)
    (hj : |(j : ℝ)| ≤ multiplicativeN Y) :
    ∑ n ∈ LambertDigits.Arithmetic.Model.sample (multiplicativeN Y),
      LambertDigits.Arithmetic.Model.pointMass (multiplicativeN Y) (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y)) n *
        |zeroExtendedCoefficient (fun m => (u m : ℝ)) ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)| ^ η ≤
      multiplicativeSourceMoment C Y := by
  have hN0 : (0 : ℝ) < multiplicativeN Y := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ multiplicativeN Y := by exact_mod_cast hN
  have hfour : ⌊4 * (multiplicativeN Y : ℝ)⌋₊ = 4 * multiplicativeN Y := by
    rw [show 4 * (multiplicativeN Y : ℝ) = ((4 * multiplicativeN Y : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast]
  have hlog : 0 ≤ 1 + Real.log (4 * (multiplicativeN Y : ℝ)) := by
    have hh := Real.log_nonneg (show (1 : ℝ) ≤ 4 * multiplicativeN Y by linarith)
    linarith
  have hp := sum_zeroExtended_shift_le (LambertDigits.Arithmetic.Model.sample (multiplicativeN Y)) hd j
    (fun m => |(u m : ℝ)| ^ η)
    (LambertDigits.Arithmetic.Model.pointMass (multiplicativeN Y) (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y)))
    (a := 2 / multiplicativeN Y) (by positivity)
    (fun n _ => point_mass_le_two_div (LambertDigits.Foundations.Entropy.framework_modulus_pos _) hQ n)
    (fun n hn hpos => shiftedCeiling_le_four_N hN1 hd hn (abs_le.mp hj).2 hpos)
  have hsets : Icc 1 (4 * multiplicativeN Y) = Ioc 0 (4 * multiplicativeN Y) := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  simp only [hfour, hsets, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hp
  calc
    _ = ∑ n ∈ LambertDigits.Arithmetic.Model.sample (multiplicativeN Y),
        LambertDigits.Arithmetic.Model.pointMass (multiplicativeN Y) (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y)) n *
        |zeroExtendedCoefficient (fun m => |(u m : ℝ)| ^ η) ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)| := by
      simp only [zeroExtendedCoefficient_fractional u hη]
    _ ≤ (d : ℝ) * (2 / multiplicativeN Y) *
        ∑ m ∈ Ioc 0 (4 * multiplicativeN Y), |(u m : ℝ)| ^ η := hp
    _ ≤ (d : ℝ) * (2 / multiplicativeN Y) *
        (C * (4 * multiplicativeN Y : ℕ) * (1 + Real.log (4 * multiplicativeN Y : ℕ))) :=
      mul_le_mul_of_nonneg_left (hprefix _ (by omega)) (by positivity)
    _ = 8 * C * (d : ℝ) * (1 + Real.log (4 * (multiplicativeN Y : ℝ))) := by
      push_cast
      field_simp
      <;> ring
    _ ≤ _ := by
      have hdR : (d : ℝ) ≤ multiplicativeD Y := by exact_mod_cast hdD
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdR (by positivity)) hlog

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicative_commonCut_source_bounds
#print axioms LambertDigits.Pisot.Transfer.multiplicative_source_fractional_shift_moment_le
