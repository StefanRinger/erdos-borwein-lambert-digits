import LambertDigits.Rates.Pisot.Arithmetic.Parameters
import LambertDigits.Normality.Divergence.PisotMomentBound
import LambertDigits.Pisot.Transfer.AdditiveTruncation

/-! # The actual optimized source for bilateral Pisot recovery

The common source keeps the original uniform
residue-class mixture and uses the optimized dilation and modulus.
-/
noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Normality.Divergence LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ}

/-- The literal finite arithmetic source; the singleton totalizes scales
before the proved eventual nonempty range. -/
def recoverySourceSample (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    LambertDigits.Averages.Sample ℕ :=
  if h : 2 * (LambertDigits.Rates.Arithmetic.Q d Y : ℝ) ≤ multiplicativeN d padding Y then
    arithmeticSourceSample (multiplicativeN d padding Y) (LambertDigits.Rates.Arithmetic.Q d Y)
      (LambertDigits.Rates.Arithmetic.Q_pos d Y) h
  else LambertDigits.Averages.Sample.uniformOn {0} (by simp)

theorem four_modulus_le_sample_eventually (d : MStarDataDiv a) (padding : ℝ) :
    ∀ᶠ Y : ℕ in atTop,
      4 * (LambertDigits.Rates.Arithmetic.Q d Y : ℝ) ≤ multiplicativeN d padding Y := by
  filter_upwards [(LambertDigits.Rates.Arithmetic.Q_div_N_tendsto_zero d).eventually_le_const
      (by norm_num : (0 : ℝ) < 1/4),
    (LambertDigits.Rates.Arithmetic.N_tendsto d).eventually_gt_atTop 0] with Y hQ hN
  have h := (div_le_iff₀ hN).mp hQ
  change 4*(LambertDigits.Rates.Arithmetic.Q d Y : ℝ) ≤ LambertDigits.Rates.Arithmetic.N d Y
  linarith

/-- The source is eventually exactly the original residue mixture. -/
theorem recoverySourceSample_eventually (d : MStarDataDiv a) (padding : ℝ) :
    ∀ᶠ Y : ℕ in atTop,
      (recoverySourceSample d padding Y).s = LambertDigits.Arithmetic.Model.sample (multiplicativeN d padding Y : ℝ) ∧
      (recoverySourceSample d padding Y).w =
        LambertDigits.Arithmetic.Model.pointMass (multiplicativeN d padding Y : ℝ) (LambertDigits.Rates.Arithmetic.Q d Y) := by
  filter_upwards [four_modulus_le_sample_eventually d padding] with Y hQ
  have hQ2 : 2 * (LambertDigits.Rates.Arithmetic.Q d Y : ℝ) ≤ multiplicativeN d padding Y := by
    have := Nat.cast_nonneg (α := ℝ) (LambertDigits.Rates.Arithmetic.Q d Y)
    linarith
  simp only [recoverySourceSample, dif_pos hQ2, arithmeticSourceSample, and_self]

/-- Every retained ceiling site stays below the actual common source cutoff. -/
theorem recovery_source_geometry_eventually (d : MStarDataDiv a) (padding : ℝ) :
    ∀ᶠ Y : ℕ in atTop,
      2 * multiplicativeEll d padding Y ≤ multiplicativeN d padding Y ∧
      ∀ e ∈ dilations (multiplicativeD d padding Y),
      ∀ n ∈ LambertDigits.Arithmetic.Model.sample (multiplicativeN d padding Y : ℝ),
        LambertDigits.Arithmetic.Model.coverIndex e n ≤ multiplicativeN d padding Y := by
  filter_upwards [(LambertDigits.Rates.Arithmetic.D_tendsto d).eventually_ge_atTop 4,
    d.wordLengthNat_div_scale_tendsto_zero.eventually_le_const
      (by norm_num : (0 : ℝ) < 1/2), eventually_gt_atTop (0 : ℕ)] with Y hD hL hY
  have hy : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have hell := (div_le_iff₀ hy).mp hL
  refine ⟨?_, ?_⟩
  · have hh : 2*d.wordLengthNat Y ≤ Y := by exact_mod_cast (show 2*(d.wordLengthNat Y : ℝ) ≤ Y by linarith)
    exact hh.trans (LambertDigits.Rates.Arithmetic.Y_le_N d Y)
  · intro e he n hn
    have he2 : 2 ≤ e := by
      have := (mem_Ioc.mp he).1
      change LambertDigits.Rates.Arithmetic.D d Y / 2 < e at this
      omega
    have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0<e by omega)
    have he2r : (2 : ℝ) ≤ e := by exact_mod_cast he2
    have hnhi : (n : ℝ) ≤ 2*(multiplicativeN d padding Y : ℝ) :=
      (show (n : ℝ) ≤ ⌊2*(multiplicativeN d padding Y : ℝ)⌋₊ from by
        exact_mod_cast (mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ he0).mpr
      (hnhi.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (multiplicativeN d padding Y)]))

end LambertDigits.Rates.Pisot.Arithmetic
