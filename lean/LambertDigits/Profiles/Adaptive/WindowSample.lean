import LambertDigits.Profiles.Adaptive.WindowTotalVariation
import LambertDigits.Profiles.Adaptive.PrimeSubsetSecondMoment
import LambertDigits.Arithmetic.Model.ModulusBounds

/-! # Exact point masses of the literal shifted source -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Averages LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)
set_option backward.isDefEq.respectTransparency false

def sourceSample (Y : ℝ) (hY : 2 ≤ Y) : Sample ℕ :=
  Sample.uniformOn (source Y) (sourceNonempty hY)

def lengthConstant (B : ℕ) : ℝ := 5 / log (B : ℝ) + 1

/-- Paper: lem:window (Lemma F.31(b)), the actual shifted source.
-/
theorem lengthConstantPos {B : ℕ} (hB : 2 ≤ B) : 0 < lengthConstant B := by
  have hBreal : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hlog : 0 < log (B : ℝ) := log_pos hBreal
  dsimp only [lengthConstant]
  positivity

/-- Paper: lem:window (Lemma F.31(b)), the actual shifted source.
-/
theorem lengthLinearBound {B : ℕ} (hB : 2 ≤ B) {Y : ℝ} (hlam : 1 ≤ lambda Y) :
    (length B Y : ℝ) ≤ lengthConstant B * lambda Y := by
  have hBreal : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hlog : 0 < log (B : ℝ) := log_pos hBreal
  have hceil : (length B Y : ℝ) < 5 * lambda Y / log (B : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  dsimp only [lengthConstant]
  have heq : 5 * lambda Y / log (B : ℝ) = (5 / log (B : ℝ)) * lambda Y := by ring
  rw [heq] at hceil
  nlinarith

/-- Paper: lem:window (Lemma F.31(b)), the actual shifted source.
-/
theorem lengthLeScaleEventually {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, (length B Y : ℝ) ≤ Y := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop (lengthConstant B),
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_sq_div_Y_tendsto.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ)] with Y hlam hC hratio hY
  have hK := lengthLinearBound hB hlam
  have hmul := mul_le_mul_of_nonneg_right hC (show 0 ≤ lambda Y by linarith)
  have hsquare : lambda Y ^ 2 ≤ Y := by
    simpa only [one_mul] using (div_le_iff₀ hY).mp hratio
  nlinarith

/-- Paper: lem:window (Lemma F.31(b)), the actual shifted source.
-/
theorem sourceCardLower {Y : ℝ} (hY : 2 ≤ Y) :
    Y / 2 ≤ (source Y).card := by
  have h := (abs_lt.mp (LambertDigits.Arithmetic.Model.sample_card_error (show 0 ≤ Y by linarith))).1
  change -1 < ((source Y).card : ℝ) - Y at h
  linarith

/-- Paper: lem:window (Lemma F.31(b)), the actual shifted source.
-/
theorem shiftedSourcePointMasses {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (hK : (length B Y : ℝ) ≤ Y) (j : Offset (offsets B Y)) :
    0 < ⌊5 * Y⌋₊ ∧
      (∀ n ∈ (sourceSample Y hY).s,
        ((n + j.val : ℕ) : ℤ) ∈ Ico (1 : ℤ) ((⌊5 * Y⌋₊ : ℤ) + 1)) ∧
      (∀ k : ℤ, (sourceSample Y hY).law (fun n => ((n + j.val : ℕ) : ℤ)) k ≤
        10 / (⌊5 * Y⌋₊ : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hX : 0 < ⌊5 * Y⌋₊ := by
    have h : 1 ≤ ⌊5 * Y⌋₊ := by
      apply Nat.le_floor
      norm_num
      linarith
    omega
  have hXr : (0 : ℝ) < ⌊5 * Y⌋₊ := by exact_mod_cast hX
  have hcard := sourceCardLower hY
  have hcard0 : (0 : ℝ) < (source Y).card := by linarith
  have hjlo : 1 ≤ j.val := (mem_Icc.mp j.property).1
  have hjup : (j.val : ℝ) ≤ Y :=
    (show (j.val : ℝ) ≤ length B Y by exact_mod_cast (mem_Icc.mp j.property).2).trans hK
  refine ⟨hX, ?_, ?_⟩
  · intro n hn
    have hnup : n ≤ ⌊2 * Y⌋₊ := (mem_Ioc.mp hn).2
    have hnr : (n : ℝ) ≤ 2 * Y :=
      (show (n : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) by exact_mod_cast hnup).trans
        (Nat.floor_le (by positivity))
    have hmup : n + j.val ≤ ⌊5 * Y⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith
    exact mem_Ico.mpr ⟨by omega, by exact_mod_cast Nat.lt_succ_of_le hmup⟩
  · intro k
    have hfiber : ((source Y).filter (fun n => ((n + j.val : ℕ) : ℤ) = k)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro n hn m hm
      have he : ((n + j.val : ℕ) : ℤ) = ((m + j.val : ℕ) : ℤ) :=
        (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
      have heNat : n + j.val = m + j.val := by exact_mod_cast he
      omega
    rw [sourceSample, Sample.law_uniformOn]
    calc
      _ ≤ 1 / ((source Y).card : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hfiber) hcard0.le
      _ ≤ 2 / Y := by
        apply (div_le_div_iff₀ hcard0 hY0).mpr
        linarith
      _ ≤ 10 / (⌊5 * Y⌋₊ : ℝ) := by
        apply (div_le_div_iff₀ hY0 hXr).mpr
        have hfloor := Nat.floor_le (show 0 ≤ 5 * Y by positivity)
        nlinarith

end LambertDigits.Profiles.Adaptive.Window
#print axioms LambertDigits.Profiles.Adaptive.Window.lengthConstantPos
#print axioms LambertDigits.Profiles.Adaptive.Window.lengthLinearBound
#print axioms LambertDigits.Profiles.Adaptive.Window.lengthLeScaleEventually
#print axioms LambertDigits.Profiles.Adaptive.Window.sourceCardLower
#print axioms LambertDigits.Profiles.Adaptive.Window.shiftedSourcePointMasses
