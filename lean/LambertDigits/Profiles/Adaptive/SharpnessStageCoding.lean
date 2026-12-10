import LambertDigits.Profiles.Adaptive.SharpnessRootTransform
import Mathlib.Algebra.BigOperators.Intervals

/-! # Exact integer coding and bounded error on each constant-amplitude stage -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ContDiff BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). On an arbitrary
cell the primitive stays between its two half-integer endpoint values.
-/
theorem sharpnessCellPrimitiveBounds {A δ y : ℝ} (hA : 1 / 8 ≤ A)
    (hδ : 0 < δ) (hsmall : δ < 1 / 2) (hy : y ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ sharpnessCellPrimitive A δ hδ y ∧
      sharpnessCellPrimitive A δ hδ y ≤ A + 1 / 2 := by
  have hnonneg := sharpnessCellVelocityNonneg hA hδ
  have hlo := intervalIntegral.integral_nonneg_of_forall (μ := volume) hy.1 hnonneg
  have hhi := intervalIntegral.integral_mono_interval (μ := volume)
    le_rfl hy.1 hy.2 (Eventually.of_forall hnonneg)
    ((sharpnessCellVelocitySmooth A hδ).continuous.intervalIntegrable (0 : ℝ) 1)
  rw [sharpnessCellVelocityIntegral A hδ hsmall] at hhi
  unfold sharpnessCellPrimitive
  constructor <;> linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). The floor error
never exceeds the actual integer cell mass, even inside the bump.
-/
theorem sharpnessCellFloorError (a : ℤ) (ha : 1 ≤ a) {δ y : ℝ}
    (hδ : 0 < δ) (hsmall : δ < 1 / 2) (hy : y ∈ Icc (0 : ℝ) 1) :
    |⌊sharpnessCellPrimitive (a : ℝ) δ hδ y⌋ - a * ⌊y + 1 / 2⌋| ≤ a := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb := sharpnessCellPrimitiveBounds (A := (a : ℝ)) (by linarith) hδ hsmall hy
  have hfl : (0 : ℤ) ≤ ⌊sharpnessCellPrimitive (a : ℝ) δ hδ y⌋ :=
    Int.floor_nonneg.mpr (by linarith)
  have hfr : ⌊sharpnessCellPrimitive (a : ℝ) δ hδ y⌋ ≤ a := by
    have hh : ⌊(a : ℝ) + 1 / 2⌋ = a := by
      rw [Int.floor_intCast_add]
      norm_num
    exact (Int.floor_mono hb.2).trans_eq hh
  have href : ⌊y + 1 / 2⌋ = (0 : ℤ) ∨ ⌊y + 1 / 2⌋ = (1 : ℤ) := by
    have hlo : (0 : ℤ) ≤ ⌊y + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith [hy.1])
    have hhi : ⌊y + 1 / 2⌋ < (2 : ℤ) := Int.floor_lt.mpr (by norm_num; linarith [hy.2])
    omega
  rcases href with h | h
  · rw [h, mul_zero, sub_zero, abs_of_nonneg hfl]
    exact hfr
  · rw [h, mul_one, abs_of_nonpos (sub_nonpos.mpr hfr)]
    omega

/-- Paper: rem:profile-window-sharpness (Remark F.34). The half-integer
primitive has exact integer prefix shifts on every cell.
-/
theorem sharpnessPrimitiveFloorOnCell (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ⌊sharpnessPrimitive (fun i => (A i : ℝ)) δ hδ ((n : ℝ) + u)⌋ =
      (∑ i ∈ Finset.range n, A i) +
        ⌊sharpnessCellPrimitive (A n : ℝ) (δ n) (hδ n) u⌋ := by
  rw [sharpnessPrimitiveOnCell _ δ hδ hsmall n hu]
  have hc : (∑ i ∈ Finset.range n, (A i : ℝ)) =
      ((∑ i ∈ Finset.range n, A i : ℤ) : ℝ) := by norm_cast
  rw [hc, Int.floor_intCast_add]

/-- Paper: rem:profile-window-sharpness (Remark F.34). The integer
centering constant on a constant-amplitude stage.
-/
def sharpnessStageCenter (A : ℕ → ℤ) (l : ℕ) (a : ℤ) : ℤ :=
  (∑ i ∈ Finset.range l, A i) - a * l

/-- Paper: rem:profile-window-sharpness (Remark F.34). All preceding
stage choices enter through one finite integer centering constant.
-/
theorem sharpnessStagePrefix (A : ℕ → ℤ) {l n : ℕ} {a : ℤ}
    (hln : l ≤ n) (hstage : ∀ i, l ≤ i → i < n → A i = a) :
    (∑ i ∈ Finset.range n, A i) = sharpnessStageCenter A l a + a * n := by
  rw [← Finset.sum_range_add_sum_Ico A hln]
  have hs : (∑ i ∈ Finset.Ico l n, A i) = ((n - l : ℕ) : ℤ) * a := by
    calc
      _ = ∑ _i ∈ Finset.Ico l n, a := Finset.sum_congr rfl (fun i hi =>
        hstage i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)
      _ = _ := by simp
  rw [hs, Int.ofNat_sub hln]
  unfold sharpnessStageCenter
  ring

/-- Paper: rem:profile-window-sharpness (Remark F.34). The exact floor
identity on any prescribed integer stage, outside the actual midpoint supports.
-/
theorem sharpnessStageFloor (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    {l r : ℕ} {a : ℤ} (hstage : ∀ i, l ≤ i → i < r → A i = a)
    {y : ℝ} (hyl : (l : ℝ) ≤ y) (hyr : y < r)
    (hout : δ ⌊y⌋₊ ≤ |y - (⌊y⌋₊ : ℝ) - 1 / 2|) :
    ⌊sharpnessPrimitive (fun i => (A i : ℝ)) δ hδ y⌋ =
      sharpnessStageCenter A l a + a * ⌊y + 1 / 2⌋ := by
  let n := ⌊y⌋₊
  have hy0 : 0 ≤ y := (Nat.cast_nonneg l).trans hyl
  have hln : l ≤ n := Nat.le_floor hyl
  have hnr : n < r := (Nat.floor_lt hy0).mpr hyr
  have hu : y - (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le hy0)
    · have h := Nat.lt_floor_add_one y
      dsimp [n]
      linarith
  have hprefix := sharpnessStagePrefix A hln (fun i hi hin => hstage i hi (hin.trans hnr))
  have hAn := hstage n hln hnr
  have hf := sharpnessPrimitiveFloorOnCell A δ hδ hsmall n hu
  have he : (n : ℝ) + (y - n) = y := by ring
  rw [he, hprefix, hAn, sharpnessCellFloorOutside a (hδ n) (hsmall n) hu hout] at hf
  have href : ⌊y + 1 / 2⌋ = (n : ℤ) + ⌊y - (n : ℝ) + 1 / 2⌋ := by
    rw [← Int.floor_natCast_add]
    congr 1
    ring
  rw [href]
  linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). The coefficient
error is at most the stage mass everywhere on that same stage.
-/
theorem sharpnessStageFloorError (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    {l r : ℕ} {a : ℤ} (ha : 1 ≤ a)
    (hstage : ∀ i, l ≤ i → i < r → A i = a)
    {y : ℝ} (hyl : (l : ℝ) ≤ y) (hyr : y < r) :
    |⌊sharpnessPrimitive (fun i => (A i : ℝ)) δ hδ y⌋ -
      sharpnessStageCenter A l a - a * ⌊y + 1 / 2⌋| ≤ a := by
  let n := ⌊y⌋₊
  have hy0 : 0 ≤ y := (Nat.cast_nonneg l).trans hyl
  have hln : l ≤ n := Nat.le_floor hyl
  have hnr : n < r := (Nat.floor_lt hy0).mpr hyr
  have hu : y - (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le hy0)
    · have h := Nat.lt_floor_add_one y
      dsimp [n]
      linarith
  have hprefix := sharpnessStagePrefix A hln (fun i hi hin => hstage i hi (hin.trans hnr))
  have hAn := hstage n hln hnr
  have hf := sharpnessPrimitiveFloorOnCell A δ hδ hsmall n hu
  have he : (n : ℝ) + (y - n) = y := by ring
  rw [he, hprefix, hAn] at hf
  have href : ⌊y + 1 / 2⌋ = (n : ℤ) + ⌊y - (n : ℝ) + 1 / 2⌋ := by
    rw [← Int.floor_natCast_add]
    congr 1
    ring
  rw [hf, href]
  convert sharpnessCellFloorError a ha (hδ n) (hsmall n) hu using 1 <;> congr 1 <;> ring

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageFloor
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageFloorError
