import LambertDigits.Profiles.Adaptive.WindowComparison

/-! # Exact signed-floor geometry for the profile envelope -/

noncomputable section
open Filter Real
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), the literal integer argument
V+floor(x sqrt V). Its natural cast is harmless on the proved central range.
-/
def centeredProfileIndex (V : ℕ) (x : ℝ) : ℕ :=
  ((V : ℤ) + ⌊x * Real.sqrt (V : ℝ)⌋).toNat

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:bounded (Proposition F.33).
The signed-floor index stays in the central range and has the exact
rounding reserve one in its displacement estimate.
-/
theorem centeredProfileIndexBounds {V : ℕ} (hV : 40 ≤ V) {x : ℝ}
    (hx : |x| ≤ Real.sqrt (V : ℝ) / 4) :
    3 * (V : ℝ) / 4 - 1 ≤ (centeredProfileIndex V x : ℝ) ∧
      |(centeredProfileIndex V x : ℝ) - (V : ℝ)| ≤
        |x| * Real.sqrt (V : ℝ) + 1 := by
  have hVr : (40 : ℝ) ≤ V := by exact_mod_cast hV
  have hroot := Real.sqrt_nonneg (V : ℝ)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg V)
  have hlowx := (abs_le.mp hx).1
  have hprodlo : -(V : ℝ) / 4 ≤ x * Real.sqrt (V : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hlowx hroot
    nlinarith
  have hfloorlo := Int.lt_floor_add_one (x * Real.sqrt (V : ℝ))
  have hfloorhi := Int.floor_le (x * Real.sqrt (V : ℝ))
  have hnonneg : (0 : ℤ) ≤ (V : ℤ) + ⌊x * Real.sqrt (V : ℝ)⌋ := by
    have hr : (0 : ℝ) ≤ (V : ℝ) + (⌊x * Real.sqrt (V : ℝ)⌋ : ℝ) := by
      linarith
    exact_mod_cast hr
  have hcast : (centeredProfileIndex V x : ℝ) =
      (V : ℝ) + (⌊x * Real.sqrt (V : ℝ)⌋ : ℝ) := by
    have hz : (centeredProfileIndex V x : ℤ) =
        (V : ℤ) + ⌊x * Real.sqrt (V : ℝ)⌋ := Int.toNat_of_nonneg hnonneg
    exact_mod_cast hz
  constructor
  · rw [hcast]
    linarith
  · rw [hcast, add_sub_cancel_left]
    have habs : |x * Real.sqrt (V : ℝ)| = |x| * Real.sqrt (V : ℝ) := by
      rw [abs_mul, abs_of_nonneg hroot]
    have hlo := neg_abs_le (x * Real.sqrt (V : ℝ))
    have hhi := le_abs_self (x * Real.sqrt (V : ℝ))
    rw [habs] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:bounded (Proposition F.33).
Exactly ceil(3|x|/c)+1 genuine steps cover the signed-floor displacement;
this includes arbitrary fixed c<1.
-/
theorem centeredProfileIndexStepCover {c : ℝ} (hc : 0 < c)
    {V : ℕ} (hV : 40 ≤ V) {x : ℝ}
    (hx : |x| ≤ Real.sqrt (V : ℝ) / 4) :
    centeredProfileIndex V x ≤ V +
        (⌈3 * |x| / c⌉₊ + 1) * ⌈c * Real.sqrt (V : ℝ) / 3⌉₊ ∧
      V ≤ centeredProfileIndex V x +
        (⌈3 * |x| / c⌉₊ + 1) * ⌈c * Real.sqrt (V : ℝ) / 3⌉₊ := by
  let R : ℕ := ⌈3 * |x| / c⌉₊
  let H : ℕ := ⌈c * Real.sqrt (V : ℝ) / 3⌉₊
  have hroot : 0 < Real.sqrt (V : ℝ) := Real.sqrt_pos.mpr
    (by exact_mod_cast (show 0 < V by omega))
  have hH1 : 1 ≤ H := Nat.ceil_pos.mpr (by positivity)
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hR : 3 * |x| ≤ (R : ℝ) * c :=
    (div_le_iff₀ hc).mp (Nat.le_ceil (3 * |x| / c))
  have hH : c * Real.sqrt (V : ℝ) / 3 ≤ (H : ℝ) := Nat.le_ceil _
  have hRroot := mul_le_mul_of_nonneg_right hR hroot.le
  have hHR := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg R)
  have hcover : |x| * Real.sqrt (V : ℝ) + 1 ≤ ((R : ℝ) + 1) * (H : ℝ) := by
    nlinarith
  have hdist := (centeredProfileIndexBounds hV hx).2.trans hcover
  constructor
  · have hh : (centeredProfileIndex V x : ℝ) ≤ (V : ℝ) + ((R : ℝ) + 1) * (H : ℝ) := by
      linarith [(abs_le.mp hdist).2]
    exact_mod_cast hh
  · have hh : (V : ℝ) ≤ (centeredProfileIndex V x : ℝ) + ((R : ℝ) + 1) * (H : ℝ) := by
      linarith [(abs_le.mp hdist).1]
    exact_mod_cast hh

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.centeredProfileIndexBounds
#print axioms LambertDigits.Profiles.Adaptive.centeredProfileIndexStepCover
