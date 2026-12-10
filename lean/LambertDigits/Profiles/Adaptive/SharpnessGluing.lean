import LambertDigits.Profiles.Adaptive.SharpnessCellFloor
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Actual locally finite smooth gluing of all prescribed cells -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ContDiff BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The genuine bump
in the cell with left endpoint `n`, allowing every cell its own mass and radius.
-/
def sharpnessBumpTerm (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (n : ℕ) (y : ℝ) : ℝ :=
  (A n - 1 / 8) * sharpnessBump (δ n) (hδ n) (y - n)

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessBumpTermSmooth (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (n : ℕ) :
    ContDiff ℝ ∞ (sharpnessBumpTerm A δ hδ n) :=
  contDiff_const.mul ((sharpnessBumpSmooth (hδ n)).comp
    (contDiff_id.sub contDiff_const))

/-- Paper: rem:profile-window-sharpness (Remark F.34). Closed cell
boundaries are outside the open support, which is essential for smooth gluing.
-/
theorem sharpnessBumpTermZero {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (n : ℕ) {y : ℝ}
    (hout : y ≤ n ∨ (n : ℝ) + 1 ≤ y) : sharpnessBumpTerm A δ hδ n y = 0 := by
  unfold sharpnessBumpTerm
  rw [sharpnessBumpZero (hδ n)]
  · exact mul_zero _
  · rcases hout with hleft | hright
    · rw [abs_of_nonpos (by linarith : y - (n : ℝ) - 1 / 2 ≤ 0)]
      linarith [hsmall n]
    · rw [abs_of_nonneg (by linarith : 0 ≤ y - (n : ℝ) - 1 / 2)]
      linarith [hsmall n]

/-- Paper: rem:profile-window-sharpness (Remark F.34). This is an actual
locally finite sum, not a convergence or gluing assumption.
-/
def sharpnessVelocity (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (y : ℝ) : ℝ :=
  sharpnessBackground y + ∑' n : ℕ, sharpnessBumpTerm A δ hδ n y

/-- Paper: rem:profile-window-sharpness (Remark F.34). On every fixed
left half-line only finitely many prescribed bumps contribute.
-/
theorem sharpnessVelocityFinite {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) {N : ℕ} {y : ℝ} (hy : y ≤ N) :
    sharpnessVelocity A δ hδ y = sharpnessBackground y +
      ∑ n ∈ Finset.range N, sharpnessBumpTerm A δ hδ n y := by
  unfold sharpnessVelocity
  congr 1
  apply tsum_eq_sum
  intro n hn
  have hNn : N ≤ n := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)
  exact sharpnessBumpTermZero hδ hsmall n (Or.inl
    (hy.trans (by exact_mod_cast hNn)))

/-- Paper: rem:profile-window-sharpness (Remark F.34). Every countable
choice of masses and narrow bump radii glues to one C∞ velocity.
-/
theorem sharpnessVelocitySmooth (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) : ContDiff ℝ ∞ (sharpnessVelocity A δ hδ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨N, hN⟩ := exists_nat_gt y
  have hs : ContDiff ℝ ∞ (fun u : ℝ => sharpnessBackground u +
      ∑ n ∈ Finset.range N, sharpnessBumpTerm A δ hδ n u) :=
    sharpnessBackgroundSmooth.add
      (ContDiff.sum (fun n _ => sharpnessBumpTermSmooth A δ hδ n))
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hN] with u hu
  exact sharpnessVelocityFinite hδ hsmall hu.le

/-- Paper: rem:profile-window-sharpness (Remark F.34). Translation of
the cosine-square background by an integer preserves its exact value.
-/
theorem sharpnessBackgroundNatTranslate (n : ℕ) (u : ℝ) :
    sharpnessBackground ((n : ℝ) + u) = sharpnessBackground u := by
  unfold sharpnessBackground
  rw [show π * ((n : ℝ) + u) = π * u + (n : ℝ) * π by ring,
    cos_add_nat_mul_pi, mul_pow]
  have hsign : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  rw [hsign, one_mul]

/-- Paper: rem:profile-window-sharpness (Remark F.34). The global
velocity agrees exactly with the prescribed cell, including both endpoints.
-/
theorem sharpnessVelocityOnCell {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (n : ℕ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    sharpnessVelocity A δ hδ ((n : ℝ) + u) =
      sharpnessCellVelocity (A n) (δ n) (hδ n) u := by
  unfold sharpnessVelocity sharpnessCellVelocity
  rw [sharpnessBackgroundNatTranslate, tsum_eq_single n]
  · simp only [sharpnessBumpTerm, add_sub_cancel_left]
  · intro m hmn
    apply sharpnessBumpTermZero hδ hsmall
    rcases lt_or_gt_of_ne hmn with hmn' | hnm
    · right
      have hmnR : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn'
      linarith [hu.1]
    · left
      have hnmR : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      linarith [hu.2]

/-- Paper: rem:profile-window-sharpness (Remark F.34). Positive masses
give a strictly positive global velocity on the entire nonnegative half-line.
-/
theorem sharpnessVelocityPositive {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 / 8 < A n)
    {y : ℝ} (hy : 0 ≤ y) : 0 < sharpnessVelocity A δ hδ y := by
  let n := ⌊y⌋₊
  have hu : y - (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le hy)
    · have hlt := Nat.lt_floor_add_one y
      dsimp [n]
      linarith
  have he : y = (n : ℝ) + (y - n) := by ring
  rw [he, sharpnessVelocityOnCell hδ hsmall n hu]
  exact sharpnessCellVelocityPositive (hA n) (hδ n) hu

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessVelocitySmooth
#print axioms LambertDigits.Profiles.Adaptive.sharpnessVelocityOnCell
#print axioms LambertDigits.Profiles.Adaptive.sharpnessVelocityPositive
