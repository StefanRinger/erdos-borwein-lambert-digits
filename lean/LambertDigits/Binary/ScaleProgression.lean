import LambertDigits.Binary.Foundations

/-!
# Exact dilation of the original dyadic phase sample

Both half-open real endpoints and the congruence are retained. The
normalization rq/(rY) is exactly q/Y, with no asymptotic endpoint error.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.ScaleProgression
open LambertDigits.Digits.Laws

theorem dyadic_mem_iff {Y : ℝ} (hY : 0 ≤ Y) (m : ℕ) :
    m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ ↔ Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
  rw [mem_Ioc, Nat.floor_lt hY, Nat.le_floor_iff (by linarith : 0 ≤ 2 * Y)]

theorem dyadic_mul_mem_iff {r : ℕ} (hr : 0 < r) {Y : ℝ} (hY : 0 ≤ Y) (m : ℕ) :
    r * m ∈ Ioc ⌊(r : ℝ) * Y⌋₊ ⌊2 * ((r : ℝ) * Y)⌋₊ ↔
      m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [dyadic_mem_iff (mul_nonneg hrR.le hY), dyadic_mem_iff hY, Nat.cast_mul]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

theorem phasePositions_mul_image {r : ℕ} (hr : 0 < r) (q ψ : ℕ)
    {Y : ℝ} (hY : 0 ≤ Y) :
    phasePositions (r * q) (r * ψ) ((r : ℝ) * Y) =
      (phasePositions q ψ Y).image (fun m => r * m) := by
  ext N
  constructor
  · intro hN
    obtain ⟨hNI, hphase⟩ := mem_filter.mp hN
    have hd : r ∣ N := by
      apply Nat.dvd_of_mod_eq_zero
      calc
        N % r = (N % (r * q)) % r := (Nat.mod_mod_of_dvd N (dvd_mul_right r q)).symm
        _ = 0 := by rw [hphase]; simp
    obtain ⟨m, rfl⟩ := hd
    apply mem_image.mpr
    refine ⟨m, mem_filter.mpr ⟨(dyadic_mul_mem_iff hr hY m).mp hNI, ?_⟩, rfl⟩
    rw [Nat.mul_mod_mul_left] at hphase
    exact Nat.eq_of_mul_eq_mul_left hr hphase
  · intro hN
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hN
    obtain ⟨hmI, hmphase⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(dyadic_mul_mem_iff hr hY m).mpr hmI,
      by rw [Nat.mul_mod_mul_left, hmphase]⟩

theorem phase_sum_mul {r : ℕ} (hr : 0 < r) (q ψ : ℕ) (f : ℕ → ℂ)
    {Y : ℝ} (hY : 0 ≤ Y) :
    (∑ N ∈ phasePositions (r * q) (r * ψ) ((r : ℝ) * Y), f N) =
      ∑ m ∈ phasePositions q ψ Y, f (r * m) := by
  rw [phasePositions_mul_image hr q ψ hY, sum_image]
  intro m hm n hn hmn
  exact Nat.eq_of_mul_eq_mul_left hr hmn

theorem phase_normalized_sum_mul {r : ℕ} (hr : 0 < r) (q ψ : ℕ) (f : ℕ → ℂ)
    {Y : ℝ} (hY : 0 < Y) :
    (q : ℂ) / (Y : ℂ) * (∑ m ∈ phasePositions q ψ Y, f (r * m)) =
      ((r * q : ℕ) : ℂ) * scaleMean
        (fun N => if N % (r * q) = r * ψ then f N else 0) ((r : ℝ) * Y) := by
  rw [← phase_sum_mul hr q ψ f hY.le]
  have hsum : (∑ N ∈ Ioc ⌊(r : ℝ) * Y⌋₊ ⌊2 * ((r : ℝ) * Y)⌋₊,
      if N % (r * q) = r * ψ then f N else 0) =
      ∑ N ∈ phasePositions (r * q) (r * ψ) ((r : ℝ) * Y), f N := by
    simp only [phasePositions, sum_filter]
  unfold scaleMean
  rw [hsum]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  push_cast
  field_simp

#print axioms phasePositions_mul_image
#print axioms phase_normalized_sum_mul

end LambertDigits.Binary.ScaleProgression
