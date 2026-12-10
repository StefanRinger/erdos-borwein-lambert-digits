import LambertDigits.Primes.ShortSums.FejerSum
import LambertDigits.Primes.ShortSums.Assumptions

/-! # A single Diophantine factor in the complete Korobov contract -/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem korobov_factor_nonneg {k : ℕ} (m r s : ℕ) (γ : Fin k → ℝ) (j : Fin k) :
    0 ≤ korobovFactor m r s γ j := by
  unfold korobovFactor
  positivity

theorem sum_fejer_kernel_le_korobov_factor {k m r s : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (γ : Fin k → ℝ) (hγ : ∀ j, γ j ≠ 0) (j : Fin k) :
    (∑ d ∈ integerWindow ((s * (m ^ (j.val + 1) - 1) : ℕ) : ℝ),
      fejerKernel (2 * (r * m ^ (j.val + 1)))
        (((γ j * (d : ℝ)) : ℝ) : UnitAddCircle)) ≤
      (32 * (r : ℝ) * (m : ℝ) ^ (j.val + 1)) * korobovFactor m r s γ j := by
  let P : ℝ := (m : ℝ) ^ (j.val + 1)
  let R : ℝ := (r : ℝ) * P
  let D : ℝ := (s : ℝ) * P
  let K : ℝ := ((s * (m ^ (j.val + 1) - 1) : ℕ) : ℝ)
  let L : ℕ := 2 * (r * m ^ (j.val + 1))
  have hP : 1 ≤ P := one_le_pow₀ (by exact_mod_cast hm)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hR : 0 < R := mul_pos hr0 (by linarith)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hg : 0 < |γ j| := abs_pos.mpr (hγ j)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hKform : K = (s : ℝ) * (P - 1) := by
    dsimp [K, P]
    rw [Nat.cast_mul, Nat.cast_sub (one_le_pow₀ hm), Nat.cast_pow, Nat.cast_one]
  have hKD : K ≤ D := by dsimp [D]; rw [hKform]; nlinarith
  have hL : 1 ≤ L := by
    have hp : 1 ≤ m ^ (j.val + 1) := one_le_pow₀ hm
    dsimp [L]
    nlinarith
  have hLform : (L : ℝ) = 2 * R := by simp only [L, R, P, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  let W : ℝ := D / R + D * |γ j| + 2 / (R * |γ j|) + 2
  have hW : D / (2 * R) + D * |γ j| + 1 / (2 * R * |γ j|) + 1 ≤ W := by
    have hfirst := div_le_div_of_nonneg_left hD hR (show R ≤ 2 * R by linarith)
    have hinv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
      (mul_pos hR hg) (show R * |γ j| ≤ 2 * R * |γ j| by nlinarith)
    have hinv' := div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 2 by norm_num)
      (mul_nonneg hR.le hg.le)
    dsimp [W]
    linarith
  have hgeom := sum_fejer_kernel_le_scaled hK hKD (hγ j) hL
  rw [hLform] at hgeom
  have hgeom' := hgeom.trans (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 16 * (2 * R)))
  have htriv := sum_fejer_kernel_trivial (γ := γ j) (L := L) hK
  rw [hLform] at htriv
  have hsmall : 2 * K + 1 ≤ 2 * D := by dsimp [D]; rw [hKform]; nlinarith
  have htriv' : (∑ d ∈ integerWindow K,
      fejerKernel L (((γ j * (d : ℝ)) : ℝ) : UnitAddCircle)) ≤ 16 * (2 * R) * (2 * D) := by
    have h := htriv.trans (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 2 * R))
    have hpos : 0 ≤ R * D := mul_nonneg hR.le hD
    nlinarith
  have hfinal := le_min htriv' hgeom'
  rw [← mul_min_of_nonneg (2 * D) W (by positivity : 0 ≤ 16 * (2 * R))] at hfinal
  have heq : 16 * (2 * R) * min (2 * D) W =
      (32 * (r : ℝ) * (m : ℝ) ^ (j.val + 1)) * korobovFactor m r s γ j := by
    simp only [R, D, P, W, korobovFactor, mul_assoc]
    ring
  rw [heq] at hfinal
  exact hfinal

#print axioms sum_fejer_kernel_le_korobov_factor

end LambertDigits.Primes.ShortSums
