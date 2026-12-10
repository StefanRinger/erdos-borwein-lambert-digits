import LambertDigits.Binary.FourierTruncation

/-!
# Right proxy columns: the finite-window geometric bound

For each source the positions strictly to the left of its proxy height
form a geometric tail. Enlarging an arbitrary finite time window loses no
source-height factor. The resulting bound is uniform in the window and
in every finite collection of bounded signed source weights.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary

/-- Sum over any finite time window, keeping only columns strictly beyond J. -/
theorem right_proxy_geometric_window_le {B : ℕ} (hB : 2 ≤ B)
    (M : Finset ℕ) (H : ℤ) (J : ℕ) :
    (∑ m ∈ M.filter (fun m : ℕ => (m : ℤ) + J < H), (B : ℝ) ^ ((m : ℤ) - H)) ≤
      ((B : ℝ)⁻¹) ^ J := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0 : ℝ) < B := by linarith
  have hi0 : (0 : ℝ) ≤ (B : ℝ)⁻¹ := inv_nonneg.mpr hB0.le
  have hi1 : (B : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hBr
  have hi2 : (B : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hB : (2 : ℝ) ≤ B)
  let S := M.filter (fun m : ℕ => (m : ℤ) + J < H)
  let e : ℕ → ℕ := fun m => (H - m - J - 1).toNat
  have he0 (m : ℕ) (hm : m ∈ S) : 0 ≤ H - (m : ℤ) - J - 1 := by
    have hh := (mem_filter.mp hm).2
    omega
  have hinj : Set.InjOn e S := by
    intro m hm n hn hmn
    have hh := congrArg (fun k : ℕ => (k : ℤ)) hmn
    dsimp only [e] at hh
    rw [Int.toNat_of_nonneg (he0 m hm), Int.toNat_of_nonneg (he0 n hn)] at hh
    omega
  have heq (m : ℕ) (hm : m ∈ S) :
      (B : ℝ) ^ ((m : ℤ) - H) = ((B : ℝ)⁻¹) ^ (J + 1) * ((B : ℝ)⁻¹) ^ e m := by
    have hexp : (m : ℤ) - H = -((J + 1 + e m : ℕ) : ℤ) := by
      dsimp only [e]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (he0 m hm)]
      omega
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, pow_add]
  have hgeom := summable_geometric_of_lt_one hi0 hi1
  have hs := hgeom.mul_left (((B : ℝ)⁻¹) ^ (J + 1))
  calc
    _ = ∑ m ∈ S, ((B : ℝ)⁻¹) ^ (J + 1) * ((B : ℝ)⁻¹) ^ e m :=
      sum_congr rfl heq
    _ = ∑ k ∈ S.image e, ((B : ℝ)⁻¹) ^ (J + 1) * ((B : ℝ)⁻¹) ^ k := by
      rw [sum_image hinj]
    _ ≤ ∑' k : ℕ, ((B : ℝ)⁻¹) ^ (J + 1) * ((B : ℝ)⁻¹) ^ k :=
      hs.sum_le_tsum _ (fun k hk => by positivity)
    _ = ((B : ℝ)⁻¹) ^ (J + 1) / (1 - (B : ℝ)⁻¹) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hi0 hi1, div_eq_mul_inv]
    _ ≤ ((B : ℝ)⁻¹) ^ J := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - (B : ℝ)⁻¹)).mpr
      rw [pow_succ]
      have hp : 0 ≤ ((B : ℝ)⁻¹) ^ J := pow_nonneg hi0 J
      nlinarith

/-- Signed right-column contribution from finitely many actual sources. -/
def rightProxyPrefix (B : ℕ) (s : Finset ℕ) (height : ℕ → ℤ)
    (weight : ℕ → ℝ) (J m : ℕ) : ℝ :=
  ∑ n ∈ s, if (m : ℤ) + J < height n then
    (B : ℝ) ^ ((m : ℤ) - height n) * weight n else 0

theorem rightProxyPrefix_window_le {B : ℕ} (hB : 2 ≤ B)
    (M s : Finset ℕ) (height : ℕ → ℤ) (weight : ℕ → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hweight : ∀ n ∈ s, |weight n| ≤ A) (J : ℕ) :
    (∑ m ∈ M, |rightProxyPrefix B s height weight J m|) ≤
      A * s.card * ((B : ℝ)⁻¹) ^ J := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hsource (n : ℕ) (hn : n ∈ s) :
      (∑ m ∈ M, |if (m : ℤ) + J < height n then
        (B : ℝ) ^ ((m : ℤ) - height n) * weight n else 0|) ≤
      A * ((B : ℝ)⁻¹) ^ J := by
    calc
      _ = |weight n| *
          ∑ m ∈ M.filter (fun m : ℕ => (m : ℤ) + J < height n),
            (B : ℝ) ^ ((m : ℤ) - height n) := by
        rw [mul_sum, sum_filter]
        apply sum_congr rfl
        intro m hm
        split_ifs <;> simp [abs_mul, abs_of_pos (zpow_pos hB0 _), mul_comm]
      _ ≤ |weight n| * ((B : ℝ)⁻¹) ^ J :=
        mul_le_mul_of_nonneg_left (right_proxy_geometric_window_le hB M (height n) J) (abs_nonneg _)
      _ ≤ A * ((B : ℝ)⁻¹) ^ J :=
        mul_le_mul_of_nonneg_right (hweight n hn) (by positivity)
  calc
    _ ≤ ∑ m ∈ M, ∑ n ∈ s, |if (m : ℤ) + J < height n then
        (B : ℝ) ^ ((m : ℤ) - height n) * weight n else 0| :=
      sum_le_sum (fun m hm => abs_sum_le_sum_abs _ _)
    _ = ∑ n ∈ s, ∑ m ∈ M, |if (m : ℤ) + J < height n then
        (B : ℝ) ^ ((m : ℤ) - height n) * weight n else 0| := sum_comm
    _ ≤ ∑ _n ∈ s, A * ((B : ℝ)⁻¹) ^ J := sum_le_sum hsource
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

#print axioms right_proxy_geometric_window_le
#print axioms rightProxyPrefix_window_le

end LambertDigits.Binary
