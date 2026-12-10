import LambertDigits.Primes.ShortSums.ShortSumsPrefactor

/-! # Exponent and constant arithmetic for the complete short-sum assembly -/

noncomputable section

namespace LambertDigits.Primes.ShortSums

def shortSumsMomentDegree (k : ℕ) : ℕ := 10 * k ^ 2

def shortSumsMomentExponent (k : ℕ) : ℝ :=
  20 * (k : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) + 1) / 2 + (k : ℝ) ^ 2 / 1000

def shortSumsKorobovExponent (k : ℕ) : ℕ :=
  (shortSumsMomentDegree k - 1) * (2 * shortSumsMomentDegree k) +
    shortSumsMomentDegree k * (2 * shortSumsMomentDegree k - 2) + k * (k + 1) / 2

def shortSumsPrefactorBasis (k : ℕ) (A C₀ : ℝ) : ℝ :=
  (100000 * C₀ * (k : ℝ) ^ (5 : ℕ)) ^ k * (16 : ℝ) ^ (k * (k + 1) / 2) *
    (k : ℝ) ^ (2 * A * (k : ℝ) ^ (3 : ℕ))

theorem short_sums_prefactor_basis_pos {k : ℕ} {A C₀ : ℝ}
    (hk : 1 ≤ k) (hC : 0 < C₀) : 0 < shortSumsPrefactorBasis k A C₀ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold shortSumsPrefactorBasis
  positivity

theorem short_sums_prefactor_basis_root_le {k : ℕ} {A C₀ : ℝ}
    (hk : 5 ≤ k) (hA : 0 < A) (hC : 1 ≤ C₀) :
    shortSumsPrefactorBasis k A C₀ ^ (1 / (200 * (k : ℝ) ^ (4 : ℕ))) ≤
      Real.exp (A + C₀ + 100) := short_sums_prefactor_le hk hA hC

theorem short_sums_moment_degree_pos {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ shortSumsMomentDegree k := by
  unfold shortSumsMomentDegree
  have hk2 : 1 ≤ k ^ 2 := one_le_pow₀ hk
  omega

theorem short_sums_triangle_le (k : ℕ) :
    ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have h := Nat.div_mul_le_self (k * (k + 1)) 2
  have hR : ((k * (k + 1) / 2 : ℕ) : ℝ) * 2 ≤ (k : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast h
  linarith

/-- No rounding loss from the natural-number triangular exponents in the exponent budget. -/
theorem short_sums_moment_exponent_budget {k : ℕ} (hk : 1 ≤ k) :
    (((shortSumsMomentDegree k - 1) * (2 * shortSumsMomentDegree k) +
      shortSumsMomentDegree k * (2 * shortSumsMomentDegree k - 2) +
      k * (k + 1) / 2 : ℕ) : ℝ) + ((k * (k + 1) / 2 : ℕ) : ℝ) +
        2 * shortSumsMomentExponent k ≤
          ((4 * (shortSumsMomentDegree k) ^ 2 : ℕ) : ℝ) +
            2 * (k : ℝ) ^ 2 / 1000 := by
  have hr := short_sums_moment_degree_pos hk
  have h2r : 2 ≤ 2 * shortSumsMomentDegree k := by omega
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2r]
  push_cast
  have hK := short_sums_triangle_le k
  dsimp only [shortSumsMomentExponent]
  simp only [shortSumsMomentDegree, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at *
  nlinarith only [hK]

theorem short_sums_constants_budget {k : ℕ} {C₀ : ℝ} (hC : 0 ≤ C₀) :
    (C₀ * (shortSumsMomentDegree k : ℝ)) ^ k *
      (2 * (shortSumsMomentDegree k : ℝ)) ^ k * (64 * (k : ℝ)) ^ k ≤
        (100000 * C₀ * (k : ℝ) ^ (5 : ℕ)) ^ k := by
  rw [← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have heq : C₀ * (shortSumsMomentDegree k : ℝ) *
      (2 * (shortSumsMomentDegree k : ℝ)) * (64 * (k : ℝ)) =
        12800 * C₀ * (k : ℝ) ^ (5 : ℕ) := by
    simp only [shortSumsMomentDegree, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    ring
  rw [heq]
  gcongr
  norm_num

theorem short_sums_double_root_exponent (k : ℕ) :
    2 * shortSumsMomentDegree k * shortSumsMomentDegree k = 200 * k ^ 4 := by
  simp only [shortSumsMomentDegree]
  ring

/-- Rounding and mean-value defects are absorbed into the explicit
saving in N before taking roots. -/
theorem short_sums_m_power_budget {N Λ : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (hm : 1 ≤ m)
    (hmN : (m : ℝ) ≤ N ^ (2 / 5 : ℝ)) :
    (m : ℝ) ^ ((shortSumsKorobovExponent (shortSumsDegree Λ) : ℝ) +
        ((shortSumsDegree Λ * (shortSumsDegree Λ + 1) / 2 : ℕ) : ℝ) +
          2 * shortSumsMomentExponent (shortSumsDegree Λ)) * N ^ (-(Λ ^ 2) / 5) ≤
      (m : ℝ) ^ (4 * (shortSumsMomentDegree (shortSumsDegree Λ)) ^ 2) *
        N ^ (-(1 / 10 : ℝ) * Λ ^ 2) := by
  let k := shortSumsDegree Λ
  have hk : 1 ≤ k := by have := (short_sums_degree_bounds hΛ).1; omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hN0 : 0 < N := by linarith
  have he := short_sums_moment_exponent_budget hk
  have hmpow := Real.rpow_le_rpow_of_exponent_le hmR he
  have hdef : (m : ℝ) ^ (2 * (k : ℝ) ^ 2 / 1000) ≤
      N ^ ((4 / 5 : ℝ) * (k : ℝ) ^ 2 / 1000) := by
    calc
      _ ≤ (N ^ (2 / 5 : ℝ)) ^ (2 * (k : ℝ) ^ 2 / 1000) :=
        Real.rpow_le_rpow hm0.le hmN (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul hN0.le]
        congr 1
        ring
  calc
    _ ≤ (m : ℝ) ^ (((4 * (shortSumsMomentDegree k) ^ 2 : ℕ) : ℝ) +
          2 * (k : ℝ) ^ 2 / 1000) * N ^ (-(Λ ^ 2) / 5) :=
      mul_le_mul_of_nonneg_right hmpow (Real.rpow_nonneg hN0.le _)
    _ = (m : ℝ) ^ (4 * (shortSumsMomentDegree k) ^ 2) *
        ((m : ℝ) ^ (2 * (k : ℝ) ^ 2 / 1000) * N ^ (-(Λ ^ 2) / 5)) := by
      rw [Real.rpow_add hm0, Real.rpow_natCast]
      ring
    _ ≤ (m : ℝ) ^ (4 * (shortSumsMomentDegree k) ^ 2) *
        (N ^ ((4 / 5 : ℝ) * (k : ℝ) ^ 2 / 1000) * N ^ (-(Λ ^ 2) / 5)) := by
      gcongr
    _ = (m : ℝ) ^ (4 * (shortSumsMomentDegree k) ^ 2) *
        N ^ ((4 / 5 : ℝ) * (k : ℝ) ^ 2 / 1000 - Λ ^ 2 / 5) := by
      rw [← Real.rpow_add hN0]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (short_sums_defect_budget hΛ)) (by positivity)

/-- Purely real multiplication of the two mean values and the
Diophantine product; all numerical factors remain explicit. -/
theorem short_sums_algebraic_power_bound {S J W N Λ A C₀ : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (hm : 1 ≤ m) (hC : 1 ≤ C₀)
    (hmN : (m : ℝ) ≤ N ^ (2 / 5 : ℝ)) (hJ0 : 0 ≤ J) (hW0 : 0 ≤ W)
    (hJ : J ≤ (shortSumsDegree Λ : ℝ) ^ (A * (shortSumsDegree Λ : ℝ) ^ 3) *
      (m : ℝ) ^ shortSumsMomentExponent (shortSumsDegree Λ))
    (hW : W ≤
      (2 * (shortSumsMomentDegree (shortSumsDegree Λ) : ℝ)) ^ shortSumsDegree Λ *
        (m : ℝ) ^ (shortSumsDegree Λ * (shortSumsDegree Λ + 1) / 2) *
        (64 * (shortSumsDegree Λ : ℝ)) ^ shortSumsDegree Λ *
        (16 : ℝ) ^ (shortSumsDegree Λ * (shortSumsDegree Λ + 1) / 2) *
        N ^ (-(Λ ^ 2) / 5))
    (hS : S ^ (2 * shortSumsMomentDegree (shortSumsDegree Λ) *
        shortSumsMomentDegree (shortSumsDegree Λ)) ≤
      (C₀ * (shortSumsMomentDegree (shortSumsDegree Λ) : ℝ)) ^ shortSumsDegree Λ *
        (m : ℝ) ^ shortSumsKorobovExponent (shortSumsDegree Λ) * J * J * W) :
    S ^ (2 * shortSumsMomentDegree (shortSumsDegree Λ) *
        shortSumsMomentDegree (shortSumsDegree Λ)) ≤
      shortSumsPrefactorBasis (shortSumsDegree Λ) A C₀ *
        (m : ℝ) ^ (4 * (shortSumsMomentDegree (shortSumsDegree Λ)) ^ 2) *
          N ^ (-(1 / 10 : ℝ) * Λ ^ 2) := by
  let k := shortSumsDegree Λ
  let r := shortSumsMomentDegree k
  let K := k * (k + 1) / 2
  let B := (k : ℝ) ^ (A * (k : ℝ) ^ 3)
  let E := shortSumsMomentExponent k
  let V := (C₀ * (r : ℝ)) ^ k * (2 * (r : ℝ)) ^ k * (64 * (k : ℝ)) ^ k
  have hk5 : 5 ≤ k := (short_sums_degree_bounds hΛ).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hN0 : 0 < N := by linarith
  have hC0 : 0 ≤ C₀ := by linarith
  have hB0 : 0 ≤ B := Real.rpow_nonneg hk0.le _
  have hJ2 : J * J ≤ (B * (m : ℝ) ^ E) * (B * (m : ℝ) ^ E) :=
    mul_le_mul hJ hJ hJ0 (by positivity)
  have hfirst := mul_le_mul_of_nonneg_left hJ2
    (show 0 ≤ (C₀ * (r : ℝ)) ^ k * (m : ℝ) ^ shortSumsKorobovExponent k by positivity)
  have hsub := mul_le_mul hfirst hW hW0 (by positivity)
  have hBp : B * B = (k : ℝ) ^ (2 * A * (k : ℝ) ^ 3) := by
    dsimp only [B]
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  have hmp : (m : ℝ) ^ shortSumsKorobovExponent k * (m : ℝ) ^ K *
      ((m : ℝ) ^ E * (m : ℝ) ^ E) =
        (m : ℝ) ^ ((shortSumsKorobovExponent k : ℝ) + (K : ℝ) + 2 * E) := by
    rw [← Real.rpow_natCast (m : ℝ) (shortSumsKorobovExponent k),
      ← Real.rpow_natCast (m : ℝ) K, ← Real.rpow_add hm0, ← Real.rpow_add hm0,
      ← Real.rpow_add hm0]
    congr 1
    ring
  have hnormalized :
      ((C₀ * (r : ℝ)) ^ k * (m : ℝ) ^ shortSumsKorobovExponent k *
        ((B * (m : ℝ) ^ E) * (B * (m : ℝ) ^ E))) *
        ((2 * (r : ℝ)) ^ k * (m : ℝ) ^ K * (64 * (k : ℝ)) ^ k *
          (16 : ℝ) ^ K * N ^ (-(Λ ^ 2) / 5)) =
      V * (16 : ℝ) ^ K * (k : ℝ) ^ (2 * A * (k : ℝ) ^ 3) *
        ((m : ℝ) ^ ((shortSumsKorobovExponent k : ℝ) + (K : ℝ) + 2 * E) *
          N ^ (-(Λ ^ 2) / 5)) := by
    calc
      _ = V * (16 : ℝ) ^ K * (B * B) *
          ((m : ℝ) ^ shortSumsKorobovExponent k * (m : ℝ) ^ K *
            ((m : ℝ) ^ E * (m : ℝ) ^ E) * N ^ (-(Λ ^ 2) / 5)) := by dsimp [V]; ring
      _ = _ := by rw [hBp, hmp]
  have hpre : S ^ (2 * r * r) ≤
      V * (16 : ℝ) ^ K * (k : ℝ) ^ (2 * A * (k : ℝ) ^ 3) *
        ((m : ℝ) ^ ((shortSumsKorobovExponent k : ℝ) + (K : ℝ) + 2 * E) *
          N ^ (-(Λ ^ 2) / 5)) := by
    apply hS.trans
    calc
      _ = ((C₀ * (r : ℝ)) ^ k * (m : ℝ) ^ shortSumsKorobovExponent k * (J * J)) * W := by ring
      _ ≤ _ := hsub
      _ = _ := hnormalized
  have hcoef := short_sums_constants_budget (k := k) hC0
  have hpower := short_sums_m_power_budget hN hΛ hm hmN
  apply hpre.trans
  calc
    _ ≤ ((100000 * C₀ * (k : ℝ) ^ (5 : ℕ)) ^ k * (16 : ℝ) ^ K *
        (k : ℝ) ^ (2 * A * (k : ℝ) ^ 3)) *
          ((m : ℝ) ^ (4 * r ^ 2) * N ^ (-(1 / 10 : ℝ) * Λ ^ 2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
      · exact hpower
      · positivity
      · positivity
    _ = _ := by rw [shortSumsPrefactorBasis]; ring

end LambertDigits.Primes.ShortSums
