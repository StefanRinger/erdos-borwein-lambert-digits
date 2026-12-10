import LambertDigits.Primes.ShortSums.VMVTRounding
import LambertDigits.Primes.ShortSums.VMVTRecursion

/-! Scale and degree arithmetic in the good-prime branch. -/
noncomputable section
namespace LambertDigits.Primes.ShortSums

/-- The natural mixed-moment exponent has the needed real upper bound. -/
theorem vmvt_mixed_exponent_le {k r : ℕ} (hk : 1 ≤ k) :
    ((2 * (r * k) + k * (k - 1) / 2 : ℕ) : ℝ) ≤
      2 * (r : ℝ) * (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hd : ((k * (k - 1) / 2 : ℕ) : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) / 2 :=
    Nat.cast_div_le
  push_cast [Nat.cast_sub hk] at hd ⊢
  linarith

/-- All powers of p cancel to k²−η; the defect contracts by1−1/k. -/
theorem vmvt_prime_scales {k r : ℕ} {N p : ℝ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrhi : r ≤ 10 * k)
    (hN : (k : ℝ) ^ (16 * k) ≤ N) (hp1 : 1 ≤ p)
    (hp : p ≤ 16 * N ^ (1 / (k : ℝ))) :
    N ^ k * p ^ (2 * (r * k) + k * (k - 1) / 2) *
      (N / p + 1) ^ vmvtExponent k r ≤
        Real.exp 1 * (16 : ℝ) ^ (k ^ 2) * N ^ vmvtExponent k (r + 1) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hN1 : 1 ≤ N := (one_le_pow₀ hk1).trans hN
  have hN0 : 0 < N := by linarith
  have hp0 : 0 < p := by linarith
  have he0 : 0 ≤ vmvtExponent k r :=
    (show (0 : ℝ) ≤ (r : ℝ) * (k : ℝ) by positivity).trans (vmvtExponent_bounds hk hr).1
  have hη0 := vmvtDefect_nonneg (r := r) hk
  have hηhi := vmvtDefect_le (r := r) hk
  have hb0 : 0 ≤ (k : ℝ) ^ (2 : ℕ) - vmvtDefect k r := by nlinarith [sq_nonneg (k : ℝ)]
  have heq : N / p + 1 = (N / p) * (1 + p / N) := by field_simp
  have hround := vmvt_rounding_le_exp hk hr hrhi hN hp0.le hp
  have hmixed := vmvt_mixed_exponent_le (r := r) (show 1 ≤ k by omega)
  have hpowers : p ^ (2 * (r * k) + k * (k - 1) / 2) ≤
      p ^ (2 * (r : ℝ) * (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp1 hmixed
  have halg : 2 * (r : ℝ) * (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 -
      vmvtExponent k r = (k : ℝ) ^ (2 : ℕ) - vmvtDefect k r := by
    unfold vmvtExponent
    ring
  have hscale : N ^ k *
      p ^ (2 * (r : ℝ) * (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2) *
      (N / p) ^ vmvtExponent k r =
        N ^ ((k : ℝ) + vmvtExponent k r) *
          p ^ ((k : ℝ) ^ (2 : ℕ) - vmvtDefect k r) := by
    rw [Real.div_rpow hN0.le hp0.le, ← halg, Real.rpow_sub hp0,
      Real.rpow_add hN0, Real.rpow_natCast]
    ring
  have hpB : p ^ ((k : ℝ) ^ (2 : ℕ) - vmvtDefect k r) ≤
      (16 : ℝ) ^ (k ^ 2) *
        N ^ (((k : ℝ) ^ (2 : ℕ) - vmvtDefect k r) / (k : ℝ)) := by
    calc
      _ ≤ (16 * N ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ (2 : ℕ) - vmvtDefect k r) :=
        Real.rpow_le_rpow hp0.le hp hb0
      _ = (16 : ℝ) ^ ((k : ℝ) ^ (2 : ℕ) - vmvtDefect k r) *
          N ^ (((k : ℝ) ^ (2 : ℕ) - vmvtDefect k r) / (k : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le]
        congr 2
        ring
      _ ≤ _ := by
        gcongr
        rw [← Real.rpow_natCast (16 : ℝ) (k ^ 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith
  calc
    _ ≤ N ^ k *
        p ^ (2 * (r : ℝ) * (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2) *
        (N / p + 1) ^ vmvtExponent k r := by gcongr
    _ = (N ^ ((k : ℝ) + vmvtExponent k r) *
        p ^ ((k : ℝ) ^ (2 : ℕ) - vmvtDefect k r)) *
          (1 + p / N) ^ vmvtExponent k r := by
      rw [heq, Real.mul_rpow (div_nonneg hN0.le hp0.le) (by positivity),
        ← mul_assoc, hscale]
    _ ≤ (N ^ ((k : ℝ) + vmvtExponent k r) *
        ((16 : ℝ) ^ (k ^ 2) *
          N ^ (((k : ℝ) ^ (2 : ℕ) - vmvtDefect k r) / (k : ℝ)))) * Real.exp 1 := by
      gcongr
    _ = Real.exp 1 * (16 : ℝ) ^ (k ^ 2) *
        (N ^ ((k : ℝ) + vmvtExponent k r) *
          N ^ (((k : ℝ) ^ (2 : ℕ) - vmvtDefect k r) / (k : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hN0, vmvtExponent_recurrence hk]

/-- The good-prime branch propagates the proposed uniform induction bound. -/
theorem vmvt_prime_branch_bound {A k r N p : ℕ}
    (hA : 8 ≤ A) (hk : 2 ≤ k) (hr : 1 ≤ r) (hrhi : r ≤ 10 * k)
    (hN : (k : ℝ) ^ (16 * k) ≤ N) (hp1 : 1 ≤ p)
    (hp : (p : ℝ) ≤ 16 * (N : ℝ) ^ (1 / (k : ℝ)))
    (hrec : (vinogradovCount ((r + 1) * k) k N : ℝ) ≤
      4 * (k : ℝ) ^ (6 : ℕ) * (k.factorial : ℝ) * (N : ℝ) ^ k *
        (p : ℝ) ^ (2 * (r * k) + k * (k - 1) / 2) *
          (vinogradovCount (r * k) k (N / p + 1) : ℝ))
    (hprev : (vinogradovCount (r * k) k (N / p + 1) : ℝ) ≤
      (k : ℝ) ^ (A * r * k ^ 2) * (N / p + 1 : ℕ) ^ vmvtExponent k r) :
    (vinogradovCount ((r + 1) * k) k N : ℝ) ≤
      (k : ℝ) ^ (A * (r + 1) * k ^ 2) * (N : ℝ) ^ vmvtExponent k (r + 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have he0 : 0 ≤ vmvtExponent k r :=
    (show (0 : ℝ) ≤ (r : ℝ) * (k : ℝ) by positivity).trans (vmvtExponent_bounds hk hr).1
  have hdiv : ((N / p + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) + 1 := by
    push_cast
    have hh : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
    exact add_le_add hh (le_refl (1 : ℝ))
  have hprev' : (vinogradovCount (r * k) k (N / p + 1) : ℝ) ≤
      (k : ℝ) ^ (A * r * k ^ 2) * ((N : ℝ) / (p : ℝ) + 1) ^ vmvtExponent k r := by
    apply hprev.trans
    gcongr
  have hscales := vmvt_prime_scales hk hr hrhi hN hpR hp
  calc
    _ ≤ 4 * (k : ℝ) ^ (6 : ℕ) * (k.factorial : ℝ) * (N : ℝ) ^ k *
        (p : ℝ) ^ (2 * (r * k) + k * (k - 1) / 2) *
          (vinogradovCount (r * k) k (N / p + 1) : ℝ) := hrec
    _ ≤ 4 * (k : ℝ) ^ (6 : ℕ) * (k.factorial : ℝ) * (N : ℝ) ^ k *
        (p : ℝ) ^ (2 * (r * k) + k * (k - 1) / 2) *
          ((k : ℝ) ^ (A * r * k ^ 2) *
            ((N : ℝ) / (p : ℝ) + 1) ^ vmvtExponent k r) := by gcongr
    _ = (4 * (k : ℝ) ^ (6 : ℕ) * (k.factorial : ℝ) * (k : ℝ) ^ (A * r * k ^ 2)) *
        ((N : ℝ) ^ k * (p : ℝ) ^ (2 * (r * k) + k * (k - 1) / 2) *
          ((N : ℝ) / (p : ℝ) + 1) ^ vmvtExponent k r) := by ring
    _ ≤ (4 * (k : ℝ) ^ (6 : ℕ) * (k.factorial : ℝ) * (k : ℝ) ^ (A * r * k ^ 2)) *
        (Real.exp 1 * (16 : ℝ) ^ (k ^ 2) * (N : ℝ) ^ vmvtExponent k (r + 1)) := by gcongr
    _ = (4 * (k : ℝ) ^ (6 : ℕ) * (k.factorial : ℝ) * Real.exp 1 * (16 : ℝ) ^ (k ^ 2)) *
        (k : ℝ) ^ (A * r * k ^ 2) * (N : ℝ) ^ vmvtExponent k (r + 1) := by ring
    _ ≤ (k : ℝ) ^ (8 * k ^ 2) * (k : ℝ) ^ (A * r * k ^ 2) *
        (N : ℝ) ^ vmvtExponent k (r + 1) := by
      gcongr
      exact vmvt_step_coefficient hk
    _ = (k : ℝ) ^ (8 * k ^ 2 + A * r * k ^ 2) *
        (N : ℝ) ^ vmvtExponent k (r + 1) := by rw [← pow_add]
    _ ≤ _ := by
      gcongr
      have hh := Nat.mul_le_mul_right (k ^ 2) hA
      nlinarith

#print axioms vmvt_prime_scales
end LambertDigits.Primes.ShortSums
