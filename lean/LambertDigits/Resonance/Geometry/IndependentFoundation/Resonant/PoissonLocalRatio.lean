import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PoissonMaximum

/-!
# Quadratic central Poisson loss with the correct factor one half

The exact log ratios are summed as 1+...+d.  This is sharper than bounding
every step by the whole window width, and needs no Taylor expansion of a
logarithm or a Fourier inversion theorem.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.Pivot

theorem poisson_log_step_abs_le {mu m D : ℝ} (hmu : 0 < mu) (hm : 0 < m)
    (n : ℕ) (hmmu : m ≤ mu) (hmn : m ≤ (n : ℝ) + 1)
    (hd : |mu - ((n : ℝ) + 1)| ≤ D) :
    |Real.log (poissonWeight mu (n + 1)) - Real.log (poissonWeight mu n)| ≤ D / m := by
  rw [poisson_log_step hmu]
  exact (abs_log_sub_log_le hm hmmu hmn).trans (div_le_div_of_nonneg_right hd hm.le)

theorem poisson_upward_log_loss {mu m : ℝ} (hmu : 0 < mu) (hm : 0 < m)
    (n d : ℕ) (hmn : m ≤ (n : ℝ)) (hlo : (n : ℝ) ≤ mu) (hhi : mu ≤ (n : ℝ) + 1) :
    Real.log (poissonWeight mu n) - Real.log (poissonWeight mu (n + d)) ≤
      (d : ℝ) * ((d : ℝ) + 1) / (2 * m) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hs := poisson_log_step_abs_le hmu hm (n + d) (hmn.trans hlo)
        (by push_cast; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
        (D := (d : ℝ) + 1) (by
          rw [abs_le]
          push_cast
          constructor <;> linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
      have hstep : Real.log (poissonWeight mu (n + d)) - Real.log (poissonWeight mu (n + d + 1)) ≤
          ((d : ℝ) + 1) / m := by
        rw [← abs_sub_comm] at hs
        exact (le_abs_self _).trans hs
      rw [Nat.add_succ, Nat.succ_eq_add_one]
      have hid : ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) / (2 * m) =
          (d : ℝ) * ((d : ℝ) + 1) / (2 * m) + ((d : ℝ) + 1) / m := by
        push_cast
        ring
      rw [hid]
      linarith

theorem poisson_downward_log_loss {mu m : ℝ} (hmu : 0 < mu) (hm : 0 < m)
    (k d : ℕ) (hmk : m ≤ (k : ℝ))
    (hlo : ((k + d : ℕ) : ℝ) ≤ mu) (hhi : mu ≤ ((k + d : ℕ) : ℝ) + 1) :
    Real.log (poissonWeight mu (k + d)) - Real.log (poissonWeight mu k) ≤
      (d : ℝ) * ((d : ℝ) + 1) / (2 * m) := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
      have he : k + (d + 1) = (k + 1) + d := by omega
      have hmnext : m ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hlo' : (((k + 1) + d : ℕ) : ℝ) ≤ mu := by simpa only [← he] using hlo
      have hhi' : mu ≤ (((k + 1) + d : ℕ) : ℝ) + 1 := by simpa only [← he] using hhi
      have hi := ih (k + 1) hmnext hlo' hhi'
      have hs := poisson_log_step_abs_le hmu hm k
        (by push_cast at hlo; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
        (by linarith) (D := (d : ℝ) + 1) (by
          rw [abs_le]
          push_cast at hlo hhi
          constructor <;> linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
      have hstep := (le_abs_self _).trans hs
      have hid : ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) / (2 * m) =
          (d : ℝ) * ((d : ℝ) + 1) / (2 * m) + ((d : ℝ) + 1) / m := by
        push_cast
        ring
      rw [he, hid]
      linarith

theorem poisson_local_lower_of_distance {mu m H : ℝ} (hmu : 0 < mu) (hm : 0 < m)
    (k n : ℕ) (hnlo : (n : ℝ) ≤ mu) (hnhi : mu ≤ (n : ℝ) + 1)
    (hmk : m ≤ (k : ℝ)) (hmn : m ≤ (n : ℝ)) (hH : 0 ≤ H)
    (hd : |(k : ℝ) - n| ≤ H) :
    Real.exp (-(H * (H + 1) / (2 * m))) * poissonWeight mu n ≤ poissonWeight mu k := by
  have hlog : Real.log (poissonWeight mu n) - Real.log (poissonWeight mu k) ≤
      H * (H + 1) / (2 * m) := by
    rcases le_total n k with hnk | hkn
    · have he : n + (k - n) = k := by omega
      have hi := poisson_upward_log_loss hmu hm n (k - n) hmn hnlo hnhi
      rw [he] at hi
      have hd' : ((k - n : ℕ) : ℝ) ≤ H := by
        rw [Nat.cast_sub hnk]
        exact (le_abs_self _).trans hd
      have hp := mul_le_mul hd' (show (((k - n : ℕ) : ℝ) + 1) ≤ H + 1 by linarith) (by positivity) hH
      exact hi.trans (div_le_div_of_nonneg_right hp (by positivity))
    · have he : k + (n - k) = n := by omega
      have hi := poisson_downward_log_loss hmu hm k (n - k) hmk
        (by simpa only [he] using hnlo) (by simpa only [he] using hnhi)
      rw [he] at hi
      have hd' : ((n - k : ℕ) : ℝ) ≤ H := by
        rw [Nat.cast_sub hkn]
        exact (le_abs_self _).trans (by rwa [abs_sub_comm] at hd)
      have hp := mul_le_mul hd' (show (((n - k : ℕ) : ℝ) + 1) ≤ H + 1 by linarith) (by positivity) hH
      exact hi.trans (div_le_div_of_nonneg_right hp (by positivity))
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log (poissonWeight_pos hmu _),
    Real.exp_log (poissonWeight_pos hmu _)] at he
  have hh := (div_le_iff₀ (poissonWeight_pos hmu k)).mp he
  have hmexp := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-(H * (H + 1) / (2 * m)))).le
  have hid : Real.exp (-(H * (H + 1) / (2 * m))) * Real.exp (H * (H + 1) / (2 * m)) = 1 := by
    rw [← Real.exp_add]
    simp
  simpa only [← mul_assoc, hid, one_mul] using hmexp

end LambertDigits.Digits.Foundation.Resonant
