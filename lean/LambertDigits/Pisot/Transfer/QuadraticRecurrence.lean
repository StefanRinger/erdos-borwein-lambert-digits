import LambertDigits.Pisot.Transfer.QuadraticPisot

/-! # Exact recurrence and reciprocal identities for Corollary

Both integer recurrences retain their manuscript initial conditions.
The formulas below are algebraic identities, independent of normality
and of all literature assumptions.
-/

noncomputable section

namespace LambertDigits.Pisot.Transfer

def quadraticU (k ε : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => k * quadraticU k ε (n + 1) - ε * quadraticU k ε n

def quadraticV (k ε : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => k
  | n + 2 => k * quadraticV k ε (n + 1) - ε * quadraticV k ε n

private theorem quadratic_power_recurrence {k ε : ℤ} {z : ℝ}
    (hz : z ^ 2 - (k : ℝ) * z + (ε : ℝ) = 0) (n : ℕ) :
    z ^ (n + 2) = (k : ℝ) * z ^ (n + 1) - (ε : ℝ) * z ^ n := by
  calc
    _ = z ^ n * z ^ 2 := pow_add _ _ _
    _ = z ^ n * ((k : ℝ) * z - (ε : ℝ)) := by congr 1; linarith
    _ = _ := by rw [pow_succ]; ring

theorem quadratic_conjugate_root {k ε : ℤ} {β : ℝ}
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) :
    ((k : ℝ) - β) ^ 2 - (k : ℝ) * ((k : ℝ) - β) + (ε : ℝ) = 0 := by
  nlinarith

theorem quadraticU_binet_mul {k ε : ℤ} {β : ℝ}
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) (n : ℕ) :
    (quadraticU k ε n : ℝ) * (β - ((k : ℝ) - β)) =
      β ^ n - ((k : ℝ) - β) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [quadraticU]
  | one => simp [quadraticU]
  | more n ih0 ih1 =>
    rw [quadraticU, Int.cast_sub, Int.cast_mul, Int.cast_mul]
    calc
      _ = (k : ℝ) * ((quadraticU k ε (n + 1) : ℝ) *
          (β - ((k : ℝ) - β))) -
          (ε : ℝ) * ((quadraticU k ε n : ℝ) * (β - ((k : ℝ) - β))) := by ring
      _ = (k : ℝ) * (β ^ (n + 1) - ((k : ℝ) - β) ^ (n + 1)) -
          (ε : ℝ) * (β ^ n - ((k : ℝ) - β) ^ n) := by rw [ih0, ih1]
      _ = _ := by
        rw [quadratic_power_recurrence hroot,
          quadratic_power_recurrence (quadratic_conjugate_root hroot)]
        ring

theorem quadraticV_binet {k ε : ℤ} {β : ℝ}
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) (n : ℕ) :
    (quadraticV k ε n : ℝ) = β ^ n + ((k : ℝ) - β) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [quadraticV]
  | one => simp [quadraticV]
  | more n ih0 ih1 =>
    rw [quadraticV, Int.cast_sub, Int.cast_mul, Int.cast_mul, ih0, ih1]
    rw [quadratic_power_recurrence hroot,
      quadratic_power_recurrence (quadratic_conjugate_root hroot)]
    ring

theorem quadraticBeta_gap {k ε : ℤ} :
    quadraticBeta k ε - ((k : ℝ) - quadraticBeta k ε) =
      Real.sqrt (quadraticDiscriminant k ε) := by
  unfold quadraticBeta
  ring

theorem quadraticU_binet {k ε : ℤ} (h : QuadraticParameters k ε) (n : ℕ) :
    (quadraticU k ε n : ℝ) =
      (quadraticBeta k ε ^ n - ((k : ℝ) - quadraticBeta k ε) ^ n) /
        Real.sqrt (quadraticDiscriminant k ε) := by
  have hd := five_le_quadraticDiscriminant h
  have hs : Real.sqrt (quadraticDiscriminant k ε) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by linarith))
  apply (eq_div_iff hs).mpr
  simpa only [quadraticBeta_gap] using quadraticU_binet_mul (quadraticBeta_root h) n

theorem quadraticU_pos {k ε : ℤ} (h : QuadraticParameters k ε)
    {n : ℕ} (hn : 1 ≤ n) : 0 < quadraticU k ε n := by
  have hβ := one_lt_quadraticBeta h
  have hc := quadratic_conjugate_abs_lt_one hβ
    (quadraticParameters_sign h) (quadraticBeta_root h)
  have hcp : |((k : ℝ) - quadraticBeta k ε) ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hc (by omega)
  have hbp : 1 < quadraticBeta k ε ^ n := one_lt_pow₀ hβ (by omega)
  have hd := five_le_quadraticDiscriminant h
  have hs : 0 < Real.sqrt (quadraticDiscriminant k ε) := Real.sqrt_pos.2 (by linarith)
  have hpos : 0 < (quadraticU k ε n : ℝ) := by
    rw [quadraticU_binet h]
    apply div_pos _ hs
    have := le_abs_self (((k : ℝ) - quadraticBeta k ε) ^ n)
    linarith
  exact_mod_cast hpos

theorem quadraticV_pos {k ε : ℤ} (h : QuadraticParameters k ε)
    {n : ℕ} (hn : 1 ≤ n) : 0 < quadraticV k ε n := by
  have hβ := one_lt_quadraticBeta h
  have hc := quadratic_conjugate_abs_lt_one hβ
    (quadraticParameters_sign h) (quadraticBeta_root h)
  have hcp : |((k : ℝ) - quadraticBeta k ε) ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hc (by omega)
  have hbp : 1 < quadraticBeta k ε ^ n := one_lt_pow₀ hβ (by omega)
  have hpos : 0 < (quadraticV k ε n : ℝ) := by
    rw [quadraticV_binet (quadraticBeta_root h)]
    have := neg_abs_le (((k : ℝ) - quadraticBeta k ε) ^ n)
    linarith
  exact_mod_cast hpos

theorem quadraticBeta_sq_root {k ε : ℤ} (h : QuadraticParameters k ε) :
    (quadraticBeta k ε ^ 2) ^ 2 - ((k ^ 2 - 2 * ε : ℤ) : ℝ) *
      (quadraticBeta k ε ^ 2) + 1 = 0 := by
  have hr := quadraticBeta_root h
  have he : (ε : ℝ) ^ 2 = 1 := by
    rcases quadraticParameters_sign h with rfl | rfl <;> norm_num
  push_cast
  nlinarith [sq_nonneg (quadraticBeta k ε ^ 2 - (k : ℝ) * quadraticBeta k ε + (ε : ℝ)),
    congrArg (fun x : ℝ => x ^ 2) (show quadraticBeta k ε ^ 2 + (ε : ℝ) =
      (k : ℝ) * quadraticBeta k ε by linarith)]

theorem quadraticBeta_sq_isPisot {k ε : ℤ} (h : QuadraticParameters k ε) :
    LambertDigits.Pisot.Geometry.IsPisot (quadraticBeta k ε ^ 2) :=
  quadratic_root_isPisot (k := k ^ 2 - 2 * ε) (ε := 1)
    (one_lt_pow₀ (one_lt_quadraticBeta h) (by decide : 2 ≠ 0))
    (Or.inl rfl) (by simpa using quadraticBeta_sq_root h)

theorem quadraticBeta_sq_not_integer {k ε : ℤ} (h : QuadraticParameters k ε) :
    ¬ LambertDigits.Pisot.Geometry.IsIntegerBase (quadraticBeta k ε ^ 2) :=
  quadratic_root_not_integer (k := k ^ 2 - 2 * ε) (ε := 1)
    (one_lt_pow₀ (one_lt_quadraticBeta h) (by decide : 2 ≠ 0))
    (Or.inl rfl) (by simpa using quadraticBeta_sq_root h)

theorem quadraticBeta_sq_degree {k ε : ℤ} (h : QuadraticParameters k ε) :
    LambertDigits.Pisot.Geometry.pisotDegree (quadraticBeta k ε ^ 2) = 2 :=
  quadratic_root_degree (k := k ^ 2 - 2 * ε) (ε := 1)
    (one_lt_pow₀ (one_lt_quadraticBeta h) (by decide : 2 ≠ 0))
    (Or.inl rfl) (by simpa using quadraticBeta_sq_root h)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.quadraticU_binet
#print axioms LambertDigits.Pisot.Transfer.quadraticV_binet
#print axioms LambertDigits.Pisot.Transfer.quadraticU_pos
#print axioms LambertDigits.Pisot.Transfer.quadraticV_pos
#print axioms LambertDigits.Pisot.Transfer.quadraticBeta_sq_isPisot
#print axioms LambertDigits.Pisot.Transfer.quadraticBeta_sq_degree
