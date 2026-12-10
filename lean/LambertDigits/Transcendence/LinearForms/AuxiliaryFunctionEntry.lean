import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionHeight

/-! # A concrete house bound for every entry of the initial matrix

The uniform auxiliary-function contract
is asserted only after the parameter and Siegel assembly.
-/

noncomputable section

open scoped BigOperators NumberField

namespace LambertDigits.Transcendence.LinearForms

/-- The rational frequencies are controlled also for negative p. -/
theorem complex_frequency_norm_le (i j : ℕ) (p : ℤ) (q : ℕ) (B : ℝ)
    (hq : 1 ≤ q) (hp : |(p : ℝ)| ≤ B) :
    ‖(i : ℂ) + (j : ℂ) * ((p : ℂ) / (q : ℂ))‖ ≤ (i : ℝ) + (j : ℝ) * B := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hdiv : |(p : ℝ)| / (q : ℝ) ≤ B :=
    (div_le_self (abs_nonneg _) hqr).trans hp
  calc
    _ ≤ ‖(i : ℂ)‖ + ‖(j : ℂ) * ((p : ℂ) / (q : ℂ))‖ := norm_add_le _ _
    _ = (i : ℝ) + (j : ℝ) * (|(p : ℝ)| / (q : ℝ)) := by
      simp only [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_intCast]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg j))

/-- Uniform frequency bound over all embeddings. -/
theorem cw_frequency_house_le (b : BakerPair) (L i j : ℕ) (p : ℤ) (q : ℕ)
    (B : ℝ) (hq : 1 ≤ q) (hp : |(p : ℝ)| ≤ B) (hB : 1 ≤ B)
    (hi : i ≤ L) (hj : j ≤ L) :
    NumberField.house ((i : b.K) + (j : b.K) * ((p : b.K) / (q : b.K))) ≤
      2 * (L : ℝ) * B := by
  classical
  unfold NumberField.house
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro σ
  change ‖σ ((i : b.K) + (j : b.K) * ((p : b.K) / (q : b.K)))‖ ≤ _
  simp only [map_add, map_mul, map_natCast, map_intCast, map_div₀]
  apply (complex_frequency_norm_le i j p q B hq hp).trans
  have hir : (i : ℝ) ≤ L := by exact_mod_cast hi
  have hjr : (j : ℝ) ≤ L := by exact_mod_cast hj
  have hLB : (L : ℝ) ≤ (L : ℝ) * B := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg L)
  calc
    (i : ℝ) + (j : ℝ) * B ≤ (L : ℝ) + (L : ℝ) * B :=
      add_le_add hir (mul_le_mul_of_nonneg_right hjr (by linarith))
    _ ≤ _ := by linarith

/-- A fixed house bound supplies every required power bound. -/
theorem house_pow_le_exp_of_bound (b : BakerPair) (α : b.K) (H : ℝ)
    (hH : 0 ≤ H) (hα : NumberField.house α ≤ Real.exp H)
    (e E : ℕ) (he : e ≤ E) :
    NumberField.house (α ^ e) ≤ Real.exp (H * (E : ℝ)) := by
  calc
    _ ≤ NumberField.house α ^ e := NumberField.house_pow_le α e
    _ ≤ Real.exp H ^ e := pow_le_pow_left₀ (NumberField.house_nonneg _) hα e
    _ ≤ Real.exp H ^ E := pow_le_pow_right₀ (Real.one_le_exp hH) he
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Before choosing ν and B: all five factors of the concrete matrix. -/
theorem cwSeedEntry_house_le (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q : ℕ) (B H : ℝ) (hq : 1 ≤ q) (hB : 1 ≤ B) (hp : |(p : ℝ)| ≤ B)
    (hL : 1 ≤ P.L) (hH : 0 ≤ H)
    (hu : NumberField.house b.u ≤ Real.exp H)
    (hv : NumberField.house b.v ≤ Real.exp H)
    (row : CWSeedRows P) (col : CWSeedCols P) :
    NumberField.house (cwSeedEntry b P p q row col) ≤
      (cwSeedDenominator P q : ℝ) * (P.T.factorial : ℝ) *
        Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1)) *
        (2 * (P.L : ℝ) * B) ^ P.T * Real.exp (2 * H * (P.L : ℝ) * (P.S : ℝ)) := by
  have hr : (row.1 : ℕ) ≤ P.T := Nat.le_of_lt row.1.isLt
  have hk : (row.2.1 : ℕ) ≤ P.T := Nat.le_of_lt row.2.1.isLt
  have hs : (row.2.2 : ℕ) ≤ P.S := Nat.le_of_lt row.2.2.isLt
  have hi : (col.2.1 : ℕ) ≤ P.L := Nat.le_of_lt_succ col.2.1.isLt
  have hj : (col.2.2 : ℕ) ≤ P.L := Nat.le_of_lt_succ col.2.2.isLt
  have hD : NumberField.house (cwSeedDenominator P q : b.K) =
      (cwSeedDenominator P q : ℝ) := by
    simpa only [Int.cast_natCast, Int.abs_natCast] using
      (NumberField.house_intCast (K := b.K) ((cwSeedDenominator P q : ℕ) : ℤ))
  have hder : NumberField.house (((Polynomial.derivative^[(row.1 : ℕ)])
      (dyadicFeldmanBasis (F := b.K) P.R P.M col.1)).eval ((row.2.2 : ℕ) : b.K)) ≤
      (P.T.factorial : ℝ) *
        Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1)) := by
    apply (dyadicFeldmanBasis_derivative_house_le b P.R P.M col.1 _ _).trans
    apply mul_le_mul
    · exact_mod_cast Nat.factorial_le hr
    · apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hsr : ((row.2.2 : ℕ) : ℝ) ≤ P.S := by exact_mod_cast hs
      linarith
    · exact (Real.exp_pos _).le
    · exact Nat.cast_nonneg _
  have hbase : 1 ≤ 2 * (P.L : ℝ) * B := by
    have hlr : (1 : ℝ) ≤ P.L := by exact_mod_cast hL
    exact one_le_mul_of_one_le_of_one_le (by linarith) hB
  have hfreq : NumberField.house
      (((col.2.1 : ℕ) : b.K) + ((col.2.2 : ℕ) : b.K) * ((p : b.K) / (q : b.K))) ^
        (row.2.1 : ℕ) ≤ (2 * (P.L : ℝ) * B) ^ P.T := by
    exact (pow_le_pow_left₀ (NumberField.house_nonneg _)
      (cw_frequency_house_le b P.L _ _ p q B hq hp hB hi hj) _).trans
      (pow_le_pow_right₀ hbase hk)
  have huf := house_pow_le_exp_of_bound b b.u H hH hu
    ((col.2.1 : ℕ) * (row.2.2 : ℕ)) (P.L * P.S) (Nat.mul_le_mul hi hs)
  have hvf := house_pow_le_exp_of_bound b b.v H hH hv
    ((col.2.2 : ℕ) * (row.2.2 : ℕ)) (P.L * P.S) (Nat.mul_le_mul hj hs)
  have hwhole : NumberField.house (cwSeedEntry b P p q row col) ≤
      (cwSeedDenominator P q : ℝ) *
        ((P.T.factorial : ℝ) *
          Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1))) *
        ((2 * (P.L : ℝ) * B) ^ P.T) *
        Real.exp (H * ((P.L * P.S : ℕ) : ℝ)) *
        Real.exp (H * ((P.L * P.S : ℕ) : ℝ)) := by
    unfold cwSeedEntry
    apply (NumberField.house_mul_le _ _).trans
    apply mul_le_mul _ hvf (NumberField.house_nonneg _) (by positivity)
    apply (NumberField.house_mul_le _ _).trans
    apply mul_le_mul _ huf (NumberField.house_nonneg _) (by positivity)
    apply (NumberField.house_mul_le _ _).trans
    apply mul_le_mul _ ((NumberField.house_pow_le _ _).trans hfreq)
      (NumberField.house_nonneg _) (by positivity)
    apply (NumberField.house_mul_le _ _).trans
    rw [hD]
    exact mul_le_mul_of_nonneg_left hder (Nat.cast_nonneg _)
  apply hwhole.trans_eq
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  push_cast
  congr 1
  · ring
  · congr 1
    ring

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.complex_frequency_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_frequency_house_le
#print axioms LambertDigits.Transcendence.LinearForms.house_pow_le_exp_of_bound
#print axioms LambertDigits.Transcendence.LinearForms.cwSeedEntry_house_le
