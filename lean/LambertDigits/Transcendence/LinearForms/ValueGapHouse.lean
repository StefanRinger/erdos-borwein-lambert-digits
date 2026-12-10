import LambertDigits.Transcendence.LinearForms.ValueGapHouseBasis

/-! # A concrete house upper bound for the actual half-lattice jet

This raw bound
visibly contains every parameter and prefactor. The later choice of
B₀(ν) absorbs only factors independent of B for fixed ν.
-/

noncomputable section

open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

theorem cwHalfJetAlgebraic_house_le (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k s : ℕ) (c : CWCoefficients P) (B K : ℝ)
    (hq : 1 ≤ q) (hB : 1 ≤ B) (hp : |(p : ℝ)| ≤ B) (hL : 1 ≤ P.L)
    (hr : r ≤ P.T) (hk : k ≤ P.T) (hs : s ≤ 2 ^ (J + 1) * P.S)
    (hK : 0 ≤ K) (hcoeff : cwCoefficientBound P c K) (hsupport : cwSupport P J c) :
    NumberField.house (cwHalfJetAlgebraic b P p q J r k s c) ≤
      (((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) * K *
        ((P.T.factorial : ℝ) * Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * P.R + 1))) *
        (2 * (P.L : ℝ) * B) ^ P.T *
        Real.exp (4 * cwRootHouse b * (P.L : ℝ) * (P.S : ℝ))) := by
  classical
  let A : ℝ := (P.T.factorial : ℝ) *
    Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * P.R + 1))
  let E : ℝ := (2 * (P.L : ℝ) * B) ^ P.T
  let V : ℝ := Real.exp (4 * cwRootHouse b * (P.L : ℝ) * (P.S : ℝ))
  let U : ℝ := K * (A * E * V)
  have hA : 0 ≤ A := by positivity
  have hE : 0 ≤ E := by positivity
  have hV : 0 ≤ V := (Real.exp_pos _).le
  have hU : 0 ≤ U := mul_nonneg hK (mul_nonneg (mul_nonneg hA hE) hV)
  have hN : (0 : ℝ) ≤ ((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  change NumberField.house _ ≤ _
  unfold NumberField.house
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro σ
  change ‖σ (cwHalfJetAlgebraic b P p q J r k s c)‖ ≤ _
  have hbase : 1 ≤ 2 * (P.L : ℝ) * B := by
    have hLR : (1 : ℝ) ≤ P.L := by exact_mod_cast hL
    nlinarith
  have hpoint : (s : ℝ) / (2 : ℝ) ^ (J + 1) ≤ P.S := by
    apply (div_le_iff₀ (pow_pos (by norm_num) _)).mpr
    have hh : (s : ℝ) ≤ (2 : ℝ) ^ (J + 1) * (P.S : ℝ) := by exact_mod_cast hs
    nlinarith
  have hfac : (r.factorial : ℝ) ≤ P.T.factorial := by
    exact_mod_cast Nat.factorial_le hr
  have hterms : ∀ (t : Fin P.R × Fin P.M) (i j : Fin (P.L + 1)),
      ‖σ ((c t i j : cwRootField b) *
        ((((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := cwRootField b) P.R P.M t)).eval
            ((s : cwRootField b) / (2 : cwRootField b) ^ (J + 1))) *
          (((i : ℕ) : cwRootField b) + ((j : ℕ) : cwRootField b) *
            ((p : cwRootField b) / (q : cwRootField b))) ^ k *
          (cwRootU b ^ ((i : ℕ) * s) * cwRootV b ^ ((j : ℕ) * s))))‖ ≤ U := by
    intro t i j
    by_cases hc : c t i j = 0
    · simpa only [hc, Int.cast_zero, zero_mul, map_zero, norm_zero] using hU
    have hi : (i : ℕ) * 2 ^ J ≤ P.L := by
      by_contra! hi
      exact hc (hsupport t i j (Or.inl hi))
    have hj : (j : ℕ) * 2 ^ J ≤ P.L := by
      by_contra! hj
      exact hc (hsupport t i j (Or.inr hj))
    have hd : ‖σ (((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := cwRootField b) P.R P.M t)).eval
          ((s : cwRootField b) / (2 : cwRootField b) ^ (J + 1)))‖ ≤ A := by
      have hh := dyadicFeldmanBasis_rational_derivative_embedding_norm_le
        σ P.R P.M t r s (2 ^ (J + 1))
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hh
      apply hh.trans
      apply mul_le_mul hfac
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg P.M)))
        (Real.exp_nonneg _) (by positivity)
    have hf : ‖σ ((((i : ℕ) : cwRootField b) + ((j : ℕ) : cwRootField b) *
        ((p : cwRootField b) / (q : cwRootField b))) ^ k)‖ ≤ E := by
      rw [map_pow, norm_pow]
      calc
        _ ≤ (2 * (P.L : ℝ) * B) ^ k := pow_le_pow_left₀ (norm_nonneg _)
          (frequency_embedding_norm_le σ (i : ℕ) (j : ℕ) P.L p q B
            (by omega) (by omega) hq hB hp) _
        _ ≤ _ := pow_le_pow_right₀ hbase hk
    have hv := cwRoot_powers_embedding_norm_le b σ P.L P.S J
      (i : ℕ) (j : ℕ) s hi hj hs
    have hcoef : ‖σ (c t i j : cwRootField b)‖ ≤ K := by
      simpa only [map_intCast, Complex.norm_intCast] using hcoeff t i j
    simp only [map_mul, norm_mul] at hv ⊢
    exact mul_le_mul hcoef (mul_le_mul (mul_le_mul hd hf (norm_nonneg _) hA) hv
      (by positivity) (mul_nonneg hA hE)) (by positivity) hK
  have hsum : ‖σ (∑ t, ∑ i, ∑ j, (c t i j : cwRootField b) *
      ((((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := cwRootField b) P.R P.M t)).eval
            ((s : cwRootField b) / (2 : cwRootField b) ^ (J + 1))) *
        (((i : ℕ) : cwRootField b) + ((j : ℕ) : cwRootField b) *
          ((p : cwRootField b) / (q : cwRootField b))) ^ k *
        (cwRootU b ^ ((i : ℕ) * s) * cwRootV b ^ ((j : ℕ) * s))))‖ ≤
      (((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) * U) := by
    simp only [map_sum]
    calc
      _ ≤ ∑ t : Fin P.R × Fin P.M, ∑ i : Fin (P.L + 1), ∑ j : Fin (P.L + 1), U := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro t _
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i _
        apply (norm_sum_le _ _).trans
        exact Finset.sum_le_sum (fun j _ => hterms t i j)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
  have hinv : ‖σ (((2 : cwRootField b) ^ (J * r))⁻¹)‖ ≤ 1 := by
    have hh : (1 : ℝ) ≤ 2 ^ (J * r) := one_le_pow₀ (by norm_num)
    simpa only [map_inv₀, map_pow, map_ofNat, norm_inv, norm_pow, Complex.norm_ofNat] using
      inv_le_one_of_one_le₀ hh
  rw [cwHalfJetAlgebraic, map_mul, norm_mul]
  calc
    _ ≤ 1 * (((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) * U) :=
      mul_le_mul hinv hsum (norm_nonneg _) (by norm_num)
    _ = _ := by dsimp [U, A, E, V]; ring

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJetAlgebraic_house_le
