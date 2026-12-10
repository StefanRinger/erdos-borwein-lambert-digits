import LambertDigits.Transcendence.LinearForms.AnalyticFrequencies

/-!
# The actual outer norm sum of the complex CW jets

After separating
the zero coefficients, the support condition is applied to each actual summand.
-/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

open LambertDigits.Resonance.Geometry.Converse

def cwAnalyticSummand (b : BakerPair) (P : CWParameters) (p : ℤ) (q J r k : ℕ)
    (c : CWCoefficients P) (t : Fin P.R × Fin P.M) (i j : Fin (P.L + 1))
    (z : ℂ) : ℂ :=
  (c t i j : ℂ) *
    ((((Polynomial.derivative^[r])
      (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)) *
      (((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ))) ^ k *
      Complex.exp ((Real.log (b.u : ℝ) : ℂ) *
        (((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ))) * z))

def cwComplexSummand (b : BakerPair) (P : CWParameters) (p : ℤ) (q J r k : ℕ)
    (c : CWCoefficients P) (t : Fin P.R × Fin P.M) (i j : Fin (P.L + 1))
    (z : ℂ) : ℂ :=
  (c t i j : ℂ) *
    ((((Polynomial.derivative^[r])
      (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)) *
      (((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ))) ^ k *
      Complex.exp ((((i : ℕ) : ℂ) * (Real.log (b.u : ℝ) : ℂ) +
        ((j : ℕ) : ℂ) * (Real.log (b.v : ℝ) : ℂ)) * z))

def cwAnalyticSummandBound (b : BakerPair) (P : CWParameters) (B K : ℝ) : ℝ :=
  K * (((P.T.factorial : ℝ) *
    Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1))) *
      (2 * (P.L : ℝ) * B) ^ P.T *
      Real.exp (12 * cwAnalyticLogHeight b * (P.L : ℝ) * (P.S : ℝ)))

def cwAnalyticRawBound (b : BakerPair) (P : CWParameters) (B K : ℝ) : ℝ :=
  ((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) * cwAnalyticSummandBound b P B K

theorem cwAnalyticSummandBound_nonneg (b : BakerPair) (P : CWParameters)
    (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    0 ≤ cwAnalyticSummandBound b P B K := by
  unfold cwAnalyticSummandBound
  positivity

theorem cw_threefold_norm_sum_le (P : CWParameters)
    (f : (Fin P.R × Fin P.M) → Fin (P.L + 1) → Fin (P.L + 1) → ℂ)
    (U : ℝ) (hf : ∀ t i j, ‖f t i j‖ ≤ U) :
    ‖∑ t, ∑ i, ∑ j, f t i j‖ ≤
      ((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) * U := by
  classical
  calc
    _ ≤ ∑ _t : Fin P.R × Fin P.M, ∑ _i : Fin (P.L + 1), ∑ _j : Fin (P.L + 1), U := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro t _ht
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _hi
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun j _hj => hf t i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

theorem cw_jet_scaling_norm_le_one (J r : ℕ) :
    ‖((2 : ℂ) ^ (J * r))⁻¹‖ ≤ 1 := by
  simp only [norm_inv, norm_pow, Complex.norm_ofNat]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

theorem cwAnalyticSummand_norm_le (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k : ℕ) (c : CWCoefficients P) (B K : ℝ)
    (hq : 1 ≤ q) (hB : 1 ≤ B) (hp : |(p : ℝ)| ≤ B) (hL : 1 ≤ P.L)
    (hr : r ≤ P.T) (hk : k ≤ P.T) (hK : 0 ≤ K)
    (hcoeff : cwCoefficientBound P c K) (hsupport : cwSupport P J c)
    (hΛ : |cwLinearForm b p q| ≤ 1) (z : ℂ)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ))
    (t : Fin P.R × Fin P.M) (i j : Fin (P.L + 1)) :
    ‖cwAnalyticSummand b P p q J r k c t i j z‖ ≤ cwAnalyticSummandBound b P B K := by
  have hU := cwAnalyticSummandBound_nonneg b P B K (by linarith) hK
  by_cases hc : c t i j = 0
  · simpa only [cwAnalyticSummand, hc, Int.cast_zero, zero_mul, norm_zero] using hU
  have hi : (i : ℕ) * 2 ^ J ≤ P.L := by
    by_contra! hi
    exact hc (hsupport t i j (Or.inl hi))
  have hj : (j : ℕ) * 2 ^ J ≤ P.L := by
    by_contra! hj
    exact hc (hsupport t i j (Or.inr hj))
  have hpoint := cw_scaled_point_norm_le J P.S z hz
  have hfac : (r.factorial : ℝ) ≤ P.T.factorial := by exact_mod_cast Nat.factorial_le hr
  have hd : ‖((Polynomial.derivative^[r])
      (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)‖ ≤
      (P.T.factorial : ℝ) *
        Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1)) := by
    apply (dyadicFeldmanBasis_derivative_eval_norm_le P.R P.M t r _).trans
    exact mul_le_mul hfac
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg P.M)))
      (Real.exp_nonneg _) (by positivity)
  have hfreq : ‖((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ))‖ ≤
      2 * (P.L : ℝ) * B := by
    have hiR : ((i : ℕ) : ℝ) ≤ P.L := by exact_mod_cast (show (i : ℕ) ≤ P.L by omega)
    have hjR : ((j : ℕ) : ℝ) ≤ P.L := by exact_mod_cast (show (j : ℕ) ≤ P.L by omega)
    apply (complex_frequency_norm_le (i : ℕ) (j : ℕ) p q B hq hp).trans
    have hmul := mul_le_mul_of_nonneg_right hjR (show 0 ≤ B by linarith)
    nlinarith [show (0 : ℝ) ≤ P.L from Nat.cast_nonneg P.L]
  have hbase : 1 ≤ 2 * (P.L : ℝ) * B := by
    have hLR : (1 : ℝ) ≤ P.L := by exact_mod_cast hL
    nlinarith
  have hf : ‖(((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ))) ^ k‖ ≤
      (2 * (P.L : ℝ) * B) ^ P.T := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hfreq k).trans (pow_le_pow_right₀ hbase hk)
  have he : ‖Complex.exp ((Real.log (b.u : ℝ) : ℂ) *
      (((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ))) * z)‖ ≤
      Real.exp (12 * cwAnalyticLogHeight b * (P.L : ℝ) * (P.S : ℝ)) := by
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr
      (cw_analytic_phase_norm_le b p q P.L P.S J (i : ℕ) (j : ℕ) z hq hΛ hi hj hz))
  have hcoef : ‖(c t i j : ℂ)‖ ≤ K := by
    simpa only [Complex.norm_intCast] using hcoeff t i j
  simp only [cwAnalyticSummand, cwAnalyticSummandBound, norm_mul]
  exact mul_le_mul hcoef
    (mul_le_mul (mul_le_mul hd hf (norm_nonneg _) (by positivity)) he
      (norm_nonneg _) (by positivity)) (by positivity) hK

/-- The actual triple sum, including its dyadic prefactor, satisfies the raw product bound. -/
theorem cwAnalyticJet_norm_le_raw (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k : ℕ) (c : CWCoefficients P) (B K : ℝ)
    (hq : 1 ≤ q) (hB : 1 ≤ B) (hp : |(p : ℝ)| ≤ B) (hL : 1 ≤ P.L)
    (hr : r ≤ P.T) (hk : k ≤ P.T) (hK : 0 ≤ K)
    (hcoeff : cwCoefficientBound P c K) (hsupport : cwSupport P J c)
    (hΛ : |cwLinearForm b p q| ≤ 1) (z : ℂ)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ)) :
    ‖cwAnalyticJet b P p q J r k c z‖ ≤ cwAnalyticRawBound b P B K := by
  have hsum := cw_threefold_norm_sum_le P
    (fun t i j => cwAnalyticSummand b P p q J r k c t i j z)
    (cwAnalyticSummandBound b P B K)
    (cwAnalyticSummand_norm_le b P p q J r k c B K hq hB hp hL hr hk hK
      hcoeff hsupport hΛ z hz)
  change ‖((2 : ℂ) ^ (J * r))⁻¹ *
    ∑ t, ∑ i, ∑ j, cwAnalyticSummand b P p q J r k c t i j z‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul (cw_jet_scaling_norm_le_one J r) hsum (norm_nonneg _) (by norm_num)).trans
    (by simpa only [one_mul, cwAnalyticRawBound] using le_rfl)

theorem cwAnalyticRawBound_le_exp (b : BakerPair) (ν : ℕ) (B a : ℝ)
    (hν : 2 ≤ ν) (hB0 : cwSeedHeightThreshold b.degree ν 1 ≤ B) :
    cwAnalyticRawBound b (cwParameters b.degree ν B) B (Real.exp (a * cwScale ν 7 B)) ≤
      Real.exp ((a + 360 * (b.degree : ℝ) + 24 * cwAnalyticLogHeight b + 5) *
        cwScale ν 7 B) := by
  have hh := cw_analytic_outer_sum_budget b.degree ν B a (cwAnalyticLogHeight b)
    hν hB0 (by linarith [cwAnalyticLogHeight_one_le b])
  dsimp only at hh
  unfold cwAnalyticRawBound cwAnalyticSummandBound
  convert hh using 1
  ring

/-- Closed outer growth bound for all ordinary jet orders r,k≤T. -/
theorem cwAnalyticJet_norm_le_exp (b : BakerPair) (ν : ℕ) (B a : ℝ)
    (hν : 2 ≤ ν) (hB0 : cwSeedHeightThreshold b.degree ν 1 ≤ B)
    (p : ℤ) (q J r k : ℕ) (hq : 1 ≤ q) (hheight : logarithmicHeight p q ≤ B)
    (c : CWCoefficients (cwParameters b.degree ν B))
    (hr : r ≤ (cwParameters b.degree ν B).T) (hk : k ≤ (cwParameters b.degree ν B).T)
    (hcoeff : cwCoefficientBound (cwParameters b.degree ν B) c (Real.exp (a * cwScale ν 7 B)))
    (hsupport : cwSupport (cwParameters b.degree ν B) J c)
    (hΛ : |cwLinearForm b p q| ≤ 1) (z : ℂ)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * ((cwParameters b.degree ν B).S : ℝ)) :
    ‖cwAnalyticJet b (cwParameters b.degree ν B) p q J r k c z‖ ≤
      Real.exp ((a + 360 * (b.degree : ℝ) + 24 * cwAnalyticLogHeight b + 5) *
        cwScale ν 7 B) := by
  have hB := (cw_seed_threshold_bounds b.degree ν 1 B hB0).1
  have hp : |(p : ℝ)| ≤ B := (max_le_iff.mp (max_le_iff.mp hheight).1).1
  have hL : 1 ≤ (cwParameters b.degree ν B).L := one_le_pow₀ (by omega)
  exact (cwAnalyticJet_norm_le_raw b _ p q J r k c B _ hq (by linarith) hp hL hr hk
    (Real.exp_pos _).le hcoeff hsupport hΛ z hz).trans (cwAnalyticRawBound_le_exp b ν B a hν hB0)

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticSummandBound_nonneg
#print axioms LambertDigits.Transcendence.LinearForms.cw_threefold_norm_sum_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_jet_scaling_norm_le_one
#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticSummand_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticJet_norm_le_raw
#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticRawBound_le_exp
#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticJet_norm_le_exp
