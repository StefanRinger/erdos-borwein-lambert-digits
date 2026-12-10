import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.SpectralScale

noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
namespace LambertDigits.Foundations.Analytic

/-- The absolute base used to compare all three spectral scales. -/
def graphCompressionBase (C : ℝ) : ℝ := max 4 C

/-- The common radius before absorbing the fixed scalar into the Jth power. -/
def graphCompressionRadius (C K W : ℝ) (J : ℕ) : ℝ :=
  Real.exp 1 * (2 * (K * (graphCompressionBase C * Real.sqrt W)^J))

/-- Paper: as:norm, a common absolute-base radius dominates the single-block, localized-square and moment spectral thresholds.
-/
theorem graphCompressionScaleBounds (C K W : ℝ) (J : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hW : 1 ≤ W) :
    0 ≤ graphCompressionRadius C K W J ∧
      2*K ≤ graphCompressionRadius C K W J ∧
      4*K^2*(8*W)^J ≤ (graphCompressionRadius C K W J)^2 ∧
      Real.exp 1*(K*(C*Real.sqrt W)^J) ≤ graphCompressionRadius C K W J := by
  let B := graphCompressionBase C * Real.sqrt W
  have hs : 1 ≤ Real.sqrt W := by simpa using Real.sqrt_le_sqrt hW
  have hbase : 4 ≤ graphCompressionBase C := le_max_left _ _
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have hBJ : 1 ≤ B^J := one_le_pow₀ hB
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hBsquare : 8*W ≤ B^2 := by
    have hW0 : 0 ≤ W := by linarith
    have hx : 0 ≤ ((graphCompressionBase C)^2-8)*W := mul_nonneg (by nlinarith) hW0
    have hsq := Real.sq_sqrt hW0
    dsimp [B]
    nlinarith
  have hp : (8*W)^J ≤ (B^J)^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 8*W) hBsquare J
    simpa only [← pow_mul,Nat.mul_comm 2 J] using hh
  have hlarge : 2*K*B^J ≤ graphCompressionRadius C K W J := by
    have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ 2*(K*B^J) by positivity)
    simpa only [one_mul,mul_assoc,graphCompressionRadius,B] using hh
  refine ⟨by unfold graphCompressionRadius graphCompressionBase; positivity, ?_, ?_, ?_⟩
  · exact (le_mul_of_one_le_right (by positivity : 0≤2*K) hBJ).trans hlarge
  · calc
      _ ≤ (2*K*B^J)^2 := by
        have hh := mul_le_mul_of_nonneg_left hp (show 0≤4*K^2 by positivity)
        nlinarith
      _ ≤ _ := (sq_le_sq₀ (by positivity) (by unfold graphCompressionRadius graphCompressionBase; positivity)).mpr hlarge
  · have hb : C*Real.sqrt W ≤ B := mul_le_mul_of_nonneg_right (le_max_right 4 C) (Real.sqrt_nonneg _)
    have hp := pow_le_pow_left₀ (by positivity : 0≤C*Real.sqrt W) hb J
    have hmul := mul_le_mul_of_nonneg_left hp hK
    have hn : 0 ≤ K*B^J := by positivity
    unfold graphCompressionRadius
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    change K*(C*Real.sqrt W)^J ≤ 2*(K*B^J)
    linarith

/-- Paper: as:norm, the fixed resolvent scalar is absorbed into one absolute base whenever the literal number of columns is positive.
-/
theorem graphCompressionScaleAbsorb (C K W : ℝ) (J : ℕ)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hJ : 1 ≤ J) :
    3*graphCompressionRadius C K W J ≤
      K*((6*Real.exp 1*graphCompressionBase C)*Real.sqrt W)^J := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hf : 6*Real.exp 1 ≤ (6*Real.exp 1)^J := le_self_pow₀ (by linarith) (by omega)
  have hb : 0 ≤ graphCompressionBase C*Real.sqrt W := by
    unfold graphCompressionBase
    positivity
  have hh := mul_le_mul_of_nonneg_right hf (mul_nonneg hK (pow_nonneg hb J))
  have hid : (6*Real.exp 1*graphCompressionBase C)*Real.sqrt W =
      (6*Real.exp 1)*(graphCompressionBase C*Real.sqrt W) := by ring
  rw [hid,mul_pow]
  unfold graphCompressionRadius
  nlinarith

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.graphCompressionScaleBounds
#print axioms LambertDigits.Foundations.Analytic.graphCompressionScaleAbsorb
