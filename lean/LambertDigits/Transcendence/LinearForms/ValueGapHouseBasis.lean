import LambertDigits.Transcendence.LinearForms.ValueGapDenominator
import LambertDigits.Transcendence.LinearForms.FeldmanBounds
import LambertDigits.Transcendence.LinearForms.ParameterBudgets
import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionEntry

/-! # Elementary embedding bounds for half-lattice jets

The estimate
is carried out under every complex embedding of the fixed radical field. Every factor of the actual jet receives an explicit bound.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

def cwRootHouse (b : BakerPair) : ℝ :=
  1 + NumberField.house (cwRootU b) + NumberField.house (cwRootV b)

theorem cwRootHouse_one_le (b : BakerPair) : 1 ≤ cwRootHouse b := by
  unfold cwRootHouse
  linarith [NumberField.house_nonneg (cwRootU b), NumberField.house_nonneg (cwRootV b)]

theorem cwRootU_embedding_norm_le_exp (b : BakerPair) (σ : cwRootField b →+* ℂ) :
    ‖σ (cwRootU b)‖ ≤ Real.exp (cwRootHouse b) := by
  have h := NumberField.norm_embedding_le_house (cwRootU b) σ
  have hV := NumberField.house_nonneg (cwRootV b)
  have he := Real.add_one_le_exp (cwRootHouse b)
  unfold cwRootHouse at *
  linarith

theorem cwRootV_embedding_norm_le_exp (b : BakerPair) (σ : cwRootField b →+* ℂ) :
    ‖σ (cwRootV b)‖ ≤ Real.exp (cwRootHouse b) := by
  have h := NumberField.norm_embedding_le_house (cwRootV b) σ
  have hU := NumberField.house_nonneg (cwRootU b)
  have he := Real.add_one_le_exp (cwRootHouse b)
  unfold cwRootHouse at *
  linarith

/-- Cauchy at a rational node, uniformly over all field homomorphisms. -/
theorem dyadicFeldmanBasis_rational_derivative_embedding_norm_le
    {F : Type*} [Field F] [CharZero F] (σ : F →+* ℂ) (R M : ℕ)
    (t : Fin R × Fin M) (r s Q : ℕ) :
    ‖σ (((Polynomial.derivative^[r])
      (dyadicFeldmanBasis (F := F) R M t)).eval ((s : F) / (Q : F)))‖ ≤
      (r.factorial : ℝ) *
        Real.exp ((M : ℝ) * ((s : ℝ) / (Q : ℝ) + 2 * (R : ℝ) + 1)) := by
  rw [map_eval_iterate_derivative_dyadicFeldmanBasis, map_div₀, map_natCast, map_natCast]
  simpa only [norm_div, Complex.norm_natCast] using
    dyadicFeldmanBasis_derivative_eval_norm_le R M t r ((s : ℂ) / (Q : ℂ))

/-- The rational directional frequency is at most 2LB. -/
theorem frequency_embedding_norm_le {F : Type*} [Field F] [CharZero F]
    (σ : F →+* ℂ) (i j L : ℕ) (p : ℤ) (q : ℕ) (B : ℝ)
    (hi : i ≤ L) (hj : j ≤ L) (hq : 1 ≤ q) (hB : 1 ≤ B) (hp : |(p : ℝ)| ≤ B) :
    ‖σ ((i : F) + (j : F) * ((p : F) / (q : F)))‖ ≤ 2 * (L : ℝ) * B := by
  rw [map_add, map_natCast, map_mul, map_natCast, map_div₀, map_intCast, map_natCast]
  have hiR : (i : ℝ) ≤ L := by exact_mod_cast hi
  have hjR : (j : ℝ) ≤ L := by exact_mod_cast hj
  calc
    _ ≤ (i : ℝ) + (j : ℝ) * B := complex_frequency_norm_le i j p q B hq hp
    _ ≤ (L : ℝ) + (L : ℝ) * B :=
      add_le_add hiR (mul_le_mul_of_nonneg_right hjR (by linarith))
    _ ≤ 2 * (L : ℝ) * B := by nlinarith [show (0 : ℝ) ≤ L from Nat.cast_nonneg L]

/-- The dyadic support bounds the power despite the growing lattice. -/
theorem dyadic_support_exponent_le (L S J i s : ℕ)
    (hi : i * 2 ^ J ≤ L) (hs : s ≤ 2 ^ (J + 1) * S) :
    i * s ≤ 2 * L * S := by
  calc
    i * s ≤ i * (2 ^ (J + 1) * S) := Nat.mul_le_mul_left i hs
    _ = (i * 2 ^ J) * (2 * S) := by rw [pow_succ]; ring
    _ ≤ L * (2 * S) := Nat.mul_le_mul_right _ hi
    _ = 2 * L * S := by ring

theorem cwRoot_powers_embedding_norm_le (b : BakerPair)
    (σ : cwRootField b →+* ℂ) (L S J i j s : ℕ)
    (hi : i * 2 ^ J ≤ L) (hj : j * 2 ^ J ≤ L)
    (hs : s ≤ 2 ^ (J + 1) * S) :
    ‖σ (cwRootU b ^ (i * s) * cwRootV b ^ (j * s))‖ ≤
      Real.exp (4 * cwRootHouse b * (L : ℝ) * (S : ℝ)) := by
  rw [map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow]
  have hu := pow_le_pow_left₀ (norm_nonneg _) (cwRootU_embedding_norm_le_exp b σ) (i * s)
  have hv := pow_le_pow_left₀ (norm_nonneg _) (cwRootV_embedding_norm_le_exp b σ) (j * s)
  have his : i * s ≤ 2 * L * S := dyadic_support_exponent_le L S J i s hi hs
  have hjs : j * s ≤ 2 * L * S := dyadic_support_exponent_le L S J j s hj hs
  have he : ((i * s : ℕ) : ℝ) + ((j * s : ℕ) : ℝ) ≤ 4 * (L : ℝ) * (S : ℝ) := by
    exact_mod_cast (show i * s + j * s ≤ 4 * L * S by nlinarith)
  calc
    _ ≤ Real.exp (cwRootHouse b) ^ (i * s) * Real.exp (cwRootHouse b) ^ (j * s) :=
      mul_le_mul hu hv (by positivity) (by positivity)
    _ = Real.exp ((((i * s : ℕ) : ℝ) + ((j * s : ℕ) : ℝ)) * cwRootHouse b) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right he
        (show 0 ≤ cwRootHouse b by linarith [cwRootHouse_one_le b])
      nlinarith)

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwRootHouse_one_le
#print axioms LambertDigits.Transcendence.LinearForms.cwRootU_embedding_norm_le_exp
#print axioms LambertDigits.Transcendence.LinearForms.cwRootV_embedding_norm_le_exp
#print axioms LambertDigits.Transcendence.LinearForms.dyadicFeldmanBasis_rational_derivative_embedding_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.frequency_embedding_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.dyadic_support_exponent_le
#print axioms LambertDigits.Transcendence.LinearForms.cwRoot_powers_embedding_norm_le
