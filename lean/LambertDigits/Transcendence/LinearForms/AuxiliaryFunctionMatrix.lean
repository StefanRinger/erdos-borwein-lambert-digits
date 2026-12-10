import LambertDigits.Transcendence.LinearForms.SiegelWhole
import LambertDigits.Transcendence.LinearForms.FeldmanIntegrality
import LambertDigits.Transcendence.LinearForms.KummerJets
import LambertDigits.Transcendence.LinearForms.Parameter
import Mathlib.NumberTheory.NumberField.House

/-!
# The concrete integer auxiliary-function matrix

The unknowns lie in ℤ. The existence theorem contains the exact Siegel
matrix norm. The uniform logarithmic estimate is not part of this theorem.
-/

noncomputable section

open scoped BigOperators Matrix NumberField

namespace LambertDigits.Transcendence.LinearForms

attribute [local instance] Matrix.seminormedAddCommGroup

abbrev CWSeedRows (P : CWParameters) := Fin P.T × Fin P.T × Fin P.S
abbrev CWSeedCols (P : CWParameters) := (Fin P.R × Fin P.M) × Fin (P.L + 1) × Fin (P.L + 1)

def cwSeedDenominator (P : CWParameters) (q : ℕ) : ℕ :=
  feldmanLcm P.R ^ P.T * q ^ P.T

theorem cwSeedDenominator_pos (P : CWParameters) {q : ℕ} (hq : 1 ≤ q) :
    0 < cwSeedDenominator P q :=
  Nat.mul_pos (pow_pos (feldmanLcm_pos P.R) _) (pow_pos (by omega) _)

/-- The frequency denominators are cleared exactly, without a size estimate. -/
theorem frequency_common_denominator_int {F : Type*} [Field F] [CharZero F]
    (i j : ℕ) (p : ℤ) (q k T : ℕ) (hq : 1 ≤ q) (hk : k ≤ T) :
    (q : F) ^ T * ((i : F) + (j : F) * ((p : F) / (q : F))) ^ k =
      (((q : ℤ) ^ (T - k) * ((q : ℤ) * (i : ℤ) + (j : ℤ) * p) ^ k : ℤ) : F) := by
  have hq0 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hfreq : (i : F) + (j : F) * ((p : F) / (q : F)) =
      ((q : F) * (i : F) + (j : F) * (p : F)) / (q : F) := by field_simp
  rw [hfreq, div_pow, show (q : F) ^ T = (q : F) ^ (T - k) * (q : F) ^ k by
    rw [← pow_add, Nat.sub_add_cancel hk]]
  push_cast
  field_simp

def cwSeedEntry (b : BakerPair) (P : CWParameters) (p : ℤ) (q : ℕ)
    (row : CWSeedRows P) (col : CWSeedCols P) : b.K :=
  (cwSeedDenominator P q : b.K) *
    (((Polynomial.derivative^[(row.1 : ℕ)])
      (dyadicFeldmanBasis (F := b.K) P.R P.M col.1)).eval ((row.2.2 : ℕ) : b.K)) *
    (((col.2.1 : ℕ) : b.K) + ((col.2.2 : ℕ) : b.K) * ((p : b.K) / (q : b.K))) ^
      (row.2.1 : ℕ) *
    b.u ^ ((col.2.1 : ℕ) * (row.2.2 : ℕ)) *
    b.v ^ ((col.2.2 : ℕ) * (row.2.2 : ℕ))

/-- Every matrix entry actually used is an algebraic integer. -/
theorem cwSeedEntry_isIntegral (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q : ℕ) (hq : 1 ≤ q) (row : CWSeedRows P) (col : CWSeedCols P) :
    IsIntegral ℤ (cwSeedEntry b P p q row col) := by
  have hu : IsIntegral ℤ b.u :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := b.K) (B := ℝ)).mp b.u_integral
  have hv : IsIntegral ℤ b.v :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := b.K) (B := ℝ)).mp b.v_integral
  obtain ⟨z, hz⟩ := feldmanBasis_common_denominator_eval_nat_int (F := b.K)
    P.R (col.1.1 : ℕ) ((col.1.2 : ℕ) + 1) (row.2.2 : ℕ) (row.1 : ℕ) P.T
    (Nat.le_of_lt row.1.isLt)
  change (feldmanLcm P.R : b.K) ^ P.T *
    (((Polynomial.derivative^[(row.1 : ℕ)])
      (dyadicFeldmanBasis (F := b.K) P.R P.M col.1)).eval ((row.2.2 : ℕ) : b.K)) =
    (z : b.K) at hz
  have hf := frequency_common_denominator_int (F := b.K)
    (col.2.1 : ℕ) (col.2.2 : ℕ) p q (row.2.1 : ℕ) P.T hq (Nat.le_of_lt row.2.1.isLt)
  have heq : cwSeedEntry b P p q row col =
      (z : b.K) *
        ((((q : ℤ) ^ (P.T - (row.2.1 : ℕ)) *
          ((q : ℤ) * (col.2.1 : ℕ) + (col.2.2 : ℕ) * p) ^ (row.2.1 : ℕ)) : ℤ) : b.K) *
        b.u ^ ((col.2.1 : ℕ) * (row.2.2 : ℕ)) *
        b.v ^ ((col.2.2 : ℕ) * (row.2.2 : ℕ)) := by
    rw [← hz, ← hf]
    simp only [cwSeedEntry, cwSeedDenominator, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [heq]
  exact (((isIntegral_intCast z).mul (isIntegral_intCast _)).mul (hu.pow _)).mul (hv.pow _)

def cwSeedIntegerMatrix (b : BakerPair) (P : CWParameters) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    Matrix (CWSeedRows P) (CWSeedCols P) (𝓞 b.K) := fun row col =>
  ⟨cwSeedEntry b P p q row col, cwSeedEntry_isIntegral b P p q hq row col⟩

def cwIntegralBasis (b : BakerPair) : Module.Basis (b.K →+* ℂ) ℤ (𝓞 b.K) :=
  (NumberField.RingOfIntegers.basis b.K).reindex (NumberField.equivReindex b.K).symm

def cwSeedIntegerCoordinateMatrix (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q : ℕ) (hq : 1 ≤ q) : Matrix (CWSeedRows P × (b.K →+* ℂ)) (CWSeedCols P) ℤ :=
  integerCoordinateMatrix (cwIntegralBasis b) (cwSeedIntegerMatrix b P p q hq)

def cwSeedSiegelBound (b : BakerPair) (P : CWParameters) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) : ℝ :=
  (((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) *
    max 1 ‖cwSeedIntegerCoordinateMatrix b P p q hq‖) ^
      (((b.degree * P.T ^ 2 * P.S : ℕ) : ℝ) /
        (((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) -
          ((b.degree * P.T ^ 2 * P.S : ℕ) : ℝ)))

set_option backward.isDefEq.respectTransparency.types false in
/-- The integer rectangular system gives the required actual initial jets. -/
theorem cwSeed_kernel_gives_jets (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q : ℕ) (hq : 1 ≤ q) (c : CWSeedCols P → ℤ)
    (hker : ∀ row, ∑ col, c col • cwSeedIntegerMatrix b P p q hq row col = 0) :
    cwIntegerJets b P p q 0 (fun t i j => c (t, i, j)) := by
  classical
  intro r k s hrs hs _hodd
  simp only [pow_zero, mul_one, one_mul] at hrs hs
  have hr : r < P.T := by omega
  have hk : k < P.T := by omega
  let row : CWSeedRows P := (⟨r, hr⟩, ⟨k, hk⟩, ⟨s, hs⟩)
  have hsum : ∑ col, (c col : b.K) * cwSeedEntry b P p q row col = 0 := by
    let f : (𝓞 b.K) →ₐ[ℤ] b.K := IsScalarTower.toAlgHom ℤ (𝓞 b.K) b.K
    have hh := congrArg f (hker row)
    simp only [map_sum, map_zero] at hh
    have hterm (col : CWSeedCols P) :
        f (c col • cwSeedIntegerMatrix b P p q hq row col) =
          (c col : b.K) * cwSeedEntry b P p q row col := by
      change ((c col • (⟨cwSeedEntry b P p q row col,
        cwSeedEntry_isIntegral b P p q hq row col⟩ : integralClosure ℤ b.K) :
        integralClosure ℤ b.K) : b.K) = _
      rw [Subalgebra.coe_smul]
      exact zsmul_eq_mul _ _
    simpa only [hterm] using hh
  have heq : (∑ col, (c col : b.K) * cwSeedEntry b P p q row col) =
      (cwSeedDenominator P q : b.K) *
        cwAlgebraicMoment b P p q 0 r k s (fun t i j => c (t, i, j)) 1 0 := by
    simp only [CWSeedCols, cwSeedEntry, row, cwAlgebraicMoment, cwAlgebraicWeight,
      Fintype.sum_prod_type, pow_zero, div_one, one_mul, add_zero,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [heq] at hsum
  have hD0 : (cwSeedDenominator P q : b.K) ≠ 0 := by
    exact_mod_cast (cwSeedDenominator_pos P hq).ne'
  have hmoment := (mul_eq_zero.mp hsum).resolve_left hD0
  rw [cwJet_nat_eq_algebraicMoment, hmoment]
  simp

/-- A nonzero auxiliary function with the exact existing Siegel
bound. No smallness of a linear form in logarithms is needed. -/
theorem cw_integer_auxiliary_matrix_bound (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q : ℕ) (hq : 1 ≤ q)
    (hsize : b.degree * P.T ^ 2 * P.S < P.R * P.M * (P.L + 1) ^ 2)
    (hrows : 0 < b.degree * P.T ^ 2 * P.S) :
    ∃ c : CWCoefficients P, cwSupport P 0 c ∧ cwNonzero P c ∧
      cwCoefficientBound P c (cwSeedSiegelBound b P p q hq) ∧
      cwIntegerJets b P p q 0 c := by
  classical
  have hrowcard : Fintype.card (CWSeedRows P) * Fintype.card (b.K →+* ℂ) =
      b.degree * P.T ^ 2 * P.S := by
    simp only [CWSeedRows, Fintype.card_prod, Fintype.card_fin,
      NumberField.Embeddings.card, b.degree_eq]
    ring
  have hcolcard : Fintype.card (CWSeedCols P) = P.R * P.M * (P.L + 1) ^ 2 := by
    simp only [CWSeedCols, Fintype.card_prod, Fintype.card_fin]
    ring
  obtain ⟨v, hv, hkernel, hnorm⟩ := exists_ne_zero_integer_solution_norm_le
    (cwIntegralBasis b) (cwSeedIntegerMatrix b P p q hq)
    (by rw [hrowcard, hcolcard]; exact hsize)
    (by rw [hrowcard]; exact hrows)
  let c : CWCoefficients P := fun t i j => v (t, i, j)
  refine ⟨c, ?_, ?_, ?_, cwSeed_kernel_gives_jets b P p q hq v hkernel⟩
  · intro t i j hbad
    have hi := i.isLt
    have hj := j.isLt
    simp only [pow_zero, mul_one] at hbad
    omega
  · change ∃ t i j, c t i j ≠ 0
    by_contra! hzero
    apply hv
    funext col
    exact hzero col.1 col.2.1 col.2.2
  · intro t i j
    have hcomp := norm_le_pi_norm v (t, i, j)
    have hb : ‖v‖ ≤ cwSeedSiegelBound b P p q hq := by
      simpa only [hrowcard, hcolcard, cwSeedSiegelBound,
        cwSeedIntegerCoordinateMatrix] using hnorm
    have heq : |(c t i j : ℝ)| = ‖v (t, i, j)‖ := by
      simp only [c, Int.norm_eq_abs, Int.cast_abs]
    rw [heq]
    exact hcomp.trans hb

/-- The specified CW parameters automatically satisfy the Siegel dimension conditions. -/
theorem cw_integer_auxiliary_for_parameters (b : BakerPair) (ν : ℕ) (B : ℝ)
    (hν : 384 * b.degree + 4 ≤ ν) (hB : 2 ≤ B)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    let P := cwParameters b.degree ν B
    ∃ c : CWCoefficients P, cwSupport P 0 c ∧ cwNonzero P c ∧
      cwCoefficientBound P c (cwSeedSiegelBound b P p q hq) ∧
      cwIntegerJets b P p q 0 c := by
  let P := cwParameters b.degree ν B
  have hf := cw_parameter_facts b.degree ν B (Nat.succ_le_iff.mpr b.degree_pos) hν hB
  have hrows : 0 < b.degree * P.T ^ 2 * P.S :=
    Nat.mul_pos (Nat.mul_pos b.degree_pos (pow_pos hf.T_pos 2)) hf.S_pos
  have hmargin := cw_dimension_margin b.degree ν B (by omega) hB
  have hsize : b.degree * P.T ^ 2 * P.S < P.R * P.M * (P.L + 1) ^ 2 := by
    change 6 * b.degree * P.T ^ 2 * P.S ≤ _ at hmargin
    nlinarith
  exact cw_integer_auxiliary_matrix_bound b P p q hq hsize hrows

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwSeedDenominator_pos
#print axioms LambertDigits.Transcendence.LinearForms.frequency_common_denominator_int
#print axioms LambertDigits.Transcendence.LinearForms.cwSeedEntry_isIntegral
#print axioms LambertDigits.Transcendence.LinearForms.cwSeed_kernel_gives_jets
#print axioms LambertDigits.Transcendence.LinearForms.cw_integer_auxiliary_matrix_bound
#print axioms LambertDigits.Transcendence.LinearForms.cw_integer_auxiliary_for_parameters
