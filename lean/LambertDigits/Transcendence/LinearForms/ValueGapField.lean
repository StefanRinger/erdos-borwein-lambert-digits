import LambertDigits.Transcendence.LinearForms.Basis
import LambertDigits.Transcendence.LinearForms.KummerCoefficients
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! # The fixed number field and the actual half-lattice jets

The fixed number field Q(√u,√v)
suffices for the value gap; its actual finite degree may enter the constant. This module does not yet assert a uniform size estimate.
-/

noncomputable section

open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

theorem bakerPair_sqrt_u_isIntegral (b : BakerPair) :
    IsIntegral ℤ (Real.sqrt (b.u : ℝ)) := by
  apply IsIntegral.of_pow (n := 2) (by norm_num)
  rw [Real.sq_sqrt (by linarith [b.u_gt_one])]
  exact b.u_integral

theorem bakerPair_sqrt_v_isIntegral (b : BakerPair) :
    IsIntegral ℤ (Real.sqrt (b.v : ℝ)) := by
  apply IsIntegral.of_pow (n := 2) (by norm_num)
  rw [Real.sq_sqrt (by linarith [b.v_gt_one])]
  exact b.v_integral

/-- The fixed real number field contains only the two required roots. -/
def cwRootField (b : BakerPair) : Subfield ℝ :=
  (IntermediateField.adjoin ℚ {Real.sqrt (b.u : ℝ), Real.sqrt (b.v : ℝ)}).toSubfield

instance cwRootField_finiteDimensional (b : BakerPair) :
    FiniteDimensional ℚ (cwRootField b) := by
  change FiniteDimensional ℚ
    (IntermediateField.adjoin ℚ {Real.sqrt (b.u : ℝ), Real.sqrt (b.v : ℝ)})
  exact IntermediateField.finiteDimensional_adjoin_pair
    (bakerPair_sqrt_u_isIntegral b).tower_top
    (bakerPair_sqrt_v_isIntegral b).tower_top

instance cwRootField_numberField (b : BakerPair) : NumberField (cwRootField b) := {}

def cwRootU (b : BakerPair) : cwRootField b :=
  ⟨Real.sqrt (b.u : ℝ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩

def cwRootV (b : BakerPair) : cwRootField b :=
  ⟨Real.sqrt (b.v : ℝ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩

@[simp] theorem cwRootU_coe (b : BakerPair) :
    (cwRootU b : ℝ) = Real.sqrt (b.u : ℝ) := rfl

@[simp] theorem cwRootV_coe (b : BakerPair) :
    (cwRootV b : ℝ) = Real.sqrt (b.v : ℝ) := rfl

theorem cwRootU_isIntegral (b : BakerPair) : IsIntegral ℤ (cwRootU b) :=
  (isIntegral_algebraMap_iff (R := ℤ) (A := cwRootField b) (B := ℝ)).mp
    (bakerPair_sqrt_u_isIntegral b)

theorem cwRootV_isIntegral (b : BakerPair) : IsIntegral ℤ (cwRootV b) :=
  (isIntegral_algebraMap_iff (R := ℤ) (A := cwRootField b) (B := ℝ)).mp
    (bakerPair_sqrt_v_isIntegral b)

theorem exp_log_nat_half (u : ℝ) (hu : 0 < u) (i s : ℕ) :
    Real.exp (((i : ℝ) * Real.log u) * ((s : ℝ) / 2)) =
      Real.sqrt u ^ (i * s) := by
  have h : ((i : ℝ) * Real.log u) * ((s : ℝ) / 2) =
      ((i * s : ℕ) : ℝ) * (Real.log u / 2) := by push_cast; ring
  rw [h, Real.exp_nat_mul, Real.exp_half, Real.exp_log hu]

theorem exp_two_logs_nat_half (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (i j s : ℕ) :
    Real.exp (((i : ℝ) * Real.log u + (j : ℝ) * Real.log v) *
      ((s : ℝ) / 2)) = Real.sqrt u ^ (i * s) * Real.sqrt v ^ (j * s) := by
  rw [add_mul, Real.exp_add, exp_log_nat_half u hu, exp_log_nat_half v hv]

/-- The actual half-lattice jet as an element of the fixed algebraic field. -/
def cwHalfJetAlgebraic (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q J r k s : ℕ) (c : CWCoefficients P) : cwRootField b :=
  ((2 : cwRootField b) ^ (J * r))⁻¹ *
    ∑ t, ∑ i, ∑ j, (c t i j : cwRootField b) *
      ((((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := cwRootField b) P.R P.M t)).eval
            ((s : cwRootField b) / (2 : cwRootField b) ^ (J + 1))) *
        (((i : ℕ) : cwRootField b) + ((j : ℕ) : cwRootField b) *
          ((p : cwRootField b) / (q : cwRootField b))) ^ k *
        (cwRootU b ^ ((i : ℕ) * s) * cwRootV b ^ ((j : ℕ) * s)))

/-- The embedding gives exactly the real half-lattice jet used in the contract. -/
theorem cwHalfJetAlgebraic_coe (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q J r k s : ℕ) (c : CWCoefficients P) :
    (cwHalfJetAlgebraic b P p q J r k s c : ℝ) =
      cwJet b P p q J r k c ((s : ℝ) / 2) := by
  have hu : 0 < (b.u : ℝ) := by linarith [b.u_gt_one]
  have hv : 0 < (b.v : ℝ) := by linarith [b.v_gt_one]
  have harg : (s : ℝ) / (2 : ℝ) ^ (J + 1) =
      ((s : ℝ) / 2) / (2 : ℝ) ^ J := by
    rw [div_div, pow_succ]
    ring
  change (cwRootField b).subtype (cwHalfJetAlgebraic b P p q J r k s c) = _
  simp only [cwHalfJetAlgebraic, cwJet, map_mul, map_inv₀, map_pow,
    map_ofNat, map_sum, map_intCast, map_add, map_natCast, map_div₀,
    Subfield.subtype_apply, cwRootU_coe, cwRootV_coe,
    subfield_eval_iterate_derivative_dyadicFeldmanBasis, harg,
    exp_two_logs_nat_half _ _ hu hv]

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.bakerPair_sqrt_u_isIntegral
#print axioms LambertDigits.Transcendence.LinearForms.bakerPair_sqrt_v_isIntegral
#print axioms LambertDigits.Transcendence.LinearForms.cwRootField_finiteDimensional
#print axioms LambertDigits.Transcendence.LinearForms.cwRootField_numberField
#print axioms LambertDigits.Transcendence.LinearForms.cwRootU_isIntegral
#print axioms LambertDigits.Transcendence.LinearForms.cwRootV_isIntegral
#print axioms LambertDigits.Transcendence.LinearForms.exp_log_nat_half
#print axioms LambertDigits.Transcendence.LinearForms.exp_two_logs_nat_half
#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJetAlgebraic_coe
