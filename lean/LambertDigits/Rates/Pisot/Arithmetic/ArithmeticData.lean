import LambertDigits.Rates.Pisot.Arithmetic.Source
import LambertDigits.Normality.Divergence.Pisot.SignedField
import LambertDigits.Normality.Divergence.Exponential.RoughSites

/-! The genuine signed protocol and its exact forward ModelData view.
Its tail event is unused by this arithmetic/atom carrier; the actual
bilateral reconstruction is a separate, proved matrix-moment input. -/
noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators Topology

namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)

/-- The actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativeDilation (Y : ℕ) := ↥(Ioc (multiplicativeD d padding Y / 2) (multiplicativeD d padding Y))
/-- The actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativeForwardOffset (Y : ℕ) :=
  Fin (multiplicativeD d padding Y * (multiplicativeLPrime d padding Y + 1) + 1)
/-- The actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativeForwardSource (Y : ℕ) :=
  multiplicativeForwardOffset d padding Y → ℕ
/-- The actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativePivotRecord (Y : ℕ) :=
  multiplicativeDilation d padding Y → Fin (multiplicativeLPrime d padding Y + 1)

/-- The actual forward arithmetic data inside the complete signed source. -/
def multiplicativeForwardIndex (Y : ℕ)
    (t : multiplicativeForwardOffset d padding Y) : ↥(multiplicativeShifts d padding Y) :=
  ⟨(t.val : ℤ), by
    apply mem_Icc.mpr
    constructor
    · have := Int.natCast_nonneg t.val
      have := Int.natCast_nonneg ((multiplicativeH d padding Y + 1) * multiplicativeD d padding Y)
      omega
    · have ht : t.val ≤ multiplicativeD d padding Y * (multiplicativeLPrime d padding Y + 1) :=
        Nat.lt_succ_iff.mp t.isLt
      exact_mod_cast ht⟩

/-- The actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_forward_index_injective (Y : ℕ) :
    Function.Injective (multiplicativeForwardIndex d padding Y) := by
  intro t u he
  have h := congrArg Subtype.val he
  change (t.val : ℤ) = (u.val : ℤ) at h
  exact Fin.ext (by exact_mod_cast h)

/-- The actual forward arithmetic data inside the complete signed source. -/
def multiplicativeForwardProjection (Y : ℕ)
    (x : multiplicativeField d padding Y) : multiplicativeForwardSource d padding Y :=
  fun t => x (multiplicativeForwardIndex d padding Y t)

/-- The actual forward arithmetic data inside the complete signed source. -/
def multiplicativeProtocol {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y s : ℕ) :=
  signedPaperProtocol d (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y))
    (multiplicativeD d padding Y) (multiplicativePrimes d padding Y) (multiplicativeShifts d padding Y) s

/-- The actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativeRemainderCode {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y s : ℕ) :=
  Fin (multiplicativeProtocol d padding Y s).alphabet.card

/-- The actual forward arithmetic data inside the complete signed source. -/
def multiplicativeSite (Y s : ℕ) (r : multiplicativeDilation d padding Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime d padding Y))) : multiplicativeForwardOffset d padding Y :=
  ⟨ceilingSourceOffset r s j, by
    have hr := mem_Ioc.mp r.2
    have hj := (mem_Ioc.mp j.2).2
    exact (ceilingSourceOffset_lt (by omega : 0 < (r : ℕ)) hr.2 hj s).trans
      (Nat.lt_succ_self _)⟩

/-- The actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_site_eq (Y s : ℕ) (r : multiplicativeDilation d padding Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime d padding Y))) :
    (multiplicativeSite d padding Y s r j : ℕ) = (r : ℕ) * (j : ℕ) +
      (ceilIndex (r : ℕ) s * (r : ℕ) - s) := by
  have hr := mem_Ioc.mp r.2
  have h := mul_ceilIndex_eq_residueOffset (by omega : 0 < (r : ℕ)) (Nat.ModEq.refl s)
  have he : ceilIndex (r : ℕ) s * (r : ℕ) - s = ceilingResidueOffset r s := by
    rw [Nat.mul_comm, h]
    omega
  change ceilingSourceOffset r s j = _
  rw [he]
  unfold ceilingSourceOffset
  omega

/-- The actual forward arithmetic data inside the complete signed source. -/
def multiplicativeForwardCoefficient {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) 
    (Y s : ℕ) (w : multiplicativeRemainderCode d padding Y s) (r : multiplicativeDilation d padding Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime d padding Y))) : ℝ :=
  let t := multiplicativeSite d padding Y s r j
  (((multiplicativeProtocol d padding Y s).decode w
    (multiplicativeForwardIndex d padding Y t)).expand (frameworkModulus (multiplicativeD d padding Y))
      (s + signedRemainderRepresentative (frameworkModulus (multiplicativeD d padding Y)) (t.val : ℤ)) 0).value d r

/-- The actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativePivotSelection {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) :=
  ∀ Y s, multiplicativeRemainderCode d padding Y s → multiplicativeForwardSource d padding Y →
    multiplicativePivotRecord d padding Y

/-- The actual forward arithmetic data inside the complete signed source. -/
def multiplicativeArithmeticData {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding) : ModelData d where
  D := multiplicativeD d padding
  L := multiplicativeEll d padding
  J := multiplicativeLPrime d padding
  Q := fun Y => frameworkModulus (multiplicativeD d padding Y)
  w := LambertDigits.Rates.Arithmetic.w d
  z := LambertDigits.Rates.Arithmetic.z d
  remainderSize := fun Y s => (multiplicativeProtocol d padding Y s).alphabet.card
  remainder := fun Y s => (multiplicativeProtocol d padding Y s).encode
  coefficient := multiplicativeForwardCoefficient d padding
  site := multiplicativeSite d padding
  site_eq := multiplicative_site_eq d padding
  pivotCounts := pivot
  theta := theta

  tailEvent := fun _ _ _ => False

/-- Exact parameter equalities for the optimized signed arithmetic carrier. -/
structure HasOptimizedSignedParameters {d : MStarDataDiv a}
    (C : ModelData d) (padding : ℝ) : Prop where
  D_eq : C.D = multiplicativeD d padding
  L_eq : C.L = multiplicativeEll d padding
  J_eq : C.J = multiplicativeLPrime d padding
  Q_eq : C.Q = LambertDigits.Rates.Arithmetic.Q d
  w_eq : C.w = LambertDigits.Rates.Arithmetic.w d
  z_eq : C.z = LambertDigits.Rates.Arithmetic.z d

/-- The actual carrier has exactly the optimized signed parameters. -/
theorem multiplicative_arithmetic_data_parameter {a : ℕ} (d : MStarDataDiv a)
    (padding : ℝ) (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding) :
    HasOptimizedSignedParameters (multiplicativeArithmeticData d padding theta pivot) padding := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  funext Y
  exact modulus_eq_active d padding Y

/-- The actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_arithmetic_data_primes {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding) (Y : ℕ) :
    (multiplicativeArithmeticData d padding theta pivot).primes Y =
      multiplicativePrimes d padding Y :=
  rfl

/-- The actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_arithmetic_data_mean {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding) (Y : ℕ) :
    (multiplicativeArithmeticData d padding theta pivot).mean Y =
      multiplicativeModelMass d padding Y := by
  unfold ModelData.mean
  rw [multiplicative_arithmetic_data_primes]
  exact (multiplicative_model_mass_eq_sum d padding Y).symm

/-- The actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_site_mem_signed_read_mask (Y s : ℕ)
    (r : multiplicativeDilation d padding Y) (j : ↥(Ioc 0 (multiplicativeLPrime d padding Y))) :
    ((multiplicativeSite d padding Y s r j).val : ℤ) ∈
      signedReadMask (multiplicativeD d padding Y) (multiplicativeShifts d padding Y) s := by
  refine mem_filter.mpr ⟨(multiplicativeForwardIndex d padding Y _).property, r, r.property, ?_⟩
  have hr : 0 < (r : ℕ) := by have := (mem_Ioc.mp r.property).1; omega
  have h := ceilingSourceOffset_self_numerator hr s j
  have hcast : (s : ℤ) + ((multiplicativeSite d padding Y s r j).val : ℤ) =
      (r : ℤ) * ((ceilIndex r s + (j : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast h.symm
  rw [hcast]
  exact dvd_mul_right _ _

#print axioms multiplicative_arithmetic_data_parameter
#print axioms multiplicative_site_mem_signed_read_mask

end LambertDigits.Rates.Pisot.Arithmetic
