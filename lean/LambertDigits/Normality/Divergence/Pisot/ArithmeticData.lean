import LambertDigits.Normality.Divergence.Pisot.Source
import LambertDigits.Normality.Divergence.Pisot.SignedField
import LambertDigits.Normality.Divergence.Exponential.RoughSites

/-! The genuine signed protocol and its exact forward ModelData view.
Its tail event is unused by this arithmetic/atom carrier; the actual
bilateral reconstruction is a separate, proved matrix-moment input. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence.Pisot
variable {a : ℕ} (d : MStarDataDiv a)

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativeDilation (Y : ℕ) := ↥(Ioc (multiplicativeD d Y / 2) (multiplicativeD d Y))
/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativeForwardOffset (Y : ℕ) :=
  Fin (multiplicativeD d Y * (multiplicativeLPrime d Y + 1) + 1)
/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativeForwardSource (Y : ℕ) :=
  multiplicativeForwardOffset d Y → ℕ
/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativePivotRecord (Y : ℕ) :=
  multiplicativeDilation d Y → Fin (multiplicativeLPrime d Y + 1)

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
def multiplicativeForwardIndex (Y : ℕ)
    (t : multiplicativeForwardOffset d Y) : ↥(multiplicativeShifts d Y) :=
  ⟨(t.val : ℤ), by
    apply mem_Icc.mpr
    constructor
    · have := Int.natCast_nonneg t.val
      have := Int.natCast_nonneg ((multiplicativeH d Y + 1) * multiplicativeD d Y)
      omega
    · have ht : t.val ≤ multiplicativeD d Y * (multiplicativeLPrime d Y + 1) :=
        Nat.lt_succ_iff.mp t.isLt
      exact_mod_cast ht⟩

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_forward_index_injective (Y : ℕ) :
    Function.Injective (multiplicativeForwardIndex d Y) := by
  intro t u he
  have h := congrArg Subtype.val he
  change (t.val : ℤ) = (u.val : ℤ) at h
  exact Fin.ext (by exact_mod_cast h)

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
def multiplicativeForwardProjection (Y : ℕ)
    (x : multiplicativeField d Y) : multiplicativeForwardSource d Y :=
  fun t => x (multiplicativeForwardIndex d Y t)

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
def multiplicativeProtocol {a : ℕ} (d : MStarDataDiv a) (Y s : ℕ) :=
  signedPaperProtocol d (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y))
    (multiplicativeD d Y) (multiplicativePrimes d Y) (multiplicativeShifts d Y) s

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativeRemainderCode {a : ℕ} (d : MStarDataDiv a) (Y s : ℕ) :=
  Fin (multiplicativeProtocol d Y s).alphabet.card

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
def multiplicativeSite (Y s : ℕ) (r : multiplicativeDilation d Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime d Y))) : multiplicativeForwardOffset d Y :=
  ⟨ceilingSourceOffset r s j, by
    have hr := mem_Ioc.mp r.2
    have hj := (mem_Ioc.mp j.2).2
    exact (ceilingSourceOffset_lt (by omega : 0 < (r : ℕ)) hr.2 hj s).trans
      (Nat.lt_succ_self _)⟩

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_site_eq (Y s : ℕ) (r : multiplicativeDilation d Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime d Y))) :
    (multiplicativeSite d Y s r j : ℕ) = (r : ℕ) * (j : ℕ) +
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

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
def multiplicativeForwardCoefficient {a : ℕ} (d : MStarDataDiv a) 
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s) (r : multiplicativeDilation d Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime d Y))) : ℝ :=
  let t := multiplicativeSite d Y s r j
  (((multiplicativeProtocol d Y s).decode w
    (multiplicativeForwardIndex d Y t)).expand (frameworkModulus (multiplicativeD d Y))
      (s + signedRemainderRepresentative (frameworkModulus (multiplicativeD d Y)) (t.val : ℤ)) 0).value d r

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
abbrev multiplicativePivotSelection {a : ℕ} (d : MStarDataDiv a) :=
  ∀ Y s, multiplicativeRemainderCode d Y s → multiplicativeForwardSource d Y →
    multiplicativePivotRecord d Y

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
def multiplicativeArithmeticData {a : ℕ} (d : MStarDataDiv a) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d) : ModelData d where
  D := multiplicativeD d
  L := multiplicativeEll d
  J := multiplicativeLPrime d
  Q := fun Y => frameworkModulus (multiplicativeD d Y)
  w := Exponential.ActiveParameters.w d
  z := Exponential.ActiveParameters.z d
  remainderSize := fun Y s => (multiplicativeProtocol d Y s).alphabet.card
  remainder := fun Y s => (multiplicativeProtocol d Y s).encode
  coefficient := multiplicativeForwardCoefficient d
  site := multiplicativeSite d
  site_eq := multiplicative_site_eq d
  pivotCounts := pivot
  theta := theta

  tailEvent := fun _ _ _ => False

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_arithmetic_data_parameter {a : ℕ} (d : MStarDataDiv a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d) :
    (multiplicativeArithmeticData d theta pivot).PaperParameters 2 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  funext Y
  exact framework_modulus_eq_dilation_crt_modulus _

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_arithmetic_data_primes {a : ℕ} (d : MStarDataDiv a) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d) (Y : ℕ) :
    (multiplicativeArithmeticData d theta pivot).primes Y =
      multiplicativePrimes d Y :=
  (multiplicative_primes_eq_reference d Y).symm

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_arithmetic_data_mean {a : ℕ} (d : MStarDataDiv a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d) (Y : ℕ) :
    (multiplicativeArithmeticData d theta pivot).mean Y =
      multiplicativeModelMass d Y := by
  unfold ModelData.mean
  rw [multiplicative_arithmetic_data_primes]
  exact (multiplicative_model_mass_eq_sum d Y).symm

/-- Paper: thm:J (Theorem 7.1), the actual forward arithmetic data inside the complete signed source. -/
theorem multiplicative_site_mem_signed_read_mask (Y s : ℕ)
    (r : multiplicativeDilation d Y) (j : ↥(Ioc 0 (multiplicativeLPrime d Y))) :
    ((multiplicativeSite d Y s r j).val : ℤ) ∈
      signedReadMask (multiplicativeD d Y) (multiplicativeShifts d Y) s := by
  refine mem_filter.mpr ⟨(multiplicativeForwardIndex d Y _).property, r, r.property, ?_⟩
  have hr : 0 < (r : ℕ) := by have := (mem_Ioc.mp r.property).1; omega
  have h := ceilingSourceOffset_self_numerator hr s j
  have hcast : (s : ℤ) + ((multiplicativeSite d Y s r j).val : ℤ) =
      (r : ℤ) * ((ceilIndex r s + (j : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast h.symm
  rw [hcast]
  exact dvd_mul_right _ _

#print axioms multiplicative_arithmetic_data_parameter
#print axioms multiplicative_site_mem_signed_read_mask

end LambertDigits.Normality.Divergence.Pisot
