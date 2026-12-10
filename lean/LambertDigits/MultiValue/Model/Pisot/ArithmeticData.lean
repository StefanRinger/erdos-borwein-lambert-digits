import LambertDigits.MultiValue.Model.Pisot.Source
import LambertDigits.MultiValue.Model.Pisot.SignedField
import LambertDigits.MultiValue.Model.Exponential.RoughSites
import LambertDigits.MultiValue.Model.Exponential.WindowMass

/-! The genuine signed protocol and its exact forward ModelData view.
Its tail event is unused by this arithmetic/atom carrier; the actual
bilateral reconstruction is a separate, proved matrix-moment input. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Pisot (signedReadMask framework_modulus_eq_dilation_crt_modulus)
open scoped Classical BigOperators Topology

namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

/-- The actual forward arithmetic data inside the complete signed source.
-/
abbrev multiplicativeDilation (Y : ℕ) := ↥(Ioc (multiplicativeD d Y / 2) (multiplicativeD d Y))
/-- The actual forward arithmetic data inside the complete signed source.
-/
abbrev multiplicativeForwardOffset (Y : ℕ) :=
  Fin (multiplicativeD d Y * (multiplicativeLPrime d Y + 1) + 1)
/-- The actual forward arithmetic data inside the complete signed source.
-/
abbrev multiplicativeForwardSource (Y : ℕ) :=
  (multiplicativeForwardOffset d Y × Fin rank) → ℕ
/-- The actual forward arithmetic data inside the complete signed source.
-/
abbrev multiplicativePivotRecord (Y : ℕ) :=
  multiplicativeDilation d Y → Fin (multiplicativeLPrime d Y + 1)

/-- The actual forward arithmetic data inside the complete signed source.
-/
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

/-- The actual forward arithmetic data inside the complete signed source.
-/
theorem multiplicative_forward_index_injective (Y : ℕ) :
    Function.Injective (multiplicativeForwardIndex d Y) := by
  intro t u he
  have h := congrArg Subtype.val he
  change (t.val : ℤ) = (u.val : ℤ) at h
  exact Fin.ext (by exact_mod_cast h)

/-- The actual forward arithmetic data inside the complete signed source.
-/
def multiplicativeForwardProjection (Y : ℕ)
    (x : multiplicativeField d Y) : multiplicativeForwardSource d Y :=
  fun tb => x (multiplicativeForwardIndex d Y tb.1, tb.2)

/-- The actual forward arithmetic data inside the complete signed source.
-/
def multiplicativeProtocol {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y s : ℕ) :=
  signedPaperProtocol d (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y))
    (multiplicativeD d Y) (multiplicativeClassPrimes d Y) (multiplicativeShifts d Y) s

/-- The actual forward arithmetic data inside the complete signed source.
-/
abbrev multiplicativeRemainderCode {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y s : ℕ) :=
  Fin (multiplicativeProtocol d Y s).alphabet.card

/-- The actual forward arithmetic data inside the complete signed source.
-/
def multiplicativeSite (Y s : ℕ) (r : multiplicativeDilation d Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime d Y))) : multiplicativeForwardOffset d Y :=
  ⟨ceilingSourceOffset r s j, by
    have hr := mem_Ioc.mp r.2
    have hj := (mem_Ioc.mp j.2).2
    exact (ceilingSourceOffset_lt (by omega : 0 < (r : ℕ)) hr.2 hj s).trans
      (Nat.lt_succ_self _)⟩

/-- The actual forward arithmetic data inside the complete signed source.
-/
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

/-- The actual forward arithmetic data inside the complete signed source.
-/
def multiplicativeForwardCoefficient {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s) (r : multiplicativeDilation d Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime d Y))) : ℝ :=
  let t := multiplicativeSite d Y s r j
  (((multiplicativeProtocol d Y s).decode w
    (multiplicativeForwardIndex d Y t)).expand (frameworkModulus (multiplicativeD d Y))
      (s + signedRemainderRepresentative (frameworkModulus (multiplicativeD d Y)) (t.val : ℤ)) 0).value d r

/-- The actual forward arithmetic data inside the complete signed source.
-/
abbrev multiplicativePivotSelection {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) :=
  ∀ Y s, multiplicativeRemainderCode d Y s → multiplicativeForwardSource d Y →
    multiplicativePivotRecord d Y

/-- The actual forward arithmetic data inside the complete signed source.
-/
def multiplicativeArithmeticData {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d) : ModelData d where
  D := multiplicativeD d
  L := multiplicativeEll d
  J := multiplicativeLPrime d
  Q := fun Y => frameworkModulus (multiplicativeD d Y)
  w := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.w d.majorantModel
  z := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.z d.majorantModel
  remainderSize := fun Y s => (multiplicativeProtocol d Y s).alphabet.card
  remainder := fun Y s => (multiplicativeProtocol d Y s).encode
  coefficient := multiplicativeForwardCoefficient d
  site := multiplicativeSite d
  site_eq := multiplicative_site_eq d
  pivotCounts := pivot
  theta := theta

  tailEvent := fun _ _ _ => False

/-- The actual forward arithmetic data inside the complete signed source.
-/
theorem multiplicative_arithmetic_data_parameter {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d) :
    (multiplicativeArithmeticData d theta pivot).PaperParameters 2 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  funext Y
  exact framework_modulus_eq_dilation_crt_modulus _

/-- The actual forward arithmetic data inside the complete signed source.
-/
theorem multiplicative_arithmetic_data_primes {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d) (Y : ℕ) (b : Fin rank) :
    (multiplicativeArithmeticData d theta pivot).primes Y b =
      multiplicativeClassPrimes d Y b :=
  (multiplicativeArithmeticData d theta pivot).primes_eq_classWindowPrimes
    (multiplicative_arithmetic_data_parameter d theta pivot) Y b

/-- The actual forward arithmetic data inside the complete signed source.
-/
theorem multiplicative_arithmetic_data_mean {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d) (Y : ℕ) (b : Fin rank) :
    (multiplicativeArithmeticData d theta pivot).mean Y b =
      multiplicativeModelMass d Y b :=
  (multiplicativeArithmeticData d theta pivot).mean_eq_classWindowMass
    (multiplicative_arithmetic_data_parameter d theta pivot) Y b

/-- the signed and forward prime windows are identical.
-/
theorem multiplicative_class_primes_eq_reference {rank : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) (Y : ℕ) (b : Fin rank) :
    multiplicativeClassPrimes d Y b = activePrimeWindow (d.P b)
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.w d.majorantModel Y)
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.z d.majorantModel Y) := by
  let pivot : multiplicativePivotSelection d := fun _ _ _ _ _ => ⟨0, by omega⟩
  exact (multiplicative_arithmetic_data_primes d (fun _ => 1) pivot Y b).symm

/-- The actual forward arithmetic data inside the complete signed source.
-/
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

end LambertDigits.MultiValue.Model.Pisot
