import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticSource
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticReference
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticRemainderField
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.UnpartitionedPositions

/-! # The actual signed remainder and its forward geometry

The forward source is a projection of the complete signed field. The
finite remainder contains the actual shared V/Q/Ecap record on both
sides. The pivot algorithm is left as an ordinary function parameter;
all arithmetic fields are fixed here.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

abbrev multiplicativeDilation (Y : ℕ) := ↥(Ioc (multiplicativeD Y / 2) (multiplicativeD Y))
abbrev multiplicativeForwardOffset (eta c : ℝ) (Y : ℕ) :=
  Fin (multiplicativeD Y * (multiplicativeLPrime eta c Y + 1) + 1)
abbrev multiplicativeForwardSource (eta c : ℝ) (Y : ℕ) :=
  multiplicativeForwardOffset eta c Y → ℕ
abbrev multiplicativePivotRecord (eta c : ℝ) (Y : ℕ) :=
  multiplicativeDilation Y → Fin (multiplicativeLPrime eta c Y + 1)

def multiplicativeForwardIndex (eta c : ℝ) (Y : ℕ)
    (t : multiplicativeForwardOffset eta c Y) : ↥(multiplicativeShifts eta c Y) :=
  ⟨(t.val : ℤ), by
    apply mem_Icc.mpr
    constructor
    · have := Int.natCast_nonneg t.val
      have := Int.natCast_nonneg ((multiplicativeH eta c Y + 1) * multiplicativeD Y)
      omega
    · have ht : t.val ≤ multiplicativeD Y * (multiplicativeLPrime eta c Y + 1) :=
        Nat.lt_succ_iff.mp t.isLt
      exact_mod_cast ht⟩

theorem multiplicative_forward_index_injective (eta c : ℝ) (Y : ℕ) :
    Function.Injective (multiplicativeForwardIndex eta c Y) := by
  intro t u he
  have h := congrArg Subtype.val he
  change (t.val : ℤ) = (u.val : ℤ) at h
  exact Fin.ext (by exact_mod_cast h)

def multiplicativeForwardProjection (eta c : ℝ) (Y : ℕ)
    (x : multiplicativeField eta c Y) : multiplicativeForwardSource eta c Y :=
  fun t => x (multiplicativeForwardIndex eta c Y t)

def multiplicativeProtocol {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y s : ℕ) :=
  signedPaperProtocol d (multiplicativeN Y) (frameworkModulus (multiplicativeD Y))
    (multiplicativeD Y) (multiplicativePrimes d Y) (multiplicativeShifts eta c Y) s

abbrev multiplicativeRemainderCode {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y s : ℕ) :=
  Fin (multiplicativeProtocol d eta c Y s).alphabet.card

def multiplicativeSite (eta c : ℝ) (Y s : ℕ) (r : multiplicativeDilation Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime eta c Y))) : multiplicativeForwardOffset eta c Y :=
  ⟨ceilingSourceOffset r s j, by
    have hr := mem_Ioc.mp r.2
    have hj := (mem_Ioc.mp j.2).2
    exact (ceilingSourceOffset_lt (by omega : 0 < (r : ℕ)) hr.2 hj s).trans
      (Nat.lt_succ_self _)⟩

theorem multiplicative_site_eq (eta c : ℝ) (Y s : ℕ) (r : multiplicativeDilation Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime eta c Y))) :
    (multiplicativeSite eta c Y s r j : ℕ) = (r : ℕ) * (j : ℕ) +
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

def multiplicativeForwardCoefficient {a : ℕ} (d : MStarData a) (eta c : ℝ)
    (Y s : ℕ) (w : multiplicativeRemainderCode d eta c Y s) (r : multiplicativeDilation Y)
    (j : ↥(Ioc 0 (multiplicativeLPrime eta c Y))) : ℝ :=
  let t := multiplicativeSite eta c Y s r j
  (((multiplicativeProtocol d eta c Y s).decode w
    (multiplicativeForwardIndex eta c Y t)).expand (frameworkModulus (multiplicativeD Y))
      (s + signedRemainderRepresentative (frameworkModulus (multiplicativeD Y)) (t.val : ℤ)) 0).value d r

abbrev multiplicativePivotSelection {a : ℕ} (d : MStarData a) (eta c : ℝ) :=
  ∀ Y s, multiplicativeRemainderCode d eta c Y s → multiplicativeForwardSource eta c Y →
    multiplicativePivotRecord eta c Y

def multiplicativeArithmeticData {a : ℕ} (d : MStarData a) (eta c : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d eta c) : ExponentialData d where
  D := multiplicativeD
  L := multiplicativeEll
  J := multiplicativeLPrime eta c
  Q := fun Y => frameworkModulus (multiplicativeD Y)
  w := ExponentialParameters.w
  z := ExponentialParameters.z
  remainderSize := fun Y s => (multiplicativeProtocol d eta c Y s).alphabet.card
  remainder := fun Y s => (multiplicativeProtocol d eta c Y s).encode
  coefficient := multiplicativeForwardCoefficient d eta c
  site := multiplicativeSite eta c
  site_eq := multiplicative_site_eq eta c
  pivotCounts := pivot
  theta := theta

  tailEvent := fun _ _ _ => False

theorem multiplicative_arithmetic_data_parameter {a : ℕ} (d : MStarData a) (eta c : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d eta c) :
    (multiplicativeArithmeticData d eta c theta pivot).PaperParameter
      (multiplicativeReferenceExponent eta c) 2 := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
  · funext Y
    exact multiplicative_l_prime_eq_reference eta c Y
  · funext Y
    exact framework_modulus_eq_dilation_crt_modulus _

theorem multiplicative_arithmetic_data_primes {a : ℕ} (d : MStarData a) (eta c : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d eta c) (Y : ℕ) :
    (multiplicativeArithmeticData d eta c theta pivot).primes Y =
      multiplicativePrimes d Y :=
  (multiplicative_primes_eq_reference d Y).symm

theorem multiplicative_arithmetic_data_mean {a : ℕ} (d : MStarData a) (eta c : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d eta c) (Y : ℕ) :
    (multiplicativeArithmeticData d eta c theta pivot).mean Y =
      multiplicativeModelMass d Y := by
  unfold ExponentialData.mean
  rw [multiplicative_arithmetic_data_primes]
  rfl

theorem multiplicative_site_mem_signed_read_mask (eta c : ℝ) (Y s : ℕ)
    (r : multiplicativeDilation Y) (j : ↥(Ioc 0 (multiplicativeLPrime eta c Y))) :
    ((multiplicativeSite eta c Y s r j).val : ℤ) ∈
      signedReadMask (multiplicativeD Y) (multiplicativeShifts eta c Y) s := by
  refine mem_filter.mpr ⟨(multiplicativeForwardIndex eta c Y _).property, r, r.property, ?_⟩
  have hr : 0 < (r : ℕ) := by have := (mem_Ioc.mp r.property).1; omega
  have h := ceilingSourceOffset_self_numerator hr s j
  have hcast : (s : ℤ) + ((multiplicativeSite eta c Y s r j).val : ℤ) =
      (r : ℤ) * ((ceilIndex r s + (j : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast h.symm
  rw [hcast]
  exact dvd_mul_right _ _

#print axioms multiplicative_arithmetic_data_parameter
#print axioms multiplicative_site_mem_signed_read_mask

end LambertDigits.Pisot.Transfer
