import LambertDigits.Foundations.Analytic.PaperGlobalEvent
import Mathlib.Data.Nat.Periodic

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- The literal periodic integer extension uses the least nonnegative
residue, so signed gaps never introduce a truncation defect in periodicity. -/
def periodicIntegerLabel {α : Type*} (label : ℕ → α) (Q : ℕ) (z : ℤ) : α :=
  label (z % (Q:ℤ)).toNat

/-- Paper: eq:res-low-weighted (Equation C.12), the periodic integer
extension agrees exactly with its natural source label. -/
theorem periodicIntegerLabelNat {α : Type*} {label : ℕ → α} {Q : ℕ}
    (hlabel : Function.Periodic label Q) (n : ℕ) :
    periodicIntegerLabel label Q (n:ℤ) = label n := by
  unfold periodicIntegerLabel
  rw [← Int.natCast_emod, Int.toNat_natCast, hlabel.map_mod_nat]

/-- Paper: eq:res-low-weighted (Equation C.12), the integer
extension retains the exact original modulus, including negative arguments. -/
theorem periodicIntegerLabelPeriodic {α : Type*} (label : ℕ → α) (Q : ℕ) :
    Function.Periodic (periodicIntegerLabel label Q) (Q:ℤ) := by
  intro z
  simp [periodicIntegerLabel, Int.add_emod]

/-- Paper: eq:res-low-weighted (Equation C.12), on a nonnegative
actual integer source no extension or residue error remains. -/
theorem periodicIntegerLabelNonnegative {α : Type*} {label : ℕ → α} {Q : ℕ}
    (hlabel : Function.Periodic label Q) {z : ℤ} (hz : 0≤z) :
    periodicIntegerLabel label Q z = label z.toNat := by
  have hcast : ((z.toNat:ℕ):ℤ)=z := Int.toNat_of_nonneg hz
  exact (congrArg (periodicIntegerLabel label Q) hcast).symm.trans
    (periodicIntegerLabelNat hlabel z.toNat)

def signedPeriodicPairWeight {α : Type*} (label : ℕ → α) (Q : ℕ)
    (accept : α → α → Prop) (b : ℤ) (n : ℕ) : ℂ :=
  if accept (periodicIntegerLabel label Q (n:ℤ))
      (periodicIntegerLabel label Q ((n:ℤ)+b)) then 1 else 0

/-- Paper: eq:res-low-weighted (Equation C.12), a bounded recorded
pair weight for every integer gap, retaining both support labels. -/
theorem signedPeriodicPairWeightNorm {α : Type*} (label : ℕ → α) (Q : ℕ)
    (accept : α → α → Prop) (b : ℤ) (n : ℕ) :
    ‖signedPeriodicPairWeight label Q accept b n‖≤1 := by
  unfold signedPeriodicPairWeight
  split_ifs <;> norm_num

/-- Paper: eq:res-low-weighted (Equation C.12), the actual recorded
signed pair weight is periodic at Q for every natural source integer. -/
theorem signedPeriodicPairWeightPeriodic {α : Type*} (label : ℕ → α) (Q : ℕ)
    (accept : α → α → Prop) (b : ℤ) :
    Function.Periodic (signedPeriodicPairWeight label Q accept b) Q := by
  intro n
  unfold signedPeriodicPairWeight
  push_cast
  rw [periodicIntegerLabelPeriodic label Q n,
    show (n:ℤ)+Q+b = ((n:ℤ)+b)+Q by ring,
    periodicIntegerLabelPeriodic label Q ((n:ℤ)+b)]

/-- Paper: eq:res-low-weighted (Equation C.12), inside the actual
positive source range the periodic weight is precisely the recorded pair. -/
theorem signedPeriodicPairWeightEq {α : Type*} {label : ℕ → α} {Q : ℕ}
    (hlabel : Function.Periodic label Q) (accept : α → α → Prop)
    (b : ℤ) (n : ℕ) (hpos : 0≤(n:ℤ)+b) :
    signedPeriodicPairWeight label Q accept b n =
      if accept (label n) (label (signedSource n b)) then 1 else 0 := by
  simp only [signedPeriodicPairWeight, periodicIntegerLabelNat hlabel,
    periodicIntegerLabelNonnegative hlabel hpos, signedSource]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.periodicIntegerLabelNat
#print axioms LambertDigits.Foundations.Analytic.periodicIntegerLabelPeriodic
#print axioms LambertDigits.Foundations.Analytic.periodicIntegerLabelNonnegative
#print axioms LambertDigits.Foundations.Analytic.signedPeriodicPairWeightNorm
#print axioms LambertDigits.Foundations.Analytic.signedPeriodicPairWeightPeriodic
#print axioms LambertDigits.Foundations.Analytic.signedPeriodicPairWeightEq
