import LambertDigits.NumberFields.Ideals.MomentsFinite
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # The finite fixed-point distribution and all its Burnside moments

for a finite group acting on a finite root set,
the `k`th moment of the fixed-point count is exactly the number of orbits
on ordered `k`-tuples. The empty tuple (`k=0`) is included.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Ideals
variable (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]

/-- The actual number of roots fixed by one group element. -/
def fixedPointCount (g : G) : ℕ := Fintype.card (MulAction.fixedBy X g)

theorem fixedPointCount_le (g : G) : fixedPointCount G X g ≤ Fintype.card X :=
  Fintype.card_subtype_le _

/-- The count as an element of the complete finite value set. -/
def fixedPointValue (g : G) : CountValue (Fintype.card X) :=
  ⟨fixedPointCount G X g, Nat.lt_succ_of_le (fixedPointCount_le G X g)⟩

/-- The actual orbit count of the diagonal action on ordered tuples. -/
def tupleOrbitCount (k : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient G (Fin k → X))

/-- Being fixed pointwise is exactly a tuple of fixed roots. -/
def fixedTupleEquiv (g : G) (k : ℕ) :
    MulAction.fixedBy (Fin k → X) g ≃ (Fin k → MulAction.fixedBy X g) where
  toFun f i := ⟨f.val i, congrFun f.property i⟩
  invFun f := ⟨fun i => (f i).val, by funext i; exact (f i).property⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv f := by funext i; apply Subtype.ext; rfl

/-- The number of fixed ordered tuples is the corresponding power. -/
theorem card_fixed_tuples (g : G) (k : ℕ) :
    Fintype.card (MulAction.fixedBy (Fin k → X) g) = fixedPointCount G X g ^ k := by
  rw [Fintype.card_congr (fixedTupleEquiv G X g k), Fintype.card_fun, Fintype.card_fin]
  rfl

/-- the exact integral Burnside moment identity.
-/
theorem fixedPointCount_sum_pow (k : ℕ) :
    (∑ g : G, fixedPointCount G X g ^ k) = tupleOrbitCount G X k * Fintype.card G := by
  letI : Fintype (MulAction.orbitRel.Quotient G (Fin k → X)) := Fintype.ofFinite _
  simpa only [← card_fixed_tuples G X, tupleOrbitCount, Nat.card_eq_fintype_card]
    using MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Fin k → X)

/-- The literal fraction of group elements with the given fixed-point count. -/
def fixedPointDistribution (f : CountValue (Fintype.card X)) : ℝ :=
  ((univ.filter (fun g : G => fixedPointValue G X g = f)).card : ℝ) / Fintype.card G

/-- The group distribution is exactly the finite uniform source law. -/
theorem fixedPointDistribution_eq_finiteCountMass :
    fixedPointDistribution G X =
      finiteCountMass (fun _ : G => (Fintype.card G : ℝ)⁻¹) (fixedPointValue G X) := by
  funext f
  simp only [fixedPointDistribution, finiteCountMass, ← sum_filter, sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- Every fixed-point class has nonnegative mass. -/
theorem fixedPointDistribution_nonneg (f : CountValue (Fintype.card X)) :
    0 ≤ fixedPointDistribution G X f := by
  unfold fixedPointDistribution
  positivity

/-- A value has positive mass precisely when it occurs in the actual group action. -/
theorem fixedPointDistribution_pos_iff (f : CountValue (Fintype.card X)) :
    0 < fixedPointDistribution G X f ↔ ∃ g : G, fixedPointCount G X g = f.val := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [fixedPointDistribution, div_pos_iff_of_pos_right hG, Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have he : fixedPointValue G X g = f := by simpa using hg
    exact congrArg Fin.val he
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have he : fixedPointValue G X g = f := Fin.ext hg
    simpa using he

/-- every power moment of the exact root
fixed-point distribution equals the number of tuple orbits.
-/
theorem fixedPointDistribution_moment (k : ℕ) :
    finiteMoment (fixedPointDistribution G X) k = (tupleOrbitCount G X k : ℝ) := by
  rw [fixedPointDistribution_eq_finiteCountMass, finiteCountMass_moment]
  simp only [fixedPointValue]
  rw [← mul_sum]
  have hsum : (∑ g : G, (fixedPointCount G X g : ℝ) ^ k) =
      (tupleOrbitCount G X k : ℝ) * (Fintype.card G : ℝ) := by
    exact_mod_cast fixedPointCount_sum_pow G X k
  rw [hsum]
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The zeroth moment gives the exact total mass, also for an empty root set. -/
theorem fixedPointDistribution_sum :
    (∑ f : CountValue (Fintype.card X), fixedPointDistribution G X f) = 1 := by
  rw [fixedPointDistribution_eq_finiteCountMass]
  simp only [finiteCountMass]
  rw [sum_comm]
  simp [Fintype.card_ne_zero]

#print axioms fixedPointCount_sum_pow
#print axioms fixedPointDistribution_pos_iff
#print axioms fixedPointDistribution_moment
#print axioms fixedPointDistribution_sum
end LambertDigits.NumberFields.Ideals
