import LambertDigits.NumberFields.Binary.JointDensity
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.Action.Sum

/-! # Exact coding of two common Frobenius counts

The disjoint union of one action with sufficiently many copies of a
second action records both fixed-point counts without collisions. Its
proved one-dimensional moment law therefore gives the joint law.
-/

noncomputable section
open Finset LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LambertDigits.NumberFields.Binary

section Finite
variable (G X Y : Type*) [Group G] [Fintype G] [Fintype X] [Fintype Y]
  [MulAction G X] [MulAction G Y]

/-- A finite action whose count encodes the two original counts. -/
abbrev JointAction := X ⊕ (Σ _ : Fin (Fintype.card X + 1), Y)

/-- Fixed points of a disjoint union are the disjoint union of fixed points. -/
def fixedSumEquiv (σ : G) :
    MulAction.fixedBy (X ⊕ Y) σ ≃
      (MulAction.fixedBy X σ ⊕ MulAction.fixedBy Y σ) where
  toFun z := match z with
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, Sum.inl.inj hx⟩
    | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, Sum.inr.inj hy⟩
  invFun z := match z with
    | Sum.inl x => ⟨Sum.inl x.val, congrArg Sum.inl x.property⟩
    | Sum.inr y => ⟨Sum.inr y.val, congrArg Sum.inr y.property⟩
  left_inv z := by rcases z with ⟨x | y, h⟩ <;> rfl
  right_inv z := by rcases z with x | y <;> rfl

/-- Repeated copies retain their label under the action. -/
def fixedCopiesEquiv (r : ℕ) (σ : G) :
    MulAction.fixedBy (Σ _ : Fin r, Y) σ ≃ (Fin r × MulAction.fixedBy Y σ) where
  toFun z := ⟨z.val.1, ⟨z.val.2, congrArg (fun w : Σ _ : Fin r, Y => w.2) z.property⟩⟩
  invFun z := ⟨⟨z.1, z.2.val⟩, congrArg (Sigma.mk z.1) z.2.property⟩
  left_inv z := by rcases z with ⟨⟨i, y⟩, h⟩; rfl
  right_inv z := by rcases z with ⟨i, ⟨y, h⟩⟩; rfl

theorem jointAction_card :
    Fintype.card (JointAction X Y) =
      Fintype.card X + (Fintype.card X + 1) * Fintype.card Y := by
  simp [JointAction]

/-- The literal count is a collision-free mixed-radix encoding. -/
theorem jointAction_fixedPointCount (σ : G) :
    fixedPointCount G (JointAction X Y) σ =
      fixedPointCount G X σ + (Fintype.card X + 1) * fixedPointCount G Y σ := by
  have hsum := Nat.card_congr (fixedSumEquiv G X
    (Σ _ : Fin (Fintype.card X + 1), Y) σ)
  have hcopies := Nat.card_congr (fixedCopiesEquiv G Y (Fintype.card X + 1) σ)
  simp only [Nat.card_sum] at hsum
  simp only [Nat.card_prod, Nat.card_fin] at hcopies
  simpa only [fixedPointCount, JointAction, ← Nat.card_eq_fintype_card] using
    hsum.trans (congrArg (Nat.card (MulAction.fixedBy X σ) + ·) hcopies)

end Finite

/-- The complete finite count type accommodates the true encoded value. -/
def countPairCode {n m : ℕ} (a : CountValue n) (b : CountValue m) :
    CountValue (n + (n + 1) * m) :=
  ⟨a.val + (n + 1) * b.val, by
    have ha := Nat.le_of_lt_succ a.isLt
    have hb := Nat.le_of_lt_succ b.isLt
    have hm := Nat.mul_le_mul_left (n + 1) hb
    omega⟩

theorem countPairCode_injective {n m : ℕ} :
    Function.Injective (fun z : CountValue n × CountValue m => countPairCode z.1 z.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have hv := congrArg Fin.val h
  change a.val + (n + 1) * b.val = a'.val + (n + 1) * b'.val at hv
  have ha := congrArg (fun x : ℕ => x % (n + 1)) hv
  simp only [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero,
    Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt a'.isLt] at ha
  have haa : a = a' := Fin.ext ha
  subst a'
  have hb : b = b' := Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega)
    (Nat.add_left_cancel hv))
  subst b'
  rfl

section Density
variable (L X Y : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
  [Fintype X] [Fintype Y]
  [MulAction (L ≃ₐ[ℚ] L) X] [MulAction (L ≃ₐ[ℚ] L) Y]

/-- The finite class label for a specified pair of counts. -/
def jointCountIndex (a : CountValue (Fintype.card X)) (b : CountValue (Fintype.card Y)) :
    CountValue (Fintype.card (JointAction X Y)) :=
  Fin.cast (congrArg (· + 1) (jointAction_card X Y).symm) (countPairCode a b)

theorem jointCountIndex_eq_iff
    (a a' : CountValue (Fintype.card X)) (b b' : CountValue (Fintype.card Y)) :
    jointCountIndex X Y a b = jointCountIndex X Y a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have hc : countPairCode a b = countPairCode a' b' := by
      apply Fin.ext
      exact congrArg (fun z : CountValue (Fintype.card (JointAction X Y)) => z.val) h
    have hp := @countPairCode_injective _ _ (a, b) (a', b') hc
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The actual prime pair is encoded without changing either count. -/
def jointPrimeCount
    (u : Nat.Primes → CountValue (Fintype.card X))
    (v : Nat.Primes → CountValue (Fintype.card Y))
    (p : Nat.Primes) : CountValue (Fintype.card (JointAction X Y)) :=
  Fin.cast (congrArg (· + 1) (jointAction_card X Y).symm) (countPairCode (u p) (v p))

/-- two literal arithmetic counts at one common
Frobenius have their precise joint harmonic distribution.
-/
theorem jointPrimeCount_mertens
    (u : Nat.Primes → CountValue (Fintype.card X))
    (v : Nat.Primes → CountValue (Fintype.card Y)) (S T : Finset ℕ)
    (hu : ∀ (p : Nat.Primes), (p : ℕ) ∉ S → ∀ Q : IdealPrimesAbove L p,
      (u p).val = fixedPointCount (L ≃ₐ[ℚ] L) X (primeFrobenius L p.property Q))
    (hv : ∀ (p : Nat.Primes), (p : ℕ) ∉ T → ∀ Q : IdealPrimesAbove L p,
      (v p).val = fixedPointCount (L ≃ₐ[ℚ] L) Y (primeFrobenius L p.property Q))
    (f : CountValue (Fintype.card (JointAction X Y))) :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens (primeCountClass (jointPrimeCount X Y u v) f)
      (fixedPointDistribution (L ≃ₐ[ℚ] L) (JointAction X Y) f) := by
  apply actionPrimeClass_mertens L (JointAction X Y) _ (S ∪ T)
  intro p hp Q
  change (u p).val + (Fintype.card X + 1) * (v p).val = _
  rw [hu p (fun h => hp (mem_union_left _ h)) Q,
    hv p (fun h => hp (mem_union_right _ h)) Q,
    jointAction_fixedPointCount]

end Density

#print axioms jointAction_fixedPointCount
#print axioms countPairCode_injective
#print axioms jointPrimeCount_mertens
end LambertDigits.NumberFields.Binary
