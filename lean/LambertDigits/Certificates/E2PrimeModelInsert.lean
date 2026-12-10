import LambertDigits.Certificates.E2PrimeModelData
import Mathlib.Data.Fintype.BigOperators

/-! Exact insertion recurrence for the finite valuation histogram. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- Split a valuation tuple into a newly inserted prime and the original tuple. -/
def e2InsertTupleEquiv (S : Finset ℕ) (H p : ℕ) (hp : p ∉ S) :
    (↥(insert p S) → Fin H) ≃ Fin H × (↥S → Fin H) where
  toFun f := (f ⟨p, mem_insert_self _ _⟩,
    fun q => f ⟨q.val, mem_insert_of_mem q.property⟩)
  invFun x := fun q => if h : q.val = p then x.1
    else x.2 ⟨q.val, mem_of_mem_insert_of_ne q.property h⟩
  left_inv f := by
    funext q
    by_cases h : q.val = p
    · simp only [h, dite_true]
      congr 1
      exact Subtype.ext h.symm
    · simp only [h, dite_false]
  right_inv x := by
    rcases x with ⟨v, a⟩
    apply Prod.ext
    · simp
    · funext q
      have hq : q.val ≠ p := by
        intro h
        exact hp (h ▸ q.property)
      simp [hq]

private theorem e2_prod_insert_subtype {R : Type*} [CommMonoid R]
    (S : Finset ℕ) (p : ℕ) (hp : p ∉ S) (f : ↥(insert p S) → R) :
    (∏ q : ↥(insert p S), f q) =
      f ⟨p, mem_insert_self _ _⟩ * ∏ q : ↥S, f ⟨q.val, mem_insert_of_mem q.property⟩ := by
  classical
  let e := Finset.subtypeInsertEquivOption hp
  calc
    (∏ q : ↥(insert p S), f q) = ∏ o : Option ↥S, f (e.symm o) :=
      Fintype.prod_equiv e f _ (fun q => by simp)
    _ = _ := by
      rw [Fintype.prod_option]
      rfl

/-- Product of local marks after splitting off an inserted prime. -/
theorem e2PrimeTupleMark_insert (S : Finset ℕ) (H p : ℕ) (hp : p ∉ S)
    (x : Fin H × (↥S → Fin H)) :
    e2PrimeTupleMark (insert p S) H ((e2InsertTupleEquiv S H p hp).symm x) =
      ordCompl[2] ((x.1 : ℕ) + 1) * e2PrimeTupleMark S H x.2 := by
  classical
  unfold e2PrimeTupleMark
  rw [e2_prod_insert_subtype S p hp]
  congr 1
  · simp [e2InsertTupleEquiv]
  · apply prod_congr rfl
    intro q hq
    have hne : q.val ≠ p := by
      intro h
      exact hp (h ▸ q.property)
    simp [e2InsertTupleEquiv, hne]

/-- Product of geometric weights after splitting off an inserted prime. -/
theorem e2PrimeTupleWeight_insert (S : Finset ℕ) (H p : ℕ) (hp : p ∉ S)
    (x : Fin H × (↥S → Fin H)) :
    (∏ q : ↥(insert p S), e2LocalPrimeWeight q.val
      (((e2InsertTupleEquiv S H p hp).symm x) q).val) =
      e2LocalPrimeWeight p x.1.val * ∏ q : ↥S, e2LocalPrimeWeight q.val (x.2 q).val := by
  classical
  rw [e2_prod_insert_subtype S p hp]
  congr 1
  · simp [e2InsertTupleEquiv]
  · apply prod_congr rfl
    intro q hq
    have hne : q.val ≠ p := by
      intro h
      exact hp (h ▸ q.property)
    simp [e2InsertTupleEquiv, hne]

/-- Exact finite prime-insertion recurrence, before any numerical truncation. -/
theorem e2LowerMarkMass_insert (S : Finset ℕ) (H p u : ℕ) (hp : p ∉ S) :
    e2LowerMarkMass (insert p S) H u =
      ∑ v : Fin H, ∑ a : ↥S → Fin H,
        if ordCompl[2] ((v : ℕ) + 1) * e2PrimeTupleMark S H a = u then
          e2LocalPrimeWeight p v.val * ∏ q : ↥S, e2LocalPrimeWeight q.val (a q).val
        else 0 := by
  classical
  unfold e2LowerMarkMass
  rw [← (e2InsertTupleEquiv S H p hp).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro a ha
  rw [e2PrimeTupleMark_insert, e2PrimeTupleWeight_insert]

end LambertDigits.Certificates
