import LambertDigits.Binary.MultiplicationWindow

/-! Exact finite sums over the concrete window decoder fibres. -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.MultiplicationWindow
open FiniteEncoding MultiplicationMarks MarkWindowTransport

variable {M : Type*} [AddCommMonoid M]
variable (sites S₀ T : Finset ℕ) (k K r t : ℕ) (ht : 0 < t) (hr : 0 < r)
variable (J : Finset ℤ) (v : OriginalIndex sites S₀ k r t J)
include hr

theorem sum_windowDecoder_fiber (β : AuxiliaryLabel T K t)
    (κ : Fin (LambertDigits.Digits.Laws.omega r + 1))
    (hdec : multipliedClassDecoder sites S₀ T k K r t ht β = some (v.2.2, κ))
    (F : BinaryIndex T K r t J → M) :
    (∑ z : offsetSet J r t,
      if windowDecoder sites S₀ T k K r t ht J (z, β) = some v then F (z, β) else 0) =
      F (⟨cellOffset r t v.1.val v.2.1 κ, cellOffset_mem J r t v.1 v.2.1 κ⟩, β) := by
  let z₀ : offsetSet J r t :=
    ⟨cellOffset r t v.1.val v.2.1 κ, cellOffset_mem J r t v.1 v.2.1 κ⟩
  have hcond (z : offsetSet J r t) :
      windowDecoder sites S₀ T k K r t ht J (z, β) = some v ↔ z = z₀ := by
    rw [windowDecoder_fiber sites S₀ T k K r t ht hr J v β κ hdec z]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp only [hcond]
  simp [z₀]

theorem sum_windowDecoder_fiber_zero (β : AuxiliaryLabel T K t)
    (hdec : ∀ κ : Fin (LambertDigits.Digits.Laws.omega r + 1),
      multipliedClassDecoder sites S₀ T k K r t ht β ≠ some (v.2.2, κ))
    (F : BinaryIndex T K r t J → M) :
    (∑ z : offsetSet J r t,
      if windowDecoder sites S₀ T k K r t ht J (z, β) = some v then F (z, β) else 0) = 0 := by
  apply sum_eq_zero
  intro z hz
  apply if_neg
  intro he
  obtain ⟨κ, hκ, _⟩ :=
    (windowDecoder_eq_some_iff sites S₀ T k K r t ht hr J (z, β) v).mp he
  exact hdec κ hκ

def classContribution (β : AuxiliaryLabel T K t) (F : BinaryIndex T K r t J → M) : M :=
  (multipliedClassDecoder sites S₀ T k K r t ht β).elim 0 fun w =>
    if w.1 = v.2.2 then
      F (⟨cellOffset r t v.1.val v.2.1 w.2, cellOffset_mem J r t v.1 v.2.1 w.2⟩, β)
    else 0

theorem windowDecoder_sum_eq_classes (F : BinaryIndex T K r t J → M) :
    (∑ x : BinaryIndex T K r t J,
      if windowDecoder sites S₀ T k K r t ht J x = some v then F x else 0) =
      ∑ β : AuxiliaryLabel T K t, classContribution sites S₀ T k K r t ht J v β F := by
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro β hβ
  cases hdec : multipliedClassDecoder sites S₀ T k K r t ht β with
  | none =>
      have hn (κ : Fin (LambertDigits.Digits.Laws.omega r + 1)) :
          multipliedClassDecoder sites S₀ T k K r t ht β ≠ some (v.2.2, κ) := by
        rw [hdec]
        intro he
        cases he
      rw [sum_windowDecoder_fiber_zero sites S₀ T k K r t ht hr J v β hn F]
      simp only [classContribution, hdec, Option.elim_none]
  | some w =>
      by_cases hg : w.1 = v.2.2
      · have hd : multipliedClassDecoder sites S₀ T k K r t ht β = some (v.2.2, w.2) := by
          rw [hdec]
          exact congrArg some (Prod.ext hg rfl)
        rw [sum_windowDecoder_fiber sites S₀ T k K r t ht hr J v β w.2 hd F]
        simp only [classContribution, hdec, Option.elim_some, hg, if_true]
      · have hn (κ : Fin (LambertDigits.Digits.Laws.omega r + 1)) :
            multipliedClassDecoder sites S₀ T k K r t ht β ≠ some (v.2.2, κ) := by
          intro he
          exact hg (congrArg Prod.fst (Option.some.inj (hdec.symm.trans he)))
        rw [sum_windowDecoder_fiber_zero sites S₀ T k K r t ht hr J v β hn F]
        simp only [classContribution, hdec, Option.elim_some, hg, if_false]

#print axioms sum_windowDecoder_fiber
#print axioms windowDecoder_sum_eq_classes

end LambertDigits.Binary.MultiplicationWindow
