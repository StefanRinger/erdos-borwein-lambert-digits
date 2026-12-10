import LambertDigits.Binary.MultiplicationWindowSums
import LambertDigits.Binary.MultiplicationCount
import LambertDigits.Binary.ProxyCharacterData

/-! The concrete decoder aggregates the complete arithmetic source fibres. -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.MultiplicationWindow
open FiniteEncoding MultiplicationMarks MarkWindowTransport ProxyPhaseCharacteristic
set_option backward.isDefEq.respectTransparency false

variable {c r t k K : ℕ} (d : GeneralLocalData (c ^ t))
variable {sites T : Finset ℕ} (hr : 0 < r) (ht : 0 < t)
variable (hS : d.S₀ ⊆ T) (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
variable (hprime : ∀ p ∈ T, Nat.Prime p) (hK : k + exponentBudget r ≤ K)

def binaryCounts (J : Finset ℤ) (M : ℕ) (x : BinaryIndex T K r t J) : ℕ :=
  allCount (d.enlargeExceptional T hS hprime) T K ht ((M : ℤ) + x.1.val) x.2

include hr hsub hrsub hK in
theorem original_class_eq_binaryCounts (J : Finset ℤ) (m : ℕ)
    (v : OriginalIndex sites d.S₀ k r t J)
    (β : AuxiliaryLabel T K t) (κ : Fin (LambertDigits.Digits.Laws.omega r + 1))
    (hdec : multipliedClassDecoder sites d.S₀ T k K r t ht β = some (v.2.2, κ)) :
    Nat.card {n : ℕ // originalCell sites d.S₀ k r t ht m v.1.val v.2.1 v.2.2 n ∧
      auxiliarySourceLabel T K t ht (r * n) = β} =
      binaryCounts d ht hS hprime J (r * m)
        (⟨cellOffset r t v.1.val v.2.1 κ, cellOffset_mem J r t v.1 v.2.1 κ⟩, β) := by
  rw [originalCell_class_card_eq_binary hr ht hsub hrsub hK m v.1.val v.2.1 v.2.2 κ β hdec]
  unfold binaryCounts allCount cellOffset
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro n
  change (0 < n ∧ auxiliarySourceLabel T K t ht n = β ∧
    proxyHeight 1 t n = (r * m : ℕ) + ((r : ℤ) * v.1.val - v.2.1.val - (t : ℤ) * κ.val)) ↔
    (0 < n ∧ proxyHeight 1 t n = (r * m : ℕ) +
      ((r : ℤ) * v.1.val - v.2.1.val - (t : ℤ) * κ.val) ∧
      auxiliarySourceLabel T K t ht n = β)
  exact and_congr_right (fun _ => and_comm)

include hr hsub hrsub hK in
theorem classContribution_binaryCounts (J : Finset ℤ) (m : ℕ)
    (v : OriginalIndex sites d.S₀ k r t J) (β : AuxiliaryLabel T K t) :
    classContribution sites d.S₀ T k K r t ht J v β
      (binaryCounts d ht hS hprime J (r * m)) =
    Nat.card {n : ℕ // originalCell sites d.S₀ k r t ht m v.1.val v.2.1 v.2.2 n ∧
      auxiliarySourceLabel T K t ht (r * n) = β} := by
  cases hdec : multipliedClassDecoder sites d.S₀ T k K r t ht β with
  | none =>
      have hn (κ : Fin (LambertDigits.Digits.Laws.omega r + 1)) :
          multipliedClassDecoder sites d.S₀ T k K r t ht β ≠ some (v.2.2, κ) := by
        rw [hdec]
        intro he
        cases he
      rw [originalCell_class_empty_of_decoder hr.ne' ht hsub hrsub hK
        m v.1.val v.2.1 v.2.2 β hn]
      simp only [classContribution, hdec, Option.elim_none]
  | some w =>
      by_cases hg : w.1 = v.2.2
      · have hd : multipliedClassDecoder sites d.S₀ T k K r t ht β = some (v.2.2, w.2) := by
          rw [hdec]
          exact congrArg some (Prod.ext hg rfl)
        rw [original_class_eq_binaryCounts d hr ht hS hsub hrsub hprime hK J m v β w.2 hd]
        simp only [classContribution, hdec, Option.elim_some, hg, if_true]
      · have hn (κ : Fin (LambertDigits.Digits.Laws.omega r + 1)) :
            multipliedClassDecoder sites d.S₀ T k K r t ht β ≠ some (v.2.2, κ) := by
          intro he
          exact hg (congrArg Prod.fst (Option.some.inj (hdec.symm.trans he)))
        rw [originalCell_class_empty_of_decoder hr.ne' ht hsub hrsub hK
          m v.1.val v.2.1 v.2.2 β hn]
        simp only [classContribution, hdec, Option.elim_some, hg, if_false]

include hr hsub hrsub hK in
theorem decodedCount_eq_finiteProxyCount (J : Finset ℤ) (m : ℕ)
    (v : OriginalIndex sites d.S₀ k r t J) :
    decodedCount (windowDecoder sites d.S₀ T k K r t ht J)
      (binaryCounts d ht hS hprime J (r * m)) v =
      finiteProxyCount d sites k m v.1.val v.2.1 v.2.2 := by
  unfold decodedCount
  calc
    _ = ∑ β : AuxiliaryLabel T K t, classContribution sites d.S₀ T k K r t ht J v β
        (binaryCounts d ht hS hprime J (r * m)) := by
      convert windowDecoder_sum_eq_classes sites d.S₀ T k K r t ht hr J v
        (binaryCounts d ht hS hprime J (r * m)) using 1
      apply sum_congr rfl
      intro x hx
      by_cases he : windowDecoder sites d.S₀ T k K r t ht J x = some v <;> simp [he]
    _ = _ := by
      simp only [classContribution_binaryCounts d hr ht hS hsub hrsub hprime hK J m v]
      rw [← originalCell_card_sum_classes sites d.S₀ T k K r t ht m v.1.val v.2.1 v.2.2]
      exact originalCell_eq_finiteProxyCount d sites k ht m v.1.val v.2.1 v.2.2

#print axioms original_class_eq_binaryCounts
#print axioms decodedCount_eq_finiteProxyCount

end LambertDigits.Binary.MultiplicationWindow
