import LambertDigits.Pisot.Transfer.ActiveRemainderSource
import LambertDigits.Pisot.Transfer.ActiveReadMatrix

/-! # Reading the single remainder record at the actual signed row positions -/

noncomputable section
open Finset LambertDigits.Foundations.Entropy
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

theorem active_read_index_mem_mask {f : ℕ → ℤ} {c Y : ℝ}
    (s : Fin (frameworkModulus (activeD f Y))) (d : ↥(dilations (activeD f Y)))
    {j : ℤ} (hj : j ∈ activeReadWindow f c Y) :
    (activeReadIndex f c Y s d j).val ∈
      signedReadMask (activeD f Y) (activeShifts f c Y) s.val := by
  apply mem_filter.mpr
  refine ⟨(activeReadIndex f c Y s d j).property, d.val, d.property, ?_⟩
  rw [active_read_index_value s d hj,
    active_rows_offset_source_identity (dilatation_pos d.property)
      (dilatation_le d.property) (Nat.ModEq.refl s.val)]
  exact dvd_mul_right _ _

theorem active_remainder_record_row {f : ℕ → ℤ} {c Y : ℝ}
    (s : Fin (frameworkModulus (activeD f Y))) (d : ↥(dilations (activeD f Y)))
    (n : ℕ) {j : ℤ} (hj : j ∈ activeReadWindow f c Y) :
    activeRemainderRecord f c Y s n (activeReadIndex f c Y s d j) =
      activeRemainderSum f (activeD f Y) (activeFullWindow f Y)
        ((n : ℤ) + activeRowsOffset d.val s.val j) := by
  change (if (activeReadIndex f c Y s d j).val ∈
      signedReadMask (activeD f Y) (activeShifts f c Y) s.val then
      activeRemainderSum f (activeD f Y) (activeFullWindow f Y)
        ((n : ℤ) + (activeReadIndex f c Y s d j).val) else 0) = _
  rw [if_pos (active_read_index_mem_mask s d hj), active_read_index_value s d hj]

/-- The exact weighted remainder appears in the decoded frame record at each
actual coefficient; no independent remainder source is introduced. -/
theorem active_w_nat_row {f : ℕ → ℤ} {C c Y : ℝ}
    {hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C}
    (s : Fin (frameworkModulus (activeD f Y))) (d : ↥(dilations (activeD f Y)))
    (hK : Nonempty (activeCoupling f C c hbound Y s)) {ω : ℕ}
    (hω : activeMassNat f C c hbound Y s ω ≠ 0)
    {j : ℤ} (hj : j ∈ activeReadWindow f c Y) :
    (activeRemainderCode f c Y).decode (activeWNat f C c Y s ω) (activeReadIndex f c Y s d j) =
      activeRemainderSum f (activeD f Y) (activeFullWindow f Y)
        ((activeSourceNat f C c Y s ω : ℤ) + activeRowsOffset d.val s.val j) := by
  rw [active_w_nat_decode_at_source (active_source_nat_mem_of_mass hK hω)]
  exact active_remainder_record_row s d _ hj

#print axioms active_w_nat_row

end LambertDigits.Pisot.Transfer
