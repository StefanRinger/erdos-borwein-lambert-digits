import LambertDigits.Resonance.CoverageHits

/-! # Comparing the model count with the actual selection -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Grid
open LambertDigits.MultiValue.Model.Exponential

variable (P : Grid) {rank J : ℕ} (u : ℤ)
  (M M' : Finset ↥(Ioc 0 J)) (q : ℕ → (Fin rank → ℕ) → Option ℤ)
  (reserve : ℤ → Set (Option ℤ)) (x : ↥(Ioc 0 J) × Fin rank → ℕ)
  (size : ↥(Ioc 0 J) → ℝ)

theorem occupied_le
    (h : ∀ j ∈ M, ∀ n : ℤ, q j (fun i => x (j, i)) = some n →
      ∀ i ∈ range P.blocks, some n ∈ modelBottom (P.b u) P.k P.t P.L₀ i →
      j ∈ M' ∧ |size j - n| ≤ 2 * (P.t : ℝ) * P.L₀) :
    (cardOccupiedBottoms M (fun j => q j (fun i => x (j, i))) (range P.blocks)
      (modelBottom (P.b u) P.k P.t P.L₀)).card ≤
    (realOccupiedBottoms M' size (P.b u) P.k P.width P.blocks).card := by
  apply card_le_card
  intro i hi
  obtain ⟨hi', j, hj, n, he, hn⟩ := mem_filter.mp hi
  obtain ⟨hm, hd⟩ := h j hj n he i hi' ⟨n, rfl, hn⟩
  refine mem_filter.mpr ⟨hi', j, mem_filter.mpr ⟨hm, ?_⟩⟩
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  unfold realBottom width
  constructor <;> linarith [hn.1, hn.2]

/-- In the split model every occupied bottom is used. -/
theorem modelCount_le_occupied
    (h : ∀ j ∈ M, ∀ n : ℤ, q j (fun i => x (j, i)) = some n →
      ∀ i ∈ range P.blocks, some n ∈ modelBottom (P.b u) P.k P.t P.L₀ i →
      j ∈ M' ∧ |size j - n| ≤ 2 * (P.t : ℝ) * P.L₀) :
    P.modelCount u M q reserve x ≤
    (realOccupiedBottoms M' size (P.b u) P.k P.width P.blocks).card := by
  unfold modelCount cardActivePivotCount
  split
  · exact P.occupied_le u M M' q x size h
  · exact Nat.zero_le _

/-- In the single-class model a sufficient trimmed reserve activates the actual cell. -/
theorem modelCount_le_realCellPivotCount
    (h : ∀ j ∈ M, ∀ n : ℤ, q j (fun i => x (j, i)) = some n →
      |size j - n| ≤ 2 * (P.t : ℝ) * P.L₀) :
    P.modelCount u M q (fun v => modelReserve (P.b v) P.H P.t P.L₀) x ≤
    realCellPivotCount M size (P.b u) P.H P.k P.width P.blocks P.threshold := by
  have hsub : cardReserveSites M (fun j => q j (fun i => x (j, i)))
        (modelReserve (P.b u) P.H P.t P.L₀) ⊆ realReserveCards M size (P.b u) P.H := by
    intro j hj
    obtain ⟨hj', n, he, hlo, hhi⟩ := mem_filter.mp hj
    obtain ⟨hd₁, hd₂⟩ := abs_le.mp (h j hj' n he)
    refine mem_filter.mpr ⟨hj', ?_⟩
    constructor <;> linarith
  unfold modelCount cardActivePivotCount
  split
  · rename_i hh
    rw [realCellPivotCount, ite_eq_left (hh.trans (Nat.cast_le.mpr (card_le_card hsub)))]
    exact P.occupied_le u M M q x size (fun j hj n he _ _ _ => ⟨hj, h j hj n he⟩)
  · exact Nat.zero_le _

end LambertDigits.Resonance.Lattice.Grid
