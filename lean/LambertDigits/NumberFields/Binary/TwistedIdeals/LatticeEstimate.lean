import LambertDigits.NumberFields.Binary.TwistedIdeals.PeriodicVolume

/-! # The uniform periodic lattice estimate with its genuine volume main term -/
noncomputable section
open Finset Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {k J : ℕ}

/-- The explicit constant of a finite Lipschitz chart family. -/
def chartErrorConstant (J k : ℕ) (L : ℝ≥0) : ℝ :=
  2 * (J : ℝ) * 4 ^ k * ((2 * ⌈(L : ℝ)⌉₊ + 3 : ℕ) : ℝ) ^ (k + 1)

/-- Qualitative case IV, section 3: the actual periodic lattice sum has
its literal residue-mean times volume, with the uniform error
`C * (M^d + M R^(d−1))`. All lattice points, volumes and charts are actual. -/
theorem periodic_lattice_sum_with_main_term
    (M : ℕ) (hM : 0 < M) (R : ℝ) (hR : 0 ≤ R) (L : ℝ≥0)
    (f : Fin J → (Fin k → ℝ) → (Fin (k + 1) → ℝ))
    (hf : ∀ j, LipschitzOnWith L (f j) (unitBox k))
    (S : Finset (Fin (k + 1) → ℤ)) (D : Set (Fin (k + 1) → ℝ))
    (hD : MeasurableSet D)
    (hS : ∀ x : Fin (k + 1) → ℤ, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ D)
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x ∈ D, ∀ i, |x i| ≤ A)
    (hcover : ∀ y ∈ frontier D, ∃ j x, x ∈ unitBox k ∧ R • f j x = y)
    (w : (Fin (k + 1) → ℤ) → ℝ) (hw : ∀ x, |w x| ≤ 1)
    (hperiod : ∀ z r, w (cellPoint M z r) = w (fun i => (r i).val)) :
    |(∑ x ∈ S, w x) - residueMean M w * volume.real D| ≤
      chartErrorConstant J k L * ((M : ℝ) ^ (k + 1) + M * R ^ k) := by
  obtain ⟨C, hC⟩ := exists_cellContainer M hM D A hA hbound
  let N := ⌈R / (M : ℝ)⌉₊ + 1
  let K := ⌈(L : ℝ)⌉₊
  let B := boundaryCellCover M N K R f
  obtain ⟨hN, hRN⟩ := ceil_mesh_scale M hM R
  have hB : ∀ z y, y ∈ realCell M z → y ∈ frontier D → z ∈ B := by
    intro z y hy hyD
    exact frontierCell_mem_cover M N K hM hN R hR hRN L
      (Nat.le_ceil (L : ℝ)) f hf D hcover hy hyD
  have hbase := periodic_sum_volume_error_le M hM S C B D hD hS hC hB w hw hperiod
  have hb := boundaryCellCover_weighted_le M K hM R hR f
  calc
    _ ≤ 2 * (B.card : ℝ) * (M : ℝ) ^ (k + 1) := hbase
    _ ≤ 2 * (((J : ℝ) * 4 ^ k * ((2 * K + 3 : ℕ) : ℝ) ^ (k + 1)) *
        ((M : ℝ) ^ (k + 1) + M * R ^ k)) := by
      dsimp [B, N]
      nlinarith
    _ = _ := by dsimp [chartErrorConstant, K]; ring

end LambertDigits.NumberFields.Binary.TwistedIdeals
