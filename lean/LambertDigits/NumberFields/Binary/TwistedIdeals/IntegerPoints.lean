import LambertDigits.NumberFields.Binary.TwistedIdeals.ScaledEstimate
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # The finite set of actual integer points in a bounded region -/
noncomputable section
open Set Finset
open scoped Classical Pointwise NNReal
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {d : ℕ}

/-- A bounded real region contains only finitely many integer vectors. -/
theorem integerPoints_finite (D : Set (Fin d → ℝ)) (hD : Bornology.IsBounded D) :
    {x : Fin d → ℤ | (fun i => (x i : ℝ)) ∈ D}.Finite := by
  obtain ⟨A, hA, hnorm⟩ := hD.exists_pos_norm_le
  let N := ⌈A⌉₊
  let C : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(N : ℤ)) N)
  apply C.finite_toSet.subset
  intro x hx
  simp only [C, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have he : |(x i : ℝ)| ≤ N :=
    ((norm_le_pi_norm (fun j => (x j : ℝ)) i).trans (hnorm _ hx)).trans (Nat.le_ceil A)
  obtain ⟨hl, hu⟩ := abs_le.mp he
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

/-- The actual finite integer-point set, with no arbitrary bounding box in its definition. -/
def integerPoints (D : Set (Fin d → ℝ)) (hD : Bornology.IsBounded D) : Finset (Fin d → ℤ) :=
  (integerPoints_finite D hD).toFinset

@[simp]
theorem mem_integerPoints (D : Set (Fin d → ℝ)) (hD : Bornology.IsBounded D) (x : Fin d → ℤ) :
    x ∈ integerPoints D hD ↔ (fun i => (x i : ℝ)) ∈ D := Set.Finite.mem_toFinset _

/-- The literal integer-point sum of a positive dilate. -/
def scaledIntegerSum (D : Set (Fin d → ℝ)) (hD : Bornology.IsBounded D)
    (R : ℝ) (w : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ x ∈ integerPoints (R • D) (hD.smul₀ R), w x

/-- The complete periodic estimate for the actual integer-point sum. -/
theorem scaledIntegerSum_with_main_term {k J : ℕ}
    (D : Set (Fin (k + 1) → ℝ)) (hD : MeasurableSet D) (hbounded : Bornology.IsBounded D)
    (L : ℝ≥0) (f : Fin J → (Fin k → ℝ) → (Fin (k + 1) → ℝ))
    (hf : ∀ j, LipschitzOnWith L (f j) (unitBox k))
    (hcover : ∀ y ∈ frontier D, ∃ j x, x ∈ unitBox k ∧ f j x = y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M → ∀ R : ℝ, 0 < R →
      ∀ w : (Fin (k + 1) → ℤ) → ℝ, (∀ x, |w x| ≤ 1) →
      (∀ z r, w (cellPoint M z r) = w (fun i => (r i).val)) →
      |scaledIntegerSum D hbounded R w - residueMean M w * MeasureTheory.volume.real D * R ^ (k + 1)| ≤
        C * ((M : ℝ) ^ (k + 1) + M * R ^ k) := by
  obtain ⟨C, hC, h⟩ := periodic_scaled_lattice_sum_with_main_term D hD hbounded L f hf hcover
  refine ⟨C, hC, ?_⟩
  intro M hM R hR w hw hp
  exact h M hM R hR (integerPoints (R • D) (hbounded.smul₀ R))
    (mem_integerPoints _ _) w hw hp

end LambertDigits.NumberFields.Binary.TwistedIdeals
