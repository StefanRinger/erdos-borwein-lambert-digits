import LambertDigits.Resonance.SplitTower
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonProduct
import Mathlib.Algebra.BigOperators.Fin

/-! # Exact masses of central two-colour fibres -/

noncomputable section
open Finset Real
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice.SplitPoisson

abbrev Counts := Fin 2 → ℕ

def total (v : Counts) : ℕ := v 0 + v 1

def pair (z x : ℕ) : Counts := fun i => if i = 0 then x else z - x

@[simp] theorem pair_zero (z x : ℕ) : pair z x 0 = x := by simp [pair]
@[simp] theorem pair_one (z x : ℕ) : pair z x 1 = z - x := by simp [pair]

theorem pair_injective (z : ℕ) : Function.Injective (pair z) := by
  intro x y h
  simpa using congrFun h 0

theorem pair_total (v : Counts) : pair (total v) (v 0) = v := by
  funext i
  fin_cases i <;> simp [total]

theorem pair_total_of_le {z x : ℕ} (hx : x ≤ z) : total (pair z x) = z := by
  simpa only [total, pair_zero, pair_one] using Nat.add_sub_of_le hx

def fibre (p m L : ℝ) (z : ℕ) : Set Counts :=
  {v | total v = z ∧ v 0 ∈ window p m L z}

theorem fibre_eq_image (p m L : ℝ) (z : ℕ) :
    fibre p m L z = ((window p m L z).image (pair z) : Finset Counts) := by
  ext v
  constructor
  · rintro ⟨rfl, hx⟩
    exact mem_image.mpr ⟨v 0, hx, pair_total v⟩
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact ⟨pair_total_of_le (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)),
      (pair_zero z x).symm ▸ hx⟩

theorem weight_pair (μ : Fin 2 → ℝ) (v : Counts) :
    poissonProductWeight μ v = poissonWeight (μ 0) (v 0) * poissonWeight (μ 1) (v 1) := by
  exact Fin.prod_univ_two (fun i => poissonWeight (μ i) (v i))

/-- The mass of an eligible split is the mass of its sum times
the retained conditional probability. -/
theorem fibre_mass {μ : Fin 2 → ℝ} (hμ : 0 < μ 0 + μ 1) (m L : ℝ) (z : ℕ) :
    weightedEventMass (poissonProductWeight μ)
        (fibre (μ 0 / (μ 0 + μ 1)) m L z) =
      poissonWeight (μ 0 + μ 1) z * retained (μ 0 / (μ 0 + μ 1)) m L z := by
  let S := window (μ 0 / (μ 0 + μ 1)) m L z
  rw [fibre_eq_image, weightedEventMass, tsum_eq_sum (s := S.image (pair z))
    (fun v hv => Set.indicator_of_notMem hv _)]
  unfold retained
  rw [sum_image (pair_injective z).injOn, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hmem : pair z x ∈ (↑(S.image (pair z)) : Set Counts) := mem_image_of_mem _ hx
  rw [Set.indicator_of_mem hmem, weight_pair, pair_zero, pair_one]
  exact joint_eq hμ (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1))

variable {D : Parameters} {μ : Fin 2 → ℝ}

theorem fibre_mass_lower (D : Parameters) (h₀ : μ 0 = D.a) (h₁ : μ 1 = D.b)
    {z : ℕ} (hz : |(z : ℝ) - (D.a + D.b)| ≤ 4 * sqrt (D.a + D.b)) :
    D.c / (2 * sqrt (D.a + D.b)) ≤
      weightedEventMass (poissonProductWeight μ) (fibre D.p D.m D.L z) := by
  have hs := add_pos D.left_pos D.right_pos
  have hret := D.retained_lower hz
  have he := fibre_mass (μ := μ) (by rw [h₀, h₁]; exact hs) D.m D.L z
  rw [h₀, h₁] at he
  rw [Parameters.p, he]
  calc
    _ = D.c / sqrt (D.a + D.b) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul (D.lower z hz) hret (by norm_num) (poissonWeight_pos hs _).le

theorem weight_le_fibre (D : Parameters) (h₀ : μ 0 = D.a) (h₁ : μ 1 = D.b)
    {z : ℕ} (hz : |(z : ℝ) - (D.a + D.b)| ≤ 4 * sqrt (D.a + D.b))
    {v : Counts} (hv : v ∈ fibre D.p D.m D.L z) :
    poissonProductWeight μ v ≤
      weightedEventMass (poissonProductWeight μ) (fibre D.p D.m D.L z) * D.cap := by
  obtain ⟨ht, hx⟩ := hv
  have h := D.joint_atom hz hx
  have he := fibre_mass (μ := μ) (by rw [h₀, h₁]; exact add_pos D.left_pos D.right_pos)
    D.m D.L z
  rw [h₀, h₁] at he
  have hsub : z - v 0 = v 1 := by rw [← ht, total, Nat.add_sub_cancel_left]
  rw [weight_pair, h₀, h₁, Parameters.p, he, ← hsub]
  exact h

end LambertDigits.Resonance.Lattice.SplitPoisson
