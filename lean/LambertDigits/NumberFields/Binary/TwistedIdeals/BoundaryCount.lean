import LambertDigits.NumberFields.Binary.TwistedIdeals.LipschitzCover

/-! # Quantitative boundary-cell counts from literal Lipschitz charts -/
noncomputable section
open Finset Set
open scoped Classical BigOperators NNReal
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {k d J : ℕ}

/-- The actual finite cover obtained from all boundary charts. -/
def boundaryCellCover (M N K : ℕ) (R : ℝ)
    (f : Fin J → (Fin k → ℝ) → (Fin d → ℝ)) : Finset (Fin d → ℤ) :=
  Finset.univ.biUnion (fun j => imageCellCover M N K R (f j))

/-- Its actual cardinality has the parameter-space exponent. -/
theorem boundaryCellCover_card_le (M N K : ℕ) (R : ℝ)
    (f : Fin J → (Fin k → ℝ) → (Fin d → ℝ)) :
    (boundaryCellCover M N K R f).card ≤ J * (N + 1) ^ k * (2 * K + 3) ^ d := by
  calc
    _ ≤ ∑ j : Fin J, (imageCellCover M N K R (f j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin J, ((N + 1) ^ k * (2 * K + 3) ^ d) :=
      Finset.sum_le_sum fun j _ => imageCellCover_card_le M N K R (f j)
    _ = _ := by simp; ring

/-- Every cell meeting the actual covered frontier is present in the explicit cover. -/
theorem frontierCell_mem_cover (M N K : ℕ) (hM : 0 < M) (hN : 0 < N)
    (R : ℝ) (hR : 0 ≤ R) (hRN : R ≤ (M : ℝ) * N)
    (L : ℝ≥0) (hLK : (L : ℝ) ≤ K)
    (f : Fin J → (Fin k → ℝ) → (Fin d → ℝ))
    (hf : ∀ j, LipschitzOnWith L (f j) (unitBox k))
    (D : Set (Fin d → ℝ))
    (hcover : ∀ y ∈ frontier D, ∃ j x, x ∈ unitBox k ∧ R • f j x = y)
    {z : Fin d → ℤ} {y : Fin d → ℝ} (hy : y ∈ realCell M z) (hyD : y ∈ frontier D) :
    z ∈ boundaryCellCover M N K R f := by
  obtain ⟨j, x, hx, rfl⟩ := hcover y hyD
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
    mem_imageCellCover M N K hM hN R hR hRN L hLK (f j) (hf j) hx hy⟩

/-- The genuine partially occupied cells satisfy the explicit finite-chart bound. -/
theorem partialCells_card_le_of_charts (M N K : ℕ) (hM : 0 < M) (hN : 0 < N)
    (R : ℝ) (hR : 0 ≤ R) (hRN : R ≤ (M : ℝ) * N)
    (L : ℝ≥0) (hLK : (L : ℝ) ≤ K)
    (f : Fin J → (Fin k → ℝ) → (Fin d → ℝ))
    (hf : ∀ j, LipschitzOnWith L (f j) (unitBox k))
    (S : Finset (Fin d → ℤ)) (D : Set (Fin d → ℝ))
    (hS : ∀ x : Fin d → ℤ, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ D)
    (hcover : ∀ y ∈ frontier D, ∃ j x, x ∈ unitBox k ∧ R • f j x = y) :
    (partialCells M S).card ≤ J * (N + 1) ^ k * (2 * K + 3) ^ d := by
  apply (Finset.card_le_card ?_).trans (boundaryCellCover_card_le M N K R f)
  intro z hz
  obtain ⟨y, hy, hyD⟩ := partialCell_meets_frontier M hM S D hS hz
  exact frontierCell_mem_cover M N K hM hN R hR hRN L hLK f hf D hcover hy hyD

/-- The explicit mesh at scale `R/M` is positive and fine enough. -/
theorem ceil_mesh_scale (M : ℕ) (hM : 0 < M) (R : ℝ) :
    0 < ⌈R / (M : ℝ)⌉₊ + 1 ∧ R ≤ (M : ℝ) * (⌈R / (M : ℝ)⌉₊ + 1 : ℕ) := by
  refine ⟨by omega, ?_⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h := (div_le_iff₀ hMr).mp (Nat.le_ceil (R / (M : ℝ)))
  push_cast
  nlinarith

/-- The mesh cardinal factor has a uniform elementary power bound. -/
theorem ceil_mesh_power_le (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    ((⌈x⌉₊ + 1 : ℕ) + 1 : ℝ) ^ k ≤ (4 : ℝ) ^ k * (1 + x ^ k) := by
  have hc := (Nat.ceil_lt_add_one hx).le
  have hb : ((⌈x⌉₊ + 1 : ℕ) + 1 : ℝ) ≤ x + 3 := by push_cast; linarith
  by_cases hx1 : x ≤ 1
  · calc
      _ ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 4 ^ k * (1 + x ^ k) := by nlinarith [pow_nonneg hx k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
  · have hx1' : 1 ≤ x := le_of_lt (lt_of_not_ge hx1)
    calc
      _ ≤ (4 * x) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 4 ^ k * x ^ k := mul_pow _ _ _
      _ ≤ 4 ^ k * (1 + x ^ k) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]

/-- The dimensional error `M^d + M R^(d−1)` with a fully explicit chart constant. -/
theorem boundaryCellCover_weighted_le (M K : ℕ) (hM : 0 < M) (R : ℝ) (hR : 0 ≤ R)
    (f : Fin J → (Fin k → ℝ) → (Fin (k + 1) → ℝ)) :
    (boundaryCellCover M (⌈R / (M : ℝ)⌉₊ + 1) K R f).card * (M : ℝ) ^ (k + 1) ≤
      ((J : ℝ) * 4 ^ k * (2 * K + 3 : ℕ) ^ (k + 1)) *
        ((M : ℝ) ^ (k + 1) + M * R ^ k) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hc : ((boundaryCellCover M (⌈R / (M : ℝ)⌉₊ + 1) K R f).card : ℝ) ≤
      (J : ℝ) * (((⌈R / (M : ℝ)⌉₊ + 1 : ℕ) + 1 : ℕ) : ℝ) ^ k *
        ((2 * K + 3 : ℕ) : ℝ) ^ (k + 1) := by
    exact_mod_cast boundaryCellCover_card_le M (⌈R / (M : ℝ)⌉₊ + 1) K R f
  have hp := ceil_mesh_power_le (R / (M : ℝ)) (div_nonneg hR hMr.le) k
  calc
    _ ≤ ((J : ℝ) * (((⌈R / (M : ℝ)⌉₊ + 1 : ℕ) + 1 : ℕ) : ℝ) ^ k *
        ((2 * K + 3 : ℕ) : ℝ) ^ (k + 1)) * (M : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ ((J : ℝ) * (4 ^ k * (1 + (R / (M : ℝ)) ^ k)) *
        ((2 * K + 3 : ℕ) : ℝ) ^ (k + 1)) * (M : ℝ) ^ (k + 1) := by
      gcongr
      exact_mod_cast hp
    _ = _ := by
      rw [div_pow]
      field_simp
      ring

end LambertDigits.NumberFields.Binary.TwistedIdeals
