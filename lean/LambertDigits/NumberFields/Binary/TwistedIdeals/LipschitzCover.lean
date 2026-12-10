import LambertDigits.NumberFields.Binary.TwistedIdeals.CellGeometry
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Explicit finite covers of cells meeting Lipschitz images

The covering cardinality has dimension one less than the ambient region.
No ineffective compactness modulus is used in this quantitative step.
-/

noncomputable section
open Finset Set
open scoped Classical BigOperators NNReal
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {k d : ℕ}

/-- The parameter cube in the supremum norm. -/
def unitBox (k : ℕ) : Set (Fin k → ℝ) := Set.Icc 0 1

/-- The literal uniform mesh of the parameter cube. -/
def meshPoint (N : ℕ) (r : Fin k → Fin (N + 1)) : Fin k → ℝ :=
  fun i => (r i).val / (N : ℝ)

/-- A parameter chooses the lower endpoint of its actual mesh interval. -/
def meshChoice (N : ℕ) (x : Fin k → ℝ) (hx : x ∈ unitBox k) : Fin k → Fin (N + 1) :=
  fun i => ⟨⌊(N : ℝ) * x i⌋₊, by
    have hle : (N : ℝ) * x i ≤ N := by
      simpa using mul_le_mul_of_nonneg_left (hx.2 i) (show (0 : ℝ) ≤ N from Nat.cast_nonneg N)
    have hf : ⌊(N : ℝ) * x i⌋₊ ≤ N := by
      simpa using Nat.floor_mono hle
    omega⟩

/-- All mesh points remain inside the parameter cube. -/
theorem meshPoint_mem (N : ℕ) (hN : 0 < N) (r : Fin k → Fin (N + 1)) :
    meshPoint N r ∈ unitBox k := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro i; exact div_nonneg (by positivity) hNr.le
  · intro i
    apply (div_le_one hNr).mpr
    exact_mod_cast (show (r i).val ≤ N by omega)

/-- The explicit mesh approximates every parameter with error at most `1/N`. -/
theorem meshChoice_dist_le (N : ℕ) (hN : 0 < N) (x : Fin k → ℝ)
    (hx : x ∈ unitBox k) : dist x (meshPoint N (meshChoice N x hx)) ≤ 1 / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  apply (dist_pi_le_iff (by positivity : 0 ≤ 1 / (N : ℝ))).mpr
  intro i
  rw [Real.dist_eq]
  apply abs_le.mpr
  dsimp [meshPoint, meshChoice]
  have hnx : 0 ≤ (N : ℝ) * x i := mul_nonneg hNr.le (hx.1 i)
  have hlo := Nat.floor_le hnx
  have hhi := Nat.lt_floor_add_one ((N : ℝ) * x i)
  have hlow : (⌊(N : ℝ) * x i⌋₊ : ℝ) / N ≤ x i :=
    (div_le_iff₀ hNr).mpr (by nlinarith)
  have hupp : x i ≤ (⌊(N : ℝ) * x i⌋₊ : ℝ) / N + 1 / N := by
    rw [← add_div]
    apply (le_div_iff₀ hNr).mpr
    nlinarith
  constructor <;> linarith [one_div_nonneg.mpr hNr.le]

/-- A finite collection of all cells near the images of the explicit mesh points. -/
def imageCellCover (M N K : ℕ) (R : ℝ) (f : (Fin k → ℝ) → (Fin d → ℝ)) :
    Finset (Fin d → ℤ) :=
  Finset.univ.biUnion (fun r : Fin k → Fin (N + 1) => nearbyCells M K (R • f (meshPoint N r)))

/-- The literal cardinal bound for the mesh cover. -/
theorem imageCellCover_card_le (M N K : ℕ) (R : ℝ)
    (f : (Fin k → ℝ) → (Fin d → ℝ)) :
    (imageCellCover M N K R f).card ≤ (N + 1) ^ k * (2 * K + 3) ^ d := by
  calc
    _ ≤ ∑ r : Fin k → Fin (N + 1),
        (nearbyCells M K (R • f (meshPoint N r))).card := Finset.card_biUnion_le
    _ = _ := by simp

/-- Every actual cell meeting a scaled Lipschitz image is in the explicit mesh cover. -/
theorem mem_imageCellCover (M N K : ℕ) (hM : 0 < M) (hN : 0 < N)
    (R : ℝ) (hR : 0 ≤ R) (hRN : R ≤ (M : ℝ) * N)
    (L : ℝ≥0) (hLK : (L : ℝ) ≤ K)
    (f : (Fin k → ℝ) → (Fin d → ℝ)) (hf : LipschitzOnWith L f (unitBox k))
    {x : Fin k → ℝ} (hx : x ∈ unitBox k) {z : Fin d → ℤ}
    (hz : R • f x ∈ realCell M z) : z ∈ imageCellCover M N K R f := by
  let r := meshChoice N x hx
  have hnear : dist (f x) (f (meshPoint N r)) ≤ (L : ℝ) / N := by
    calc
      _ ≤ (L : ℝ) * dist x (meshPoint N r) := hf.dist_le_mul x hx (meshPoint N r) (meshPoint_mem N hN r)
      _ ≤ (L : ℝ) * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (meshChoice_dist_le N hN x hx) L.coe_nonneg
      _ = _ := by ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hbound : R * ((L : ℝ) / N) ≤ (K : ℝ) * M := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hNr).mpr
    have h := mul_le_mul_of_nonneg_right hRN L.coe_nonneg
    have h' := mul_le_mul_of_nonneg_right hLK (mul_nonneg hMr.le hNr.le)
    nlinarith
  apply Finset.mem_biUnion.mpr
  refine ⟨r, Finset.mem_univ _, ?_⟩
  apply mem_nearbyCells_of_close M hM K (R • f (meshPoint N r)) (R • f x) z hz
  intro i
  have hi : |f x i - f (meshPoint N r) i| ≤ (L : ℝ) / N :=
    (Real.dist_eq _ _).symm ▸ ((dist_pi_le_iff (div_nonneg L.coe_nonneg hNr.le)).mp hnear i)
  dsimp
  rw [← mul_sub, abs_mul, abs_of_nonneg hR]
  exact (mul_le_mul_of_nonneg_left hi hR).trans hbound

end LambertDigits.NumberFields.Binary.TwistedIdeals
