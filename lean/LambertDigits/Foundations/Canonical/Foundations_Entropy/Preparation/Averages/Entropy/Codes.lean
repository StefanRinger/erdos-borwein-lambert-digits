import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Geometric
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Joint
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.RotationDither
import Mathlib.Data.Fintype.BigOperators

/-! # Entropy of modular grid codes

Lemma--(4), entirely in the finite `Sample` framework. A grid code uses
`digit s₀ x = floor(s₀ fract x)`, so reduction modulo one is already included.
The reconstruction proof uses two candidates per coordinate. The perturbation proof
uses the integer increment of the unreduced floor, whose mean absolute value is at
most three, and the discrete geometric entropy bound.
-/

open Finset Real

namespace LambertDigits.Averages

/-- Coordinatewise modular grid code `code_{s₀}` from Lemma.
-/
noncomputable def gridCode {T : ℕ} (s₀ : ℕ) (x : Fin T → ℝ) : Fin T → ℕ :=
  fun j => digit s₀ (x j)

/-- The unreduced integer floor increment under a perturbation.
-/
noncomputable def floorIncrement (s₀ : ℕ) (x δ : ℝ) : ℤ :=
  ⌊(s₀ : ℝ) * (x + δ)⌋ - ⌊(s₀ : ℝ) * x⌋

/-- Changing the input by `v` changes its integer floor by at most `|v|+1`.
-/
theorem abs_floor_add_sub_floor_le (u v : ℝ) :
    |((⌊u + v⌋ - ⌊u⌋ : ℤ) : ℝ)| ≤ |v| + 1 := by
  have h₁ := Int.floor_le (u + v)
  have h₂ := Int.lt_floor_add_one u
  have h₃ := Int.floor_le u
  have h₄ := Int.lt_floor_add_one (u + v)
  rw [Int.cast_sub, abs_le]
  constructor <;> linarith [le_abs_self v, neg_le_abs v]

/-- The scaled floor increment is bounded by `s₀ |δ|+1`.
-/
theorem abs_floorIncrement_le (s₀ : ℕ) (x δ : ℝ) :
    |(floorIncrement s₀ x δ : ℝ)| ≤ s₀ * |δ| + 1 := by
  simpa only [floorIncrement, mul_add, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg s₀ : (0 : ℝ) ≤ s₀)] using
    abs_floor_add_sub_floor_le ((s₀ : ℝ) * x) ((s₀ : ℝ) * δ)

/-- The perturbed grid digit is determined by the original digit and the unreduced
floor increment.
-/
theorem digit_add_eq_floorIncrement {s₀ : ℕ} (hs₀ : 0 < s₀) (x δ : ℝ) :
    (digit s₀ (x + δ) : ℤ) =
      ((digit s₀ x : ℤ) + floorIncrement s₀ x δ) % (s₀ : ℤ) := by
  rw [digit_intCast_eq_emod hs₀, digit_intCast_eq_emod hs₀, Int.emod_add_emod,
    floorIncrement]
  congr 1
  ring

/-- The two possible unshifted digits compatible with a shifted digit.
-/
noncomputable def digitCandidates (s₀ c : ℕ) (σ : ℝ) : Finset ℕ :=
  ({0, 1} : Finset ℤ).image fun β =>
    ((⌊(c : ℝ) - (s₀ : ℝ) * Int.fract σ⌋ + β) % (s₀ : ℤ)).toNat

/-- A shifted digit leaves at most two candidates.
-/
theorem card_digitCandidates_le (s₀ c : ℕ) (σ : ℝ) :
    (digitCandidates s₀ c σ).card ≤ 2 :=
  card_image_le.trans card_le_two

/-- The actual unshifted digit is one of the two candidates.
-/
theorem digit_mem_candidates {s₀ : ℕ} (hs₀ : 0 < s₀) (x σ : ℝ) :
    digit s₀ x ∈ digitCandidates s₀ (digit s₀ (x + σ)) σ := by
  obtain ⟨β, hβ, hcode⟩ := wordCode_eq_cand hs₀ 1 x σ
  have h : digit s₀ x =
      ((⌊(digit s₀ (x + σ) : ℝ) - (s₀ : ℝ) * Int.fract σ⌋ + β) % (s₀ : ℤ)).toNat := by
    simpa only [wordCode, digit, pow_one] using hcode
  exact mem_image.mpr ⟨β, hβ, h.symm⟩

/-- The candidate set for a vector of shifted grid digits.
-/
noncomputable def gridCandidates {T : ℕ} (s₀ : ℕ) (c : Fin T → ℕ) (σ : Fin T → ℝ) :
    Finset (Fin T → ℕ) :=
  Fintype.piFinset fun j => digitCandidates s₀ (c j) (σ j)

/-- There are at most `2^T` candidate vectors.
-/
theorem card_gridCandidates_le {T : ℕ} (s₀ : ℕ) (c : Fin T → ℕ) (σ : Fin T → ℝ) :
    (gridCandidates s₀ c σ).card ≤ 2 ^ T := by
  rw [gridCandidates, Fintype.card_piFinset]
  calc ∏ j : Fin T, (digitCandidates s₀ (c j) (σ j)).card ≤ ∏ _j : Fin T, 2 :=
        prod_le_prod' fun j _ => card_digitCandidates_le s₀ (c j) (σ j)
    _ = 2 ^ T := by simp

/-- The true vector belongs to the candidate set determined by its shift.
-/
theorem gridCode_mem_candidates {T s₀ : ℕ} (hs₀ : 0 < s₀) (x σ : Fin T → ℝ) :
    gridCode s₀ x ∈ gridCandidates s₀ (gridCode s₀ (fun j => x j + σ j)) σ :=
  Fintype.mem_piFinset.mpr fun j => digit_mem_candidates hs₀ (x j) (σ j)

namespace Sample

variable {ι β : Type*} [DecidableEq β] (S : Sample ι)

/-- A mean perturbation of at most two grid cells yields mean absolute floor increment
at most three.
-/
theorem mean_abs_floorIncrement_le_three (s₀ : ℕ) (X Δ : ι → ℝ)
    (hΔ : (s₀ : ℝ) * S.mean (fun i => |Δ i|) ≤ 2) :
    S.mean (fun i => |(floorIncrement s₀ (X i) (Δ i) : ℝ)|) ≤ 3 := by
  calc S.mean (fun i => |(floorIncrement s₀ (X i) (Δ i) : ℝ)|)
      ≤ S.mean (fun i => (s₀ : ℝ) * |Δ i| + 1) :=
        S.mean_mono (fun i _ => abs_floorIncrement_le s₀ (X i) (Δ i))
    _ = (s₀ : ℝ) * S.mean (fun i => |Δ i|) + 1 := by
        rw [S.mean_add, S.mean_const_mul, S.mean_const]
    _ ≤ 3 := by linarith

/-- Coordinatewise mean absolute bounds give the paper's `4.25 T` vector entropy bound.
-/
theorem H_intVector_le {T : ℕ} (D : ι → Fin T → ℤ)
    (hD : ∀ j, S.mean (fun i => |(D i j : ℝ)|) ≤ 3) :
    S.H D ≤ (17 / 4 : ℝ) * T := by
  have hpi := S.H_pi_le_sum D
  have hcoord : ∀ j : Fin T, S.H (fun i => D i j) ≤ 17 / 4 :=
    fun j => (S.H_int_lt_seventeen_div_four _ (hD j)).le
  have hsum : ∑ j : Fin T, S.H (fun i => D i j) * log 2 ≤
      ∑ _j : Fin T, (17 / 4 : ℝ) * log 2 :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcoord j) log_two_pos'.le
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact le_of_mul_le_mul_right (by nlinarith) log_two_pos'

/-- The perturbed vector code is determined by its original code and the floor-increment
vector.
-/
theorem H_gridCode_add_le {T s₀ : ℕ} (hs₀ : 0 < s₀) (X Δ : ι → Fin T → ℝ) :
    S.H (fun i => gridCode s₀ (fun j => X i j + Δ i j)) ≤
      S.H (fun i => gridCode s₀ (X i)) +
        S.H (fun i j => floorIncrement s₀ (X i j) (Δ i j)) := by
  refine S.H_le_add_of_determined _ _ _ fun i _ k _ hcode hinc => ?_
  funext j
  apply Nat.cast_injective (R := ℤ)
  change (digit s₀ (X k j + Δ k j) : ℤ) = digit s₀ (X i j + Δ i j)
  have hc := congrFun hcode j
  dsimp only [gridCode] at hc
  rw [digit_add_eq_floorIncrement hs₀, digit_add_eq_floorIncrement hs₀]
  rw [hc, congrFun hinc j]

/-- **Lemma**: a perturbation whose mean is at most two cells in each coordinate
loses at most `4.25 T` bits of grid-code entropy. The fractional part in `digit` includes
the paper's reduction modulo one.
-/
theorem lemma_2_3_code_perturb {T s₀ : ℕ} (hs₀ : 2 ≤ s₀) (X Δ : ι → Fin T → ℝ)
    (hΔ : ∀ j, (s₀ : ℝ) * S.mean (fun i => |Δ i j|) ≤ 2) :
    S.H (fun i => gridCode s₀ (X i)) ≥
      S.H (fun i => gridCode s₀ (fun j => X i j + Δ i j)) - (17 / 4 : ℝ) * T := by
  have hrecon := S.H_gridCode_add_le (by omega : 0 < s₀) X Δ
  have hinc := S.H_intVector_le (fun i j => floorIncrement s₀ (X i j) (Δ i j))
    (fun j => S.mean_abs_floorIncrement_le_three s₀ (fun i => X i j) (fun i => Δ i j) (hΔ j))
  linarith

/-- A vector shift determined by an observable `R` costs at most `H(R)+T` bits. No independence assumption is needed.
-/
theorem H_gridCode_shift_le {T s₀ : ℕ} (hs₀ : 0 < s₀) (Y : ι → Fin T → ℝ)
    (R : ι → β) (shift : β → Fin T → ℝ) :
    S.H (fun i => gridCode s₀ (Y i)) ≤
      S.H (fun i => gridCode s₀ (fun j => Y i j + shift (R i) j)) + S.H R + T := by
  let X := fun i => gridCode s₀ (Y i)
  let Z := fun i => gridCode s₀ (fun j => Y i j + shift (R i) j)
  have hfib : ∀ p, ((S.s.image fun i => (X i, (Z i, R i))).filter fun q => q.2 = p).card ≤
      2 ^ T := by
    intro p
    have hsub : ((S.s.image fun i => (X i, (Z i, R i))).filter fun q => q.2 = p) ⊆
        gridCandidates s₀ p.1 (shift p.2) ×ˢ {p} := by
      intro q hq
      obtain ⟨himage, heq⟩ := mem_filter.mp hq
      obtain ⟨i, _, rfl⟩ := mem_image.mp himage
      have hZ : Z i = p.1 := (Prod.mk.inj heq).1
      have hR : R i = p.2 := (Prod.mk.inj heq).2
      refine mem_product.mpr ⟨?_, mem_singleton.mpr heq⟩
      have hmem := gridCode_mem_candidates hs₀ (Y i) (shift (R i))
      change X i ∈ gridCandidates s₀ (Z i) (shift (R i)) at hmem
      simpa only [hZ, hR] using hmem
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_singleton, mul_one]
    exact card_gridCandidates_le s₀ p.1 (shift p.2)
  have h := S.H_le_add_add_logb_of_fiber X Z R (2 ^ T) hfib
  have hlog : logb 2 ((2 ^ T : ℕ) : ℝ) = T := by
    rw [Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_self_eq_one one_lt_two, mul_one]
  rwa [hlog] at h

/-- **Lemma**: adding an arbitrary deterministic real matrix times an integer
vector loses at most `H(R)+T` bits of grid-code entropy. The observables may be coupled.
The fractional part in `digit` includes reduction modulo one.
-/
theorem lemma_2_3_code_recon {T M s₀ : ℕ} (hs₀ : 2 ≤ s₀) (Y : ι → Fin T → ℝ)
    (R : ι → Fin M → ℤ) (A : Fin T → Fin M → ℝ) :
    S.H (fun i => gridCode s₀ (fun j => Y i j + ∑ k, A j k * (R i k : ℝ))) ≥
      S.H (fun i => gridCode s₀ (Y i)) - S.H R - T := by
  have h := S.H_gridCode_shift_le (by omega : 0 < s₀) Y R
    (fun r j => ∑ k, A j k * (r k : ℝ))
  linarith

end Sample

end LambertDigits.Averages
