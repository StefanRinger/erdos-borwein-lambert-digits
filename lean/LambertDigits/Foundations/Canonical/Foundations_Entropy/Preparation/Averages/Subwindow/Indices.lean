import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProgressionSample
import Mathlib.Data.Fintype.BigOperators

/-! # Exact sub-window indices

The corners in the relevant section are a finite dependent pair: a divisor `1≤d≤D` and a
block index `0≤t<W/(dℓ)`. A canonical finite enumeration gives the `Fin T` index
used by the Fourier and entropy modules. Residue lifts and dilation roots are
integer identities, so all later reconstruction statements refer to the exact
sample integers in the paper.
-/

open Finset

namespace LambertDigits.Averages

/-- The number `t_max(d)` of blocks in a sub-window (the relevant section).
-/
def subwindowBlockCount (W ℓ d : ℕ) : ℕ := W / (d * ℓ)

/-- The paper's corner set `𝓔_W`, represented as a finite dependent pair (the relevant section).
-/
abbrev SubwindowCorner (D W ℓ : ℕ) :=
  (d : Fin D) × Fin (subwindowBlockCount W ℓ (d.val + 1))

/-- The dilation `d∈{1,…,D}` of a corner (the relevant section).
-/
def SubwindowCorner.divisor {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) : ℕ := c.1.val + 1

/-- The block index `t∈{0,…,t_max(d)−1}` of a corner (the relevant section).
-/
def SubwindowCorner.block {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) : ℕ := c.2.val

/-- Every corner dilation is positive (the relevant section).
-/
theorem SubwindowCorner.divisor_pos {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) :
    0 < c.divisor := Nat.succ_pos _

/-- Every corner dilation is at most `D` (the relevant section).
-/
theorem SubwindowCorner.divisor_le {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) :
    c.divisor ≤ D := c.1.isLt

/-- Every corner block lies below the exact integer quotient (the relevant section).
-/
theorem SubwindowCorner.block_lt {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) :
    c.block < W / (c.divisor * ℓ) := c.2.isLt

/-- The number `T_W` of corners (the relevant section).
-/
def subwindowCornerCount (D W ℓ : ℕ) : ℕ := Fintype.card (SubwindowCorner D W ℓ)

/-- Exact count of corners as the sum of the block counts (the relevant section).
-/
theorem subwindowCornerCount_eq_sum (D W ℓ : ℕ) :
    subwindowCornerCount D W ℓ = ∑ d : Fin D, W / ((d.val + 1) * ℓ) := by
  change Fintype.card (Sigma fun d : Fin D => Fin (W / ((d.val + 1) * ℓ))) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- Enumeration used to transport corner vectors to the common `Fin T` Fourier
and entropy framework (the relevant section).
-/
noncomputable def subwindowCornerEquiv (D W ℓ : ℕ) :
    Fin (subwindowCornerCount D W ℓ) ≃ SubwindowCorner D W ℓ :=
  (Fintype.equivFin _).symm

/-- The unique residue lift `r_d(s)∈{0,…,d−1}` with `d | s+r_d(s)` (the relevant section).
-/
def residueLift (d : ℕ) (s : ℤ) : ℤ := (-s) % d

/-- Residue lifts are nonnegative (the relevant section).
-/
theorem residueLift_nonneg {d : ℕ} (hd : 0 < d) (s : ℤ) : 0 ≤ residueLift d s :=
  Int.emod_nonneg _ (by exact_mod_cast hd.ne')

/-- Residue lifts are strictly less than the dilation (the relevant section).
-/
theorem residueLift_lt {d : ℕ} (hd : 0 < d) (s : ℤ) : residueLift d s < d :=
  Int.emod_lt_of_pos _ (by exact_mod_cast hd)

/-- The lifted residue is divisible by its dilation (the relevant section).
-/
theorem dvd_add_residueLift (d : ℕ) (s : ℤ) : (d : ℤ) ∣ s + residueLift d s := by
  rw [Int.dvd_iff_emod_eq_zero, residueLift, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  simp

/-- The same residue lift works for every point of the fixed progression (the relevant section).
-/
theorem dvd_affine_add_residueLift {d L : ℕ} (hdL : d ∣ L) (s k : ℤ) :
    (d : ℤ) ∣ (L : ℤ) * k + s + residueLift d s := by
  have hdL' : (d : ℤ) ∣ (L : ℤ) := by exact_mod_cast hdL
  simpa only [add_assoc] using
    dvd_add (dvd_mul_of_dvd_left hdL' k) (dvd_add_residueLift d s)

/-- The initial offset `r_d(s)+dℓt` of a corner (the relevant section).
-/
def cornerBase {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) (s : ℤ) : ℤ :=
  residueLift c.divisor s + c.divisor * (ℓ * c.block : ℕ)

/-- The `j+1`-st positive shift in a corner's digit tail (the relevant section).
-/
def cornerShift {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) (s : ℤ) (j : ℕ) : ℤ :=
  cornerBase c s + c.divisor * (j + 1 : ℕ)

/-- Corner bases are nonnegative (the relevant section).
-/
theorem cornerBase_nonneg {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) (s : ℤ) :
    0 ≤ cornerBase c s :=
  add_nonneg (residueLift_nonneg c.divisor_pos s) (by positivity)

/-- Every corner starts strictly before the horizon `W` (the relevant section).
-/
theorem cornerBase_lt_window {D W ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) : cornerBase c s < W := by
  have hblock : (c.block + 1) * (c.divisor * ℓ) ≤ W :=
    Nat.mul_le_of_le_div _ _ _ c.block_lt
  have hdℓ : c.divisor ≤ c.divisor * ℓ := Nat.le_mul_of_pos_right _ hℓ
  have hr := residueLift_lt c.divisor_pos s
  have hblock' : ((c.block : ℤ) + 1) * ((c.divisor : ℤ) * ℓ) ≤ W := by
    exact_mod_cast hblock
  have hdℓ' : (c.divisor : ℤ) ≤ (c.divisor : ℤ) * ℓ := by exact_mod_cast hdℓ
  dsimp only [cornerBase]
  push_cast
  nlinarith

/-- Every digit-tail shift is at least one (the relevant section).
-/
theorem cornerShift_pos {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) (s : ℤ) (j : ℕ) :
    1 ≤ cornerShift c s j := by
  have hbase := cornerBase_nonneg c s
  have hd : (1 : ℤ) ≤ c.divisor := by exact_mod_cast c.divisor_pos
  have hj : (1 : ℤ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
  dsimp only [cornerShift]
  nlinarith

/-- An offset beyond `W+H` comes from a tail index with `d(j+1)>H` (the relevant section).
-/
theorem cornerShift_far_of_gt {D W ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (j H : ℕ)
    (hfar : (W + H : ℕ) < cornerShift c s j) : H < c.divisor * (j + 1) := by
  have hbase := cornerBase_lt_window hℓ c s
  dsimp only [cornerShift] at hfar
  have h : (H : ℤ) < (c.divisor : ℤ) * (j + 1 : ℕ) := by
    push_cast at hfar ⊢
    linarith
  exact_mod_cast h

/-- The natural root `m_{d,t}(n)` of a positive sample integer (the relevant section).
-/
def cornerRoot {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) (s n : ℤ) : ℕ :=
  ((n + residueLift c.divisor s) / c.divisor).toNat + ℓ * c.block

/-- Multiplying a corner root by its dilation exactly recovers the lifted
sample integer and block offset (the relevant section).
-/
theorem divisor_mul_cornerRoot {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) (s n : ℤ)
    (hn : 0 ≤ n) (hdiv : (c.divisor : ℤ) ∣ n + residueLift c.divisor s) :
    (c.divisor : ℤ) * (cornerRoot c s n : ℤ) = n + cornerBase c s := by
  have hq : 0 ≤ (n + residueLift c.divisor s) / (c.divisor : ℤ) :=
    Int.ediv_nonneg (add_nonneg hn (residueLift_nonneg c.divisor_pos s)) (by positivity)
  simp only [cornerRoot, Nat.cast_add, Int.toNat_of_nonneg hq, Nat.cast_mul]
  rw [mul_add, Int.mul_ediv_cancel' hdiv]
  dsimp only [cornerBase]
  push_cast
  ring

/-- The natural argument of a dilated digit-tail term is exactly the original
sample plus its corner shift (the relevant section).
-/
theorem divisor_mul_cornerRoot_add {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ)
    (s n : ℤ) (j : ℕ) (hn : 0 ≤ n)
    (hdiv : (c.divisor : ℤ) ∣ n + residueLift c.divisor s) :
    ((c.divisor * (cornerRoot c s n + j + 1) : ℕ) : ℤ) = n + cornerShift c s j := by
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_add, mul_add, divisor_mul_cornerRoot c s n hn hdiv]
  dsimp only [cornerShift]
  push_cast
  ring

/-- The positive natural argument in the exact dilation formula agrees with
the absolute-value extension used by the variance theorem (the relevant section).
-/
theorem natAbs_add_cornerShift {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ)
    (s n : ℤ) (j : ℕ) (hn : 0 ≤ n)
    (hdiv : (c.divisor : ℤ) ∣ n + residueLift c.divisor s) :
    (n + cornerShift c s j).natAbs = c.divisor * (cornerRoot c s n + j + 1) := by
  rw [← divisor_mul_cornerRoot_add c s n j hn hdiv, Int.natAbs_natCast]

/-- The quotient in a corner root is the exact real ceiling of `n/d`, so the
indices coincide with the paper's displayed definition (the relevant section).
-/
theorem quotient_residueLift_eq_ceil {d : ℕ} (hd : 0 < d) (s n : ℤ)
    (hdiv : (d : ℤ) ∣ n + residueLift d s) :
    (n + residueLift d s) / d = ⌈(n : ℝ) / d⌉ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmul := Int.mul_ediv_cancel' hdiv
  have hmulR : (d : ℝ) * ((n + residueLift d s) / (d : ℤ) : ℤ) =
      (n : ℝ) + residueLift d s := by exact_mod_cast hmul
  have hr0 : (0 : ℝ) ≤ residueLift d s := by exact_mod_cast residueLift_nonneg hd s
  have hrlt : (residueLift d s : ℝ) < d := by exact_mod_cast residueLift_lt hd s
  symm
  apply Int.ceil_eq_iff.mpr
  constructor
  · rw [lt_div_iff₀ hdR]
    nlinarith
  · rw [div_le_iff₀ hdR]
    nlinarith

/-- Exact ceiling form of the corner root, including the deterministic block
offset (the relevant section).
-/
theorem cornerRoot_eq_ceil {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) (s n : ℤ)
    (hn : 0 ≤ n) (hdiv : (c.divisor : ℤ) ∣ n + residueLift c.divisor s) :
    (cornerRoot c s n : ℤ) = ⌈(n : ℝ) / c.divisor⌉ + ℓ * c.block := by
  have hq : 0 ≤ (n + residueLift c.divisor s) / (c.divisor : ℤ) :=
    Int.ediv_nonneg (add_nonneg hn (residueLift_nonneg c.divisor_pos s)) (by positivity)
  simp only [cornerRoot, Nat.cast_add, Int.toNat_of_nonneg hq, Nat.cast_mul]
  rw [quotient_residueLift_eq_ceil c.divisor_pos s n hdiv]

end LambertDigits.Averages
