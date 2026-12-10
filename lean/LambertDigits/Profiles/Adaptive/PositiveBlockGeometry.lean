import LambertDigits.Profiles.Adaptive.PositivePivotRates

/-! # Exact complete blocks, with both boundary losses and rounding -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive

/-- Paper: prop:positive (Proposition F.32), the actual complete
blocks in the interval after the initial cutoff and before the last margin.
-/
def fullBlockCount (H k L ell : ℕ) : ℕ := (ell-L-H)/(k+L)

/-- Paper: prop:positive (Proposition F.32), the actual number of
complete blocks with the literal new parameters.
-/
def pivotBlockCount (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℕ :=
  fullBlockCount (initialCutoff B Y) (pivotGap B c Γ s Y) (blockMargin s Y) (ell Y)

/-- Paper: prop:positive (Proposition F.32), the exact quotient
counts only complete blocks within both retained boundaries.
-/
theorem fullBlocksFit (H k L ell : ℕ) (hH : H+L ≤ ell) :
    H+fullBlockCount H k L ell*(k+L)+L ≤ ell := by
  have h := Nat.div_mul_le_self (ell-L-H) (k+L)
  unfold fullBlockCount
  omega

/-- Paper: prop:positive (Proposition F.32), the full finite
capacity loss from both boundaries and the last incomplete block.
-/
theorem fullBlockRateBounds {H k L ell : ℕ}
    (hell : 0 < ell) (hKL : 0 < k + L) (hHL : H + L ≤ ell) :
    0 ≤ 1 - (fullBlockCount H k L ell : ℝ) * (k + L : ℕ) / ell ∧
      1 - (fullBlockCount H k L ell : ℝ) * (k + L : ℕ) / ell ≤
        ((H + L + k + L : ℕ) : ℝ) / ell := by
  let q := ell - L - H
  let b := fullBlockCount H k L ell
  have hq : q + H + L = ell := by dsimp only [q]; omega
  have hlo : b * (k + L) ≤ ell := by
    have h := Nat.div_mul_le_self q (k + L)
    change b * (k + L) ≤ q at h
    omega
  have hhi : ell ≤ b * (k + L) + (H + L + k + L) := by
    have hmod := Nat.mod_lt q hKL
    have heq := Nat.mod_add_div q (k + L)
    change q % (k + L) + (k + L) * b = q at heq
    rw [mul_comm (k + L) b] at heq
    omega
  have helr : (0 : ℝ) < ell := by exact_mod_cast hell
  have hlr : (b : ℝ) * (k + L : ℕ) ≤ (ell : ℝ) := by exact_mod_cast hlo
  have hur : (ell : ℝ) ≤ (b : ℝ) * (k + L : ℕ) + (H + L + k + L : ℕ) := by
    exact_mod_cast hhi
  constructor
  · exact sub_nonneg.mpr ((div_le_one helr).mpr hlr)
  · rw [sub_le_iff_le_add, ← add_div]
    exact (one_le_div helr).mpr (by linarith)
end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.fullBlockRateBounds
