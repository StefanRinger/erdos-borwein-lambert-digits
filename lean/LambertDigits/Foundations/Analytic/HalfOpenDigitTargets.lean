import LambertDigits.Resonance.Geometry.Converse.IntervalTower

/-! The exact half-open target equivalence, retaining the right endpoint
excluded in the paper rather than the closed enclosure used in towers. -/
noncomputable section
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: top:target, the literal periodic half-open
base-B word target.
-/
def halfOpenDigitTarget (B ell c : ℕ) (x : ℝ) : Prop :=
  ∃ z : ℤ, (z : ℝ) + (c : ℝ) / (B : ℝ)^ell ≤ x ∧
    x < (z : ℝ) + ((c : ℝ) + 1) / (B : ℝ)^ell

/-- Paper: top:target, both directions of the exact
word-code target equivalence, including the half-open boundary.
-/
theorem wordCodeHalfOpenTarget {B : ℕ} (hB : 0 < B) (ell : ℕ)
    (x : ℝ) (c : Fin (B^ell)) :
    wordCodeFin hB ell x = c ↔ halfOpenDigitTarget B ell c.val x := by
  have hp : (0 : ℝ) < (B : ℝ)^ell := pow_pos (Nat.cast_pos.mpr hB) _
  have hc0 : (0 : ℝ) ≤ c.val := Nat.cast_nonneg _
  have hc1 : (c.val : ℝ) + 1 ≤ (B : ℝ)^ell := by
    exact_mod_cast (show c.val + 1 ≤ B^ell from c.isLt)
  constructor
  · intro h
    have hf : ⌊(B : ℝ)^ell * Int.fract x⌋₊ = c.val := congrArg Fin.val h
    have hb := (Nat.floor_eq_iff (mul_nonneg hp.le (Int.fract_nonneg x))).mp hf
    refine ⟨⌊x⌋, ?_, ?_⟩
    · have hh : (c.val : ℝ) / (B : ℝ)^ell ≤ Int.fract x :=
        (div_le_iff₀ hp).mpr (by nlinarith [hb.1])
      change (c.val : ℝ) / (B : ℝ)^ell ≤ x - (⌊x⌋ : ℝ) at hh
      linarith
    · have hh : Int.fract x < ((c.val : ℝ) + 1) / (B : ℝ)^ell :=
        (lt_div_iff₀ hp).mpr (by nlinarith [hb.2])
      change x - (⌊x⌋ : ℝ) < ((c.val : ℝ) + 1) / (B : ℝ)^ell at hh
      linarith
  · rintro ⟨z, hlo, hhi⟩
    have hzx : (z : ℝ) ≤ x := by linarith [div_nonneg hc0 hp.le]
    have hxz : x < (z : ℝ) + 1 := by linarith [(div_le_one hp).mpr hc1]
    have hfloor : ⌊x⌋ = z := Int.floor_eq_iff.mpr ⟨hzx,hxz⟩
    apply Fin.ext
    change ⌊(B : ℝ)^ell * Int.fract x⌋₊ = c.val
    apply (Nat.floor_eq_iff (mul_nonneg hp.le (Int.fract_nonneg x))).mpr
    have hfract : Int.fract x = x - (z : ℝ) := by
      change x - (⌊x⌋ : ℝ) = x - (z : ℝ)
      rw [hfloor]
    rw [hfract]
    constructor
    · have hh : (c.val : ℝ) / (B : ℝ)^ell ≤ x - (z : ℝ) := by linarith
      have hh' := (div_le_iff₀ hp).mp hh
      nlinarith
    · have hh : x - (z : ℝ) < ((c.val : ℝ) + 1) / (B : ℝ)^ell := by linarith
      have hh' := (lt_div_iff₀ hp).mp hh
      nlinarith

end LambertDigits.Foundations.Analytic
