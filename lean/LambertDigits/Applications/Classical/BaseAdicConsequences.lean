import LambertDigits.Applications.Classical.Definitions
import Mathlib.Data.EReal.Basic

/-! # Consequences of the B-adic bound

The analytic bound is supplied as an explicit theorem parameter. This file
proves its algebraic consequences and the exact supremum statement; it does
not claim to replace the analytic bound. The exponent takes values in the
extended reals, so an unbounded exponent is represented correctly even
outside the thin class.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Applications.Classical

/-- A finite B-adic representation, including integers. -/
def IsBadicRational (B : ℕ) (x : ℝ) : Prop :=
  ∃ p : ℤ, ∃ h : ℕ, x = (p : ℝ) / (B : ℝ) ^ h

/-- Strict approximation with exponent μ succeeds for infinitely many h ≥ 1. -/
def BadicApproximable (B : ℕ) (x μ : ℝ) : Prop :=
  ∃ᶠ h : ℕ in atTop, 1 ≤ h ∧
    ∃ p : ℤ, |x - (p : ℝ) / (B : ℝ) ^ h| < (B : ℝ) ^ (-μ * (h : ℝ))

/-- The actual supremum of all real approximation parameters. -/
def badicApproximationExponent (B : ℕ) (x : ℝ) : EReal :=
  sSup ((fun μ : ℝ => (μ : EReal)) '' {μ : ℝ | BadicApproximable B x μ})

/-- The strict asymptotic bound excludes every finite B-adic representation. -/
theorem not_isBadicRational_of_bound {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hbound : BadicApproximationBound B x) : ¬ IsBadicRational B x := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hB0 : (B : ℝ) ≠ 0 := hBpos.ne'
  obtain ⟨H, hH, hlarge⟩ := hbound 1 zero_lt_one
  rintro ⟨p, h, hx⟩
  let q : ℤ := p * (B : ℤ) ^ H
  have heq : x = (q : ℝ) / (B : ℝ) ^ (H + h) := by
    rw [hx]
    dsimp [q]
    push_cast
    rw [pow_add]
    field_simp <;> ring
  have hbad := hlarge (H + h) (Nat.le_add_right H h) q
  rw [← heq, sub_self, abs_zero] at hbad
  exact (not_lt_of_ge (Real.rpow_pos_of_pos hBpos _).le) hbad

/-- Flooring B^h x supplies the strict exponent-one approximation for every h. -/
theorem exists_badic_approximation_one {B : ℕ} (hB : 2 ≤ B) (x : ℝ) (h : ℕ) :
    ∃ p : ℤ, |x - (p : ℝ) / (B : ℝ) ^ h| < (B : ℝ) ^ (-(h : ℝ)) := by
  let d : ℝ := (B : ℝ) ^ h
  have hd : 0 < d := pow_pos (by exact_mod_cast (by omega : 0 < B)) h
  refine ⟨⌊d * x⌋, ?_⟩
  have hnonneg : 0 ≤ d * x - (⌊d * x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
  have hlt : d * x - (⌊d * x⌋ : ℝ) < 1 := by
    linarith [Int.lt_floor_add_one (d * x)]
  have hid : x - (⌊d * x⌋ : ℝ) / d =
      (d * x - (⌊d * x⌋ : ℝ)) / d := by
    field_simp <;> ring
  have happrox : |x - (⌊d * x⌋ : ℝ) / d| < 1 / d := by
    rw [hid, abs_div, abs_of_nonneg hnonneg, abs_of_pos hd]
    exact (div_lt_div_iff_of_pos_right hd).mpr hlt
  simpa only [d, Real.rpow_neg (Nat.cast_nonneg B), Real.rpow_natCast, one_div]
    using happrox

/-- Exponent one is attained infinitely often for every real number. -/
theorem badicApproximable_one {B : ℕ} (hB : 2 ≤ B) (x : ℝ) :
    BadicApproximable B x 1 := by
  apply frequently_atTop.mpr
  intro H
  refine ⟨max H 1, le_max_left _ _, le_max_right _ _, ?_⟩
  simpa only [neg_one_mul] using exists_badic_approximation_one hB x (max H 1)

/-- The asymptotic strict lower bound excludes every exponent greater than one. -/
theorem badicApproximable_le_one_of_bound {B : ℕ} {x μ : ℝ}
    (hbound : BadicApproximationBound B x) (hμ : BadicApproximable B x μ) : μ ≤ 1 := by
  by_contra hnot
  have hμ1 : 1 < μ := lt_of_not_ge hnot
  obtain ⟨H, hH, hlarge⟩ := hbound (μ - 1) (sub_pos.mpr hμ1)
  obtain ⟨h, hHh, hh, p, hp⟩ := frequently_atTop.mp hμ H
  have hbad := hlarge h hHh p
  have hrewrite : 1 + (μ - 1) = μ := by ring
  rw [hrewrite] at hbad
  exact (not_lt_of_ge hbad.le) hp

/-- The exact supremum in the paragraph immediately following Proposition.
-/
theorem badicApproximationExponent_eq_one_of_bound {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hbound : BadicApproximationBound B x) : badicApproximationExponent B x = 1 := by
  apply le_antisymm
  · apply sSup_le
    rintro μ ⟨ν, hν, rfl⟩
    exact EReal.coe_le_coe (badicApproximable_le_one_of_bound hbound hν)
  · apply le_sSup
    exact ⟨1, badicApproximable_one hB x, rfl⟩

/-- The reduced denominator is coprime to B if every nonintegral integer
multiple obeys the same B-adic bound. This is the scaling argument of 9.7(i). -/
theorem den_coprime_of_scaled_bounds {B : ℕ} (hB : 2 ≤ B) (r : ℚ)
    (hscaled : ∀ m : ℤ, (∀ z : ℤ, (m : ℝ) * (r : ℝ) ≠ (z : ℝ)) →
      BadicApproximationBound B ((m : ℝ) * (r : ℝ))) : r.den.Coprime B := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  by_contra hne
  let g : ℕ := r.den.gcd B
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left B r.den_pos
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hgden : g ∣ r.den := Nat.gcd_dvd_left _ _
  have hgB : g ∣ B := Nat.gcd_dvd_right _ _
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have hrden0 : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  let m : ℤ := (r.den / g : ℕ)
  have hmg : (m : ℝ) * (g : ℝ) = (r.den : ℝ) := by
    dsimp [m]
    exact_mod_cast Nat.div_mul_cancel hgden
  have hy : (m : ℝ) * (r : ℝ) = (r.num : ℝ) / (g : ℝ) := by
    apply (eq_div_iff hg0).mpr
    calc (m : ℝ) * (r : ℝ) * (g : ℝ) = ((m : ℝ) * (g : ℝ)) * (r : ℝ) := by ring
      _ = (r.den : ℝ) * (r : ℝ) := by rw [hmg]
      _ = (r.num : ℝ) := by rw [Rat.cast_def]; field_simp
  have hnonint (z : ℤ) : (m : ℝ) * (r : ℝ) ≠ (z : ℝ) := by
    intro hz
    rw [hy] at hz
    have hnum : (r.num : ℝ) = (z : ℝ) * (g : ℝ) := (div_eq_iff hg0).mp hz
    have hnumZ : r.num = z * (g : ℤ) := by exact_mod_cast hnum
    have hgdnum : (g : ℤ) ∣ r.num := ⟨z, by simpa only [mul_comm] using hnumZ⟩
    exact hne (Nat.eq_one_of_dvd_coprimes r.reduced (Int.natCast_dvd.mp hgdnum) hgden)
  apply not_isBadicRational_of_bound hB (hscaled m hnonint)
  refine ⟨r.num * (B / g : ℕ), 1, ?_⟩
  rw [hy, pow_one, Int.cast_mul, Int.cast_natCast]
  apply (div_eq_div_iff hg0 hB0).mpr
  have hBg : ((B / g : ℕ) : ℝ) * (g : ℝ) = (B : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hgB
  simpa only [mul_assoc] using (congrArg (fun t : ℝ => (r.num : ℝ) * t) hBg).symm

#print axioms not_isBadicRational_of_bound
#print axioms exists_badic_approximation_one
#print axioms badicApproximable_one
#print axioms badicApproximationExponent_eq_one_of_bound
#print axioms den_coprime_of_scaled_bounds

end LambertDigits.Applications.Classical
