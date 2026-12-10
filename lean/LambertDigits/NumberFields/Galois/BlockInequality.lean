import LambertDigits.PrimeInputs.PrimeBlockDistance

/-!
# The finite block inequality (3.96)

The statement holds for every finite index set with nonnegative weights.
Neither Mertens' theorem, multiplicativity, nor a prime number theorem is used.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois

/-- Comparison with an arbitrary constant phase. -/
theorem weighted_defect_compare {α : Type*} (S : Finset α)
    (g T : α → ℂ) (w : α → ℝ) (z : ℂ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hT : ∀ p ∈ S, ‖T p‖ ≤ 1)
    (hz : ‖z‖ = 1) :
    (∑ p ∈ S, w p) - ‖∑ p ∈ S, T p * (w p : ℂ)‖ -
        ∑ p ∈ S, ‖g p - z‖ * w p ≤
      ∑ p ∈ S, (1 - (g p * T p).re) * w p := by
  have hpoint : ∀ p ∈ S,
      (g p * T p).re * w p ≤
        (z * T p).re * w p + ‖g p - z‖ * w p := by
    intro p hp
    have hr : (g p * T p - z * T p).re ≤ ‖g p - z‖ := by
      calc
        _ ≤ ‖g p * T p - z * T p‖ := Complex.re_le_norm _
        _ = ‖g p - z‖ * ‖T p‖ := by rw [← sub_mul, norm_mul]
        _ ≤ ‖g p - z‖ := by
          simpa using mul_le_mul_of_nonneg_left (hT p hp) (norm_nonneg (g p - z))
    have hr' : (g p * T p).re ≤ (z * T p).re + ‖g p - z‖ := by
      simpa only [Complex.sub_re, sub_le_iff_le_add, add_comm] using hr
    simpa only [add_mul] using mul_le_mul_of_nonneg_right hr' (hw p hp)
  have hsum := sum_le_sum hpoint
  have hconst : (∑ p ∈ S, (z * T p).re * w p) ≤
      ‖∑ p ∈ S, T p * (w p : ℂ)‖ := by
    have heq : (∑ p ∈ S, (z * T p).re * w p) =
        (z * ∑ p ∈ S, T p * (w p : ℂ)).re := by
      simp only [Finset.mul_sum, Complex.re_sum, ← mul_assoc,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [heq]
    simpa only [norm_mul, hz, one_mul] using
      Complex.re_le_norm (z * ∑ p ∈ S, T p * (w p : ℂ))
  simp only [sum_add_distrib] at hsum
  simp only [sub_mul, one_mul, sum_sub_distrib]
  linarith

/-- Paper (3.96), in weighted form. In particular, it holds at p|q. -/
theorem partial_block_inequality {α : Type*} (S : Finset α)
    (P : Set α) (g T : α → ℂ) (w : α → ℝ) (z : ℂ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hT : ∀ p ∈ S, ‖T p‖ ≤ 1)
    (hz : ‖z‖ = 1)
    (hg : ∀ p ∈ S, g p = if p ∈ P then z else 1) :
    (∑ p ∈ S, w p) - ‖∑ p ∈ S, T p * (w p : ℂ)‖ -
        2 * min (∑ p ∈ S.filter (fun p => p ∈ P), w p)
          (∑ p ∈ S.filter (fun p => p ∉ P), w p) ≤
      ∑ p ∈ S, (1 - (g p * T p).re) * w p := by
  have hz1 : ‖z - 1‖ ≤ 2 := by
    simpa only [hz, norm_one, one_add_one_eq_two] using norm_sub_le z (1 : ℂ)
  have h1z : ‖(1 : ℂ) - z‖ ≤ 2 := by simpa only [norm_sub_rev] using hz1
  have hcost1 : (∑ p ∈ S, ‖g p - 1‖ * w p) ≤
      2 * ∑ p ∈ S.filter (fun p => p ∈ P), w p := by
    rw [sum_filter, Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    rw [hg p hp]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right hz1 (hw p hp)
    · simp
  have hcostz : (∑ p ∈ S, ‖g p - z‖ * w p) ≤
      2 * ∑ p ∈ S.filter (fun p => p ∉ P), w p := by
    rw [sum_filter, Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    rw [hg p hp]
    by_cases h : p ∈ P
    · simp [h]
    · simp only [h, if_false, not_false_eq_true, if_true]
      exact mul_le_mul_of_nonneg_right h1z (hw p hp)
  have hbound1 := weighted_defect_compare S g T w 1 hw hT (by simp)
  have hboundz := weighted_defect_compare S g T w z hw hT hz
  rcases le_total (∑ p ∈ S.filter (fun p => p ∈ P), w p)
      (∑ p ∈ S.filter (fun p => p ∉ P), w p) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

/-- A finite prime block with exactly the TT conjugation being used. -/
theorem prime_partial_block_inequality (S : Finset ℕ) (P : Set ℕ)
    {g : ℕ → ℂ} {q : ℕ} (χ : DirichletCharacter ℂ q) (t θ : ℝ)
    (hg : ∀ p ∈ S, g p = if p ∈ P then LambertDigits.Collision.ePhase θ else 1) :
    (∑ p ∈ S, (p : ℝ)⁻¹) -
        ‖∑ p ∈ S, (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p) / (p : ℂ)‖ -
        2 * min (∑ p ∈ S.filter (fun p => p ∈ P), (p : ℝ)⁻¹)
          (∑ p ∈ S.filter (fun p => p ∉ P), (p : ℝ)⁻¹) ≤
      ∑ p ∈ S, LambertDigits.PrimeInputs.distanceSummand g χ t p := by
  have h := partial_block_inequality S P g
    (fun p => star (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p))
    (fun p => (p : ℝ)⁻¹) (LambertDigits.Collision.ePhase θ)
    (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
    (fun p _ => by simpa only [norm_star, norm_mul, LambertDigits.PrimeInputs.norm_archPhase, mul_one]
      using χ.norm_le_one (p : ZMod q))
    (LambertDigits.PrimeInputs.norm_ePhase θ) hg
  have heq : (∑ p ∈ S, star (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p) *
      (((p : ℝ)⁻¹ : ℝ) : ℂ)) =
      star (∑ p ∈ S, (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p) / (p : ℂ)) := by
    simp [div_eq_mul_inv, star_sum, Complex.ofReal_inv, mul_comm]
  rw [heq, norm_star] at h
  simpa only [LambertDigits.PrimeInputs.distanceSummand, div_eq_mul_inv] using h

/-- The minimum is exactly the absolute value of the mass difference. -/
theorem mass_sub_two_min (m a : ℝ) : m - 2 * min a (m - a) = |m - 2 * a| := by
  rcases le_total a (m - a) with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith)]
  · rw [min_eq_right h, abs_of_nonpos (by linarith)]
    ring

#print axioms partial_block_inequality
#print axioms prime_partial_block_inequality

end LambertDigits.NumberFields.Galois
