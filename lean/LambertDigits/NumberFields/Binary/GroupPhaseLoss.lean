import LambertDigits.NumberFields.Binary.GroupData
import LambertDigits.NumberFields.Binary.FiniteBezout
import LambertDigits.PrimeInputs.PrimePhases

/-! # The exact resonance lattice and a global quadratic loss bound

a finite integer Bezout certificate, nearest-integer
rounding, Jordan's inequality and Cauchy--Schwarz give the global bound.
The constant depends only on the actual finite group exponent list.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary
namespace BinaryActionData
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (d : BinaryActionData G X)

/-- The phase loss is exactly its finite uniform-group average. -/
theorem phaseLoss_eq_average (θ : ℝ) :
    d.phaseLoss θ = (Fintype.card G : ℝ)⁻¹ *
      ∑ σ : G, (1 - Real.cos (2 * Real.pi * (d.exponent σ : ℝ) * θ)) := by
  exact d.distribution_sum (fun j => 1 - Real.cos (2 * Real.pi * (j.val : ℝ) * θ))

theorem phaseLoss_nonneg (θ : ℝ) : 0 ≤ d.phaseLoss θ := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (d.exponentDistribution_nonneg j) (sub_nonneg.mpr (Real.cos_le_one _))

/-- The quadratic loss bound in the literal distance-to-integers convention. -/
theorem phaseLoss_quadratic [Nonempty X] :
    ∃ c : ℝ, 0 < c ∧ ∀ δ θ : ℝ, 0 ≤ δ →
      LambertDigits.Collision.distanceOfIntegers δ ((d.gcd : ℝ) * θ) →
        c * δ ^ 2 ≤ d.phaseLoss θ := by
  obtain ⟨b, hb⟩ := finite_gcd_bezout (univ : Finset G) d.exponent
  have hb' : (d.gcd : ℤ) = ∑ σ : G, b σ * (d.exponent σ : ℤ) := hb
  let E : ℝ := ∑ σ : G, (b σ : ℝ) ^ 2
  have hE : 0 < E := bezout_energy_pos d.exponent d.gcd b d.gcd_pos hb'
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨8 / ((Fintype.card G : ℝ) * E), by positivity, ?_⟩
  intro δ θ hδ hgap
  let k : G → ℤ := fun σ => round ((d.exponent σ : ℝ) * θ)
  let r : G → ℝ := fun σ => (d.exponent σ : ℝ) * θ - (k σ : ℝ)
  have hbR : (d.gcd : ℝ) = ∑ σ : G, (b σ : ℝ) * (d.exponent σ : ℝ) := by
    exact_mod_cast hb'
  have hlin : (d.gcd : ℝ) * θ - ((∑ σ : G, b σ * k σ : ℤ) : ℝ) =
      ∑ σ : G, (b σ : ℝ) * r σ := by
    simp only [r, mul_sub, sum_sub_distrib, Int.cast_sum, Int.cast_mul]
    rw [hbR, sum_mul]
    congr 1
    apply sum_congr rfl
    intro σ _
    ring
  have hdist : δ ≤ |∑ σ : G, (b σ : ℝ) * r σ| := by
    rw [← hlin]
    exact hgap _
  have hdist2 : δ ^ 2 ≤ (∑ σ : G, (b σ : ℝ) * r σ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hδ hdist 2
  have hCS : (∑ σ : G, (b σ : ℝ) * r σ) ^ 2 ≤ E * ∑ σ : G, r σ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun σ => (b σ : ℝ)) r
  have hpoint (σ : G) :
      8 * r σ ^ 2 ≤ 1 - Real.cos (2 * Real.pi * (d.exponent σ : ℝ) * θ) := by
    have hj := LambertDigits.PrimeInputs.eight_mul_sq_le_one_sub_cos
      (abs_sub_round ((d.exponent σ : ℝ) * θ))
    have hp : Real.cos (2 * Real.pi * r σ) =
        Real.cos (2 * Real.pi * (d.exponent σ : ℝ) * θ) := by
      dsimp [r]
      convert Real.cos_sub_int_mul_two_pi
        (2 * Real.pi * (d.exponent σ : ℝ) * θ) (k σ) using 1 <;> congr 1 <;> ring
    change 8 * r σ ^ 2 ≤ 1 - Real.cos (2 * Real.pi * r σ) at hj
    simpa only [hp] using hj
  have hsum : 8 * (∑ σ : G, r σ ^ 2) ≤ (Fintype.card G : ℝ) * d.phaseLoss θ := by
    have h := Finset.sum_le_sum (fun σ (_ : σ ∈ (univ : Finset G)) => hpoint σ)
    rw [← mul_sum] at h
    rw [d.phaseLoss_eq_average, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    exact h
  have hnum : 8 * δ ^ 2 ≤ ((Fintype.card G : ℝ) * E) * d.phaseLoss θ := by
    have hm := mul_le_mul_of_nonneg_left hsum hE.le
    nlinarith
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (mul_pos hN hE)).mpr (by nlinarith)

/-- Every lattice point has zero phase loss. -/
theorem phaseLoss_eq_zero_of_integer {θ : ℝ}
    (hθ : ∃ k : ℤ, (d.gcd : ℝ) * θ = k) : d.phaseLoss θ = 0 := by
  obtain ⟨k, hk⟩ := hθ
  rw [d.phaseLoss_eq_average]
  have hz (σ : G) : 1 - Real.cos (2 * Real.pi * (d.exponent σ : ℝ) * θ) = 0 := by
    obtain ⟨q, hq⟩ := d.gcd_dvd σ
    have he : (d.exponent σ : ℝ) * θ = ((q : ℤ) * k : ℤ) := by
      rw [hq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      nlinarith [hk]
    have hc : Real.cos (2 * Real.pi * (d.exponent σ : ℝ) * θ) = 1 := by
      apply (Real.cos_eq_one_iff _).mpr
      refine ⟨(q : ℤ) * k, ?_⟩
      rw [mul_assoc, he]
      ring
    rw [hc, sub_self]
  simp [hz]

/-- the zero set is exactly the gcd resonance lattice.
-/
theorem phaseLoss_eq_zero_iff [Nonempty X] (θ : ℝ) :
    d.phaseLoss θ = 0 ↔ ∃ k : ℤ, (d.gcd : ℝ) * θ = k := by
  constructor
  · intro hzero
    obtain ⟨c, hc, hbound⟩ := d.phaseLoss_quadratic
    let y : ℝ := (d.gcd : ℝ) * θ
    have h := hbound |y - (round y : ℝ)| θ (abs_nonneg _) (fun k => round_le y k)
    rw [hzero] at h
    have hs : |y - (round y : ℝ)| ^ 2 = 0 := by nlinarith [sq_nonneg |y - (round y : ℝ)|]
    have hz : y - (round y : ℝ) = 0 := by exact abs_eq_zero.mp (eq_zero_of_pow_eq_zero hs)
    exact ⟨round y, sub_eq_zero.mp hz⟩
  · exact d.phaseLoss_eq_zero_of_integer

end BinaryActionData
#print axioms BinaryActionData.phaseLoss_quadratic
#print axioms BinaryActionData.phaseLoss_eq_zero_iff
end LambertDigits.NumberFields.Binary
