import LambertDigits.NumberFields.Ideals.MomentsGroup
import Mathlib.Algebra.GCDMonoid.Finset
import LambertDigits.Collision.Foundations

/-! # The actual finite group data in the binary case

the exponent is determined by the literal fixed-point
count. Its distribution is the uniform law of the given finite group.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary
variable (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]

/-- The binary fixed-point hypothesis, with its actual nonnegative exponent. -/
structure BinaryActionData where
  exponent : G → ℕ
  binary : ∀ σ, 2 ^ exponent σ = fixedPointCount G X σ + 1

namespace BinaryActionData
variable {G X} (d : BinaryActionData G X)

/-- The exponent at the identity, so that the degree is `2^m-1`. -/
def m : ℕ := d.exponent 1

@[simp] theorem fixedPointCount_one : fixedPointCount G X (1 : G) = Fintype.card X := by
  unfold fixedPointCount
  simpa only [MulAction.fixedBy, one_smul, Set.setOf_true] using
    Fintype.card_congr (Equiv.Set.univ X)

/-- The identity gives the exact degree relation. -/
theorem degree_eq : 2 ^ d.m = Fintype.card X + 1 := by
  simpa only [m, fixedPointCount_one] using d.binary 1

/-- Every actual exponent is at most the identity exponent. -/
theorem exponent_le (σ : G) : d.exponent σ ≤ d.m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [d.binary, d.degree_eq]
  exact Nat.add_le_add_right (fixedPointCount_le G X σ) 1

/-- The actual exponent as an element of the complete finite value set. -/
def exponentIndex (σ : G) : Fin (d.m + 1) :=
  ⟨d.exponent σ, Nat.lt_succ_of_le (d.exponent_le σ)⟩

/-- The fraction of group elements having exactly the given exponent. -/
def exponentDistribution (j : Fin (d.m + 1)) : ℝ :=
  ((univ.filter (fun σ : G => d.exponentIndex σ = j)).card : ℝ) / Fintype.card G

/-- The paper's finite exponent polynomial on the unit circle. -/
def phasePolynomial (θ : ℝ) : ℂ :=
  ∑ j : Fin (d.m + 1), (d.exponentDistribution j : ℂ) *
    LambertDigits.Collision.ePhase (θ * (j.val : ℝ))

/-- The nonnegative phase loss `F`. -/
def phaseLoss (θ : ℝ) : ℝ :=
  ∑ j : Fin (d.m + 1), d.exponentDistribution j *
    (1 - Real.cos (2 * Real.pi * (j.val : ℝ) * θ))

/-- The gcd of all occurring exponents; zero exponents do not affect it. -/
def gcd : ℕ := univ.gcd d.exponent

/-- The actual parity sign of the fixed-point exponent. -/
def paritySign (σ : G) : ℝ := (-1) ^ d.exponent σ

/-- The value of the exponent polynomial at minus one. -/
def parityMean : ℝ := ∑ j : Fin (d.m + 1), d.exponentDistribution j * (-1) ^ j.val

theorem exponentDistribution_nonneg (j : Fin (d.m + 1)) :
    0 ≤ d.exponentDistribution j := by unfold exponentDistribution; positivity

theorem exponentDistribution_pos_iff (j : Fin (d.m + 1)) :
    0 < d.exponentDistribution j ↔ ∃ σ, d.exponent σ = j.val := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [exponentDistribution, div_pos_iff_of_pos_right hG, Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, congrArg Fin.val (by simpa using hσ)⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, by simpa using (Fin.ext hσ : d.exponentIndex σ = j)⟩

theorem exponentDistribution_eq_mass :
    d.exponentDistribution =
      finiteCountMass (fun _ : G => (Fintype.card G : ℝ)⁻¹) d.exponentIndex := by
  funext j
  simp only [exponentDistribution, finiteCountMass, ← sum_filter, sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- Summing any observable against the exponent law is the actual group average. -/
theorem distribution_sum (f : Fin (d.m + 1) → ℝ) :
    (∑ j, d.exponentDistribution j * f j) =
      (Fintype.card G : ℝ)⁻¹ * ∑ σ : G, f (d.exponentIndex σ) := by
  rw [d.exponentDistribution_eq_mass]
  simp only [finiteCountMass, sum_mul]
  rw [sum_comm]
  simp only [ite_mul, zero_mul]
  simp [mul_sum]

/-- The literal exponent masses sum to one. -/
theorem distribution_total : (∑ j, d.exponentDistribution j) = 1 := by
  simpa [Fintype.card_ne_zero] using d.distribution_sum (fun _ => 1)

/-- The identity exponent always occurs with positive mass. -/
theorem top_mass_pos : 0 < d.exponentDistribution ⟨d.m, Nat.lt_succ_self _⟩ :=
  (d.exponentDistribution_pos_iff _).mpr ⟨1, rfl⟩

/-- The gcd divides every exponent, including zero. -/
theorem gcd_dvd (σ : G) : d.gcd ∣ d.exponent σ := Finset.gcd_dvd (mem_univ σ)

theorem gcd_dvd_m : d.gcd ∣ d.m := d.gcd_dvd 1

/-- A common divisor of all actual exponents divides their gcd. -/
theorem dvd_gcd {k : ℕ} (h : ∀ σ, k ∣ d.exponent σ) : k ∣ d.gcd :=
  Finset.dvd_gcd fun σ _ => h σ

/-- A nonempty root set gives a positive identity exponent. -/
theorem m_pos [Nonempty X] : 0 < d.m := by
  have h := d.degree_eq
  have hx := Fintype.card_pos (α := X)
  by_contra hm
  have hm0 : d.m = 0 := by omega
  simp only [hm0, pow_zero] at h
  omega

/-- The gcd is positive because the identity exponent is positive. -/
theorem gcd_pos [Nonempty X] : 0 < d.gcd := by
  have hm := d.m_pos
  by_contra h
  have hg : d.gcd = 0 := by omega
  have hdiv := d.gcd_dvd_m
  rw [hg, zero_dvd_iff] at hdiv
  omega

/-- An exponent equal to one forces gcd one. -/
theorem gcd_eq_one_of_exponent_one {σ : G} (hσ : d.exponent σ = 1) : d.gcd = 1 := by
  have h := d.gcd_dvd σ
  simpa [hσ] using h

/-- A positive exponent-one mass forces gcd one. -/
theorem gcd_eq_one_of_one_mass (hm : 0 < d.m)
    (h : 0 < d.exponentDistribution ⟨1, by omega⟩) : d.gcd = 1 := by
  obtain ⟨σ, hσ⟩ := (d.exponentDistribution_pos_iff _).mp h
  exact d.gcd_eq_one_of_exponent_one hσ

/-- The binary exponent is unchanged on taking inverses. -/
theorem exponent_inv (σ : G) : d.exponent σ⁻¹ = d.exponent σ := by
  apply (Nat.pow_right_injective (by decide : 1 < 2))
  change 2 ^ d.exponent σ⁻¹ = 2 ^ d.exponent σ
  rw [d.binary, d.binary]
  have hcount : fixedPointCount G X σ⁻¹ = fixedPointCount G X σ := by
    unfold fixedPointCount
    have hs : MulAction.fixedBy X σ⁻¹ = MulAction.fixedBy X σ := by
      ext x
      change σ⁻¹ • x = x ↔ σ • x = x
      rw [inv_smul_eq_iff]
      exact eq_comm
    exact Fintype.card_congr (Equiv.cast (congrArg (fun s : Set X => ↥s) hs))
  omega

end BinaryActionData
#print axioms BinaryActionData.distribution_sum
#print axioms BinaryActionData.exponent_inv
end LambertDigits.NumberFields.Binary
