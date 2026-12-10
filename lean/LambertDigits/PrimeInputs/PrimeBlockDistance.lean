import LambertDigits.PrimeInputs.PrimeFoundations
import LambertDigits.PrimeInputs.PrimeMertens
import Mathlib.Data.Complex.BigOperators

/-!
# From character-weighted prime blocks to distance

The entire real part is estimated only after the complex sum.
The phase stays arbitrary, and no conjugation of the character is
needed: the conjugate block sum has the same norm.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.PrimeInputs

/-- The exact algebraic decomposition on each finite constant-prime-value block. -/
theorem sum_distance_summand_eq_mass_sub_re {g : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ : ℝ) (P : Finset ℕ)
    (hg : ∀ p ∈ P, g p = LambertDigits.Collision.ePhase θ) :
    (∑ p ∈ P, distanceSummand g χ t p) =
      (∑ p ∈ P, (p : ℝ)⁻¹) -
        (LambertDigits.Collision.ePhase θ *
          star (∑ p ∈ P, (χ (p : ZMod q) * archPhase t p) / (p : ℂ))).re := by
  rw [star_sum, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [distanceSummand, hg p hp]
  simp only [star_div₀, star_natCast, ← mul_div_assoc, Complex.div_natCast_re]
  ring

/-- An O(1) norm bound on the block costs only the same absolute
O(1) term in the distance lower bound. -/
theorem mass_sub_norm_le_sum_distance_summand {g : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ : ℝ) (P : Finset ℕ)
    (hg : ∀ p ∈ P, g p = LambertDigits.Collision.ePhase θ) :
    (∑ p ∈ P, (p : ℝ)⁻¹) -
      ‖∑ p ∈ P, (χ (p : ZMod q) * archPhase t p) / (p : ℂ)‖ ≤
        ∑ p ∈ P, distanceSummand g χ t p := by
  rw [sum_distance_summand_eq_mass_sub_re χ t θ P hg]
  apply sub_le_sub_left
  simpa only [norm_mul, norm_star, norm_ePhase, one_mul] using
    Complex.re_le_norm (LambertDigits.Collision.ePhase θ *
      star (∑ p ∈ P, (χ (p : ZMod q) * archPhase t p) / (p : ℂ)))

/-- The block bound as a direct lower bound for the full sum.
All unrestricted small-prime values are discarded by nonnegativity. -/
theorem prime_window_sub_block_norm_le_distance_square
    {g : ℕ → ℂ} (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ a b Z : ℝ)
    (hbZ : b ≤ Z)
    (hprime : ∀ p : ℕ, p.Prime → a < (p : ℝ) →
      (p : ℝ) ≤ b → g p = LambertDigits.Collision.ePhase θ) :
    LambertDigits.Arithmetic.Model.primeWindow a b - ‖primeBlockSum χ t a b‖ ≤ distanceSquare g χ t Z := by
  let P := (⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ))
  have hP : P ⊆ (⌊Z⌋₊).primesLE :=
    fun p hp => Nat.primesLE_mono (Nat.floor_mono hbZ) (mem_filter.mp hp).1
  have hconst : ∀ p ∈ P, g p = LambertDigits.Collision.ePhase θ := by
    intro p hp
    obtain ⟨hp', hap⟩ := mem_filter.mp hp
    obtain ⟨hpb, hprimep⟩ := Nat.mem_primesLE.mp hp'
    exact hprime p hprimep hap ((Nat.le_floor_iff' hprimep.ne_zero).mp hpb)
  exact (mass_sub_norm_le_sum_distance_summand χ t θ P hconst).trans
    (sum_distance_summand_le_distance_square hg χ t Z P hP)

#print axioms prime_window_sub_block_norm_le_distance_square

end LambertDigits.PrimeInputs
