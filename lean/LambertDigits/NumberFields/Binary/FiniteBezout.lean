import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # A finite integer Bezout certificate for the resonance gcd -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary

/-- The gcd of finitely many natural numbers is an integer linear combination. -/
theorem finite_gcd_bezout {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∃ b : ι → ℤ, ((s.gcd f : ℕ) : ℤ) = ∑ i ∈ s, b i * (f i : ℤ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨b, hb⟩ := ih
    let A : ℤ := Nat.gcdA (f a) (s.gcd f)
    let B : ℤ := Nat.gcdB (f a) (s.gcd f)
    refine ⟨fun i => if i = a then A else B * b i, ?_⟩
    rw [Finset.gcd_insert, Finset.sum_insert ha]
    have he (i : ι) (hi : i ∈ s) : i ≠ a := by
      intro h; exact ha (h ▸ hi)
    simp only [ite_true]
    have hs : (∑ i ∈ s, (if i = a then A else B * b i) * (f i : ℤ)) =
        B * ((s.gcd f : ℕ) : ℤ) := by
      rw [hb, mul_sum]
      apply sum_congr rfl
      intro i hi
      simp only [ite_eq_right (he i hi)]
      ring
    rw [hs]
    have h := Nat.gcd_eq_gcd_ab (x := f a) (y := s.gcd f)
    change ((f a).gcd (s.gcd f) : ℤ) = _
    dsimp [A, B]
    linarith

/-- A nonzero integer combination has a strictly positive coefficient energy. -/
theorem bezout_energy_pos {ι : Type*} [Fintype ι] (f : ι → ℕ) (g : ℕ)
    (b : ι → ℤ) (hg : 0 < g) (h : (g : ℤ) = ∑ i, b i * (f i : ℤ)) :
    0 < ∑ i, (b i : ℝ) ^ 2 := by
  apply (Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)).mpr
  by_contra hn
  push_neg at hn
  have hz (i : ι) : b i = 0 := by
    have hi := hn i (mem_univ i)
    have hs : (b i : ℝ) ^ 2 = 0 := le_antisymm hi (sq_nonneg _)
    exact_mod_cast (eq_zero_of_pow_eq_zero hs)
  simp [hz] at h
  omega

#print axioms finite_gcd_bezout
#print axioms bezout_energy_pos
end LambertDigits.NumberFields.Binary
