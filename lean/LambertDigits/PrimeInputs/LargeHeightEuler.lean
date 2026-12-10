import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Small moduli: elementary Euler factors and the character modulo 2 -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.PrimeInputs

/-- A prime Euler factor has no zero in Re s>0. -/
theorem prime_eulerFactor_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
  have hn : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  intro h
  have he : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  simpa only [he, norm_one, lt_self_iff_false] using hn

/-- Principal-character L-functions with positive real part are zero-free
wherever ζ is zero-free and the pole is excluded. -/
theorem principal_LFunction_ne_zero {q : ℕ} [NeZero q] {s : ℂ}
    (hs : s ≠ 1) (hsre : 0 < s.re) (hz : riemannZeta s ≠ 0) :
    (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 := by
  rw [← DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs]
  apply mul_ne_zero _ hz
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact prime_eulerFactor_ne_zero (Nat.prime_of_mem_primeFactors hp) hsre

/-- Modulo 2 there is also only the principal character. -/
theorem character_level_two (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  ext z
  fin_cases z
  change χ (1 : ZMod 2) = (1 : DirichletCharacter ℂ 2) (1 : ZMod 2)
  simp only [map_one]

#print axioms prime_eulerFactor_ne_zero
#print axioms principal_LFunction_ne_zero
#print axioms character_level_two

end LambertDigits.PrimeInputs
