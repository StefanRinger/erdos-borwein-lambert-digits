import LambertDigits.Thin.CRTCounting
import Mathlib.Data.ZMod.QuotientRing

/-! # Finite prime-power coordinates

The finite CRT identities used by `thm:pisot-large-divisors`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- A component of the finite prime-power CRT equivalence is reduction. -/
theorem equivPi_apply_eq_castHom
    (Q : ℕ) [NeZero Q] (z : ZMod Q) (p : Q.primeFactors) :
    ZMod.equivPi Q (NeZero.ne Q) z p =
      ZMod.castHom (Nat.ordProj_dvd Q (p : ℕ))
        (ZMod ((p : ℕ) ^ Q.factorization p)) z := by
  exact RingHom.congr_fun
    (Subsingleton.elim
      ((Pi.evalRingHom
        (fun q : Q.primeFactors => ZMod ((q : ℕ) ^ Q.factorization q)) p).comp
        (ZMod.equivPi Q (NeZero.ne Q)).toRingHom)
      (ZMod.castHom (Nat.ordProj_dvd Q (p : ℕ))
        (ZMod ((p : ℕ) ^ Q.factorization p)))) z

/-- Prescribing all full prime-power components gives a finite residue. -/
theorem exists_residue_with_primePower_components
    (Q : ℕ) [NeZero Q]
    (f : ∀ p : Q.primeFactors, ZMod ((p : ℕ) ^ Q.factorization p)) :
    ∃ C : ZMod Q, ∀ p : Q.primeFactors,
      ZMod.castHom (Nat.ordProj_dvd Q (p : ℕ))
        (ZMod ((p : ℕ) ^ Q.factorization p)) C = f p := by
  refine ⟨(ZMod.equivPi Q (NeZero.ne Q)).symm f, ?_⟩
  intro p
  rw [← equivPi_apply_eq_castHom]
  exact congrFun ((ZMod.equivPi Q (NeZero.ne Q)).apply_symm_apply f) p

/-- Full prime-power reductions determine a residue uniquely. -/
theorem eq_of_primePower_castHom_eq
    {Q : ℕ} [NeZero Q] {x y : ZMod Q}
    (h : ∀ p : Q.primeFactors,
      ZMod.castHom (Nat.ordProj_dvd Q (p : ℕ))
        (ZMod ((p : ℕ) ^ Q.factorization p)) x =
      ZMod.castHom (Nat.ordProj_dvd Q (p : ℕ))
        (ZMod ((p : ℕ) ^ Q.factorization p)) y) : x = y := by
  apply (ZMod.equivPi Q (NeZero.ne Q)).injective
  funext p
  simpa only [equivPi_apply_eq_castHom] using h p

#print axioms equivPi_apply_eq_castHom
#print axioms exists_residue_with_primePower_components
#print axioms eq_of_primePower_castHom_eq

end LambertDigits.Divisors
