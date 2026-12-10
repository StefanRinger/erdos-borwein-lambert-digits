import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # Exact counting in the Kummer--Dedekind correspondence

away from the order index, the prime ideals of
residue degree one correspond bijectively to the roots of the reduced
minimal polynomial. This is a counting statement, not only an existence
criterion.
-/

noncomputable section
open Polynomial NumberField RingOfIntegers
open scoped NumberField Classical

namespace LambertDigits.NumberFields.Ideals

variable {K : Type*} [Field K] [NumberField K]
variable (θ : 𝓞 K) {p : ℕ} [Fact p.Prime]

private theorem linear_factor_mem (x : (minpoly ℤ θ).rootSet (ZMod p)) :
    X - C (x : ZMod p) ∈ RingOfIntegers.monicFactorsMod θ p := by
  have hf : Polynomial.map (Int.castRingHom (ZMod p)) (minpoly ℤ θ) ≠ 0 :=
    Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral)
  rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf]
  refine ⟨Polynomial.irreducible_X_sub_C _, Polynomial.monic_X_sub_C _, ?_⟩
  apply Polynomial.dvd_iff_isRoot.mpr
  simpa only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq] using
    (Polynomial.mem_rootSet'.mp x.2).2

/-- the exact prime-ideal/root bijection outside
the conductor exponent of the chosen order.
-/
def degreeOnePrimesEquivRoots (hindex : ¬ p ∣ RingOfIntegers.exponent θ) :
    {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) // P.1.inertiaDeg ℤ = 1} ≃
      (minpoly ℤ θ).rootSet (ZMod p) := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hindex
  have hdeg (Q : RingOfIntegers.monicFactorsMod θ p) :
      (e.symm Q).1.inertiaDeg ℤ = (Q : (ZMod p)[X]).natDegree :=
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hindex Q.2
  have hf : Polynomial.map (Int.castRingHom (ZMod p)) (minpoly ℤ θ) ≠ 0 :=
    Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral)
  have hlinear (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
      (hP : P.1.inertiaDeg ℤ = 1) :
      (e P : (ZMod p)[X]) = X + C ((e P : (ZMod p)[X]).coeff 0) := by
    have hQ := (e P).2
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf] at hQ
    apply hQ.2.1.eq_X_add_C
    exact (hdeg (e P)).symm.trans (by simpa using hP)
  refine {
    toFun := fun P => ⟨-((e P.1 : (ZMod p)[X]).coeff 0), ?_⟩
    invFun := fun x => ⟨e.symm ⟨X - C (x : ZMod p), linear_factor_mem θ x⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [(minpoly.monic θ.isIntegral).mem_rootSet, Polynomial.aeval_def,
      ← Polynomial.eval_map]
    have hQ := (e P.1).2
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf] at hQ
    apply Polynomial.IsRoot.dvd (p := (e P.1 : (ZMod p)[X])) _ hQ.2.2
    rw [hlinear P.1 P.2]
    simp [Polynomial.IsRoot]
  · exact (hdeg _).trans (Polynomial.natDegree_X_sub_C _)
  · intro P
    apply Subtype.ext
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [hlinear P.1 P.2]
    simp
  · intro x
    apply Subtype.ext
    simp

theorem degreeOnePrimes_card_eq_rootSet (hindex : ¬ p ∣ RingOfIntegers.exponent θ) :
    Nat.card {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) // P.1.inertiaDeg ℤ = 1} =
      Nat.card ((minpoly ℤ θ).rootSet (ZMod p)) :=
  Nat.card_congr (degreeOnePrimesEquivRoots θ hindex)

end LambertDigits.NumberFields.Ideals
