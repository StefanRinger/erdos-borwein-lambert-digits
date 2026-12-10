import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # Degree-one prime ideals and roots of the reduced minimal polynomial

This is the actual Kummer–Dedekind correspondence, with a root represented
by its normalized linear factor. No Galois or quadratic assumption is needed
until the subsequent adapter to complete splitting.
-/

noncomputable section
open Polynomial NumberField RingOfIntegers
open scoped NumberField Classical

namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7), the actual degree-one-prime/root correspondence away
from the conductor exponent.
-/
theorem existsInertiaDegreeOneIffMinpolyRoot
    (K : Type*) [Field K] [NumberField K]
    (θ : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (hindex : ¬ p ∣ RingOfIntegers.exponent θ) :
    (∃ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.1.inertiaDeg ℤ = 1) ↔
    ∃ x : ZMod p, (Polynomial.map (Int.castRingHom (ZMod p))
      (minpoly ℤ θ)).IsRoot x := by
  letI : Fact p.Prime := ⟨hp⟩
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hindex
  have hf : Polynomial.map (Int.castRingHom (ZMod p)) (minpoly ℤ θ) ≠ 0 :=
    Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral)
  constructor
  · rintro ⟨P, hP⟩
    let Q := e P
    have hQ := Q.property
    have hdegree :=
      NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
        hindex hQ
    have hdegreeOne : (Q : (ZMod p)[X]).natDegree = 1 := by
      have hdeg : P.1.inertiaDeg ℤ = (Q : (ZMod p)[X]).natDegree := by
        simpa only [Q, e, Subtype.coe_eta, Equiv.symm_apply_apply] using hdegree
      exact hdeg.symm.trans hP
    rw [Multiset.mem_toFinset,
      Polynomial.mem_normalizedFactors_iff hf] at hQ
    refine ⟨-((Q : (ZMod p)[X]).coeff 0), ?_⟩
    apply Polynomial.IsRoot.dvd (p := (Q : (ZMod p)[X])) _ hQ.2.2
    rw [hQ.2.1.eq_X_add_C hdegreeOne]
    simp [Polynomial.IsRoot]
  · rintro ⟨x, hx⟩
    have hQ : X - C x ∈ RingOfIntegers.monicFactorsMod θ p := by
      rw [Multiset.mem_toFinset,
        Polynomial.mem_normalizedFactors_iff hf]
      exact ⟨Polynomial.irreducible_X_sub_C x, Polynomial.monic_X_sub_C x,
        Polynomial.dvd_iff_isRoot.mpr hx⟩
    refine ⟨e.symm ⟨X - C x, hQ⟩, ?_⟩
    exact (NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hindex hQ).trans (Polynomial.natDegree_X_sub_C x)

end LambertDigits.Partial

#print axioms LambertDigits.Partial.existsInertiaDegreeOneIffMinpolyRoot
