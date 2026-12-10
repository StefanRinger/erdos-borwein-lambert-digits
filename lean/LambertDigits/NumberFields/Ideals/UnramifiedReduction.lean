import Mathlib.RingTheory.Frobenius

/-! # Distinct unramified embeddings have distinct reductions

The source localization is formally
unramified. Equality in the residue field therefore lifts uniquely through
all powers of the maximal ideal; the Krull intersection theorem gives
equality in the local domain and hence in the original domain.
-/

noncomputable section

namespace LambertDigits.NumberFields.Ideals

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [IsDomain B] [IsNoetherianRing B]

/-- Equality after reduction at a prime determines an algebra homomorphism
whose source is unramified at the contracted prime. -/
theorem algHom_eq_of_unramified_reduction
    (f g : A →ₐ[R] B) (Q : Ideal B) [Q.IsPrime]
    [Algebra.IsUnramifiedAt R (Q.comap f)]
    (hfg : ∀ x, Ideal.Quotient.mk Q (f x) = Ideal.Quotient.mk Q (g x)) :
    f = g := by
  have hg : Q.comap f = Q.comap g := by
    ext x
    change f x ∈ Q ↔ g x ∈ Q
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, hfg x]
  let fL := Localization.localAlgHom (Q.comap f) Q f rfl
  let gL := Localization.localAlgHom (Q.comap f) Q g hg
  let M := IsLocalRing.maximalIdeal (Localization.AtPrime Q)
  have hfmap (x : A) :
      fL (algebraMap A (Localization.AtPrime (Q.comap f)) x) =
        algebraMap B (Localization.AtPrime Q) (f x) :=
    Localization.localRingHom_to_map (Q.comap f) Q f.toRingHom rfl x
  have hgmap (x : A) :
      gL (algebraMap A (Localization.AtPrime (Q.comap f)) x) =
        algebraMap B (Localization.AtPrime Q) (g x) :=
    Localization.localRingHom_to_map (Q.comap f) Q g.toRingHom hg x
  have hmod :
      (Ideal.Quotient.mk M).comp fL.toRingHom =
        (Ideal.Quotient.mk M).comp gL.toRingHom := by
    apply IsLocalization.ringHom_ext (Q.comap f).primeCompl
    ext x
    change Ideal.Quotient.mk M (fL (algebraMap A _ x)) =
      Ideal.Quotient.mk M (gL (algebraMap A _ x))
    rw [hfmap, hgmap, Ideal.Quotient.eq, ← map_sub]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Localization.AtPrime Q) Q (f x - g x)).mpr (Ideal.Quotient.eq.mp (hfg x))
  have hlocal : fL = gL := by
    apply Algebra.FormallyUnramified.ext_of_iInf M
      (Ideal.iInf_pow_eq_bot_of_isLocalRing M Ideal.IsPrime.ne_top')
    intro x
    exact RingHom.congr_fun hmod x
  ext x
  apply IsLocalization.injective (Localization.AtPrime Q)
    Q.primeCompl_le_nonZeroDivisors
  have hx := AlgHom.congr_fun hlocal
    (algebraMap A (Localization.AtPrime (Q.comap f)) x)
  rw [hfmap, hgmap] at hx
  exact hx

end LambertDigits.NumberFields.Ideals
