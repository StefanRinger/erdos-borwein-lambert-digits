import LambertDigits.NumberFields.Ideals.RootReduction
import Mathlib.RingTheory.Frobenius

/-! # Frobenius fixed roots and roots in the prime field

reduction identifies the fixed roots of an actual
arithmetic Frobenius with the roots over the prime field. No assertion
about the distribution of Frobenius elements is used here.
-/

noncomputable section
open Polynomial
open scoped Classical

namespace LambertDigits.NumberFields.Ideals

section PrimeField

variable {p : ℕ} [Fact p.Prime] (F : Type*) [Field F] [CharP F p]

/-- The canonical prime-field inclusion, viewed as an integer algebra map. -/
def primeFieldInclusion : ZMod p →ₐ[ℤ] F where
  toRingHom := ZMod.castHom dvd_rfl F
  commutes' n := by simp

/-- Roots over the prime field are exactly the roots fixed by the
characteristic-power Frobenius. -/
def primeFieldRootsEquiv (f : ℤ[X]) (hf : f.Monic) :
    f.rootSet (ZMod p) ≃ {x : f.rootSet F // (x : F) ^ p = x} := by
  let φ := primeFieldInclusion (p := p) F
  let ψ : f.rootSet (ZMod p) → {x : f.rootSet F // (x : F) ^ p = x} :=
    fun x => ⟨mapRoot f hf φ x, by
      change (φ (x : ZMod p)) ^ p = φ x
      rw [← map_pow, ZMod.pow_card]⟩
  apply Equiv.ofBijective ψ
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply φ.injective
    exact congrArg (fun z : {x : f.rootSet F // (x : F) ^ p = x} => (z.1 : F)) hxy
  · intro y
    have hy : (y.1 : F) ∈ (ZMod.castHom (m := p) dvd_rfl F).fieldRange := by
      rw [ZMod.fieldRange_castHom_eq_bot]
      exact (Subfield.mem_bot_iff_pow_eq_self F p).mpr y.2
    obtain ⟨x, hx⟩ := hy
    have hxroot : x ∈ f.rootSet (ZMod p) := by
      apply hf.mem_rootSet.mpr
      apply φ.injective
      change φ (aeval x f) = φ 0
      rw [map_zero, ← aeval_algHom_apply φ]
      change aeval ((ZMod.castHom (m := p) dvd_rfl F) x) f = 0
      rw [hx]
      exact hf.mem_rootSet.mp y.1.2
    refine ⟨⟨x, hxroot⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hx

end PrimeField

section Reduction

attribute [local instance] Ideal.Quotient.field

variable {S G : Type*} [CommRing S] [IsDomain S] [Group G]
  [MulSemiringAction G S] [SMulCommClass G ℤ S]
  (Q : Ideal S) [Q.IsMaximal] {p : ℕ} [Fact p.Prime] [CharP (S ⧸ Q) p]

/-- the exact fixed-root/prime-field-root bijection
for an arithmetic Frobenius at a prime with separable reduction.
-/
def frobeniusFixedRootsEquiv (f : ℤ[X]) (hf : f.Monic)
    (hsplit : (f.map (algebraMap ℤ S)).Splits)
    (hsep : (f.map (algebraMap ℤ (S ⧸ Q))).Separable)
    (σ : G) (hσ : IsArithFrobAt ℤ σ Q)
    (hcard : Nat.card (ℤ ⧸ Q.under ℤ) = p) :
    {x : f.rootSet S // σ • x = x} ≃ f.rootSet (ZMod p) := by
  let π := Ideal.Quotient.mkₐ ℤ Q
  let e := rootsReductionEquiv f hf π hsplit hsep
  have hF (x : S) : π (σ • x) = (π x) ^ p := by
    have h := AlgHom.IsArithFrobAt.mk_apply hσ x
    rw [hcard] at h
    exact h
  have he (x : f.rootSet S) : σ • x = x ↔ ((e x : f.rootSet (S ⧸ Q)) : S ⧸ Q) ^ p = e x := by
    constructor
    · intro hx
      change (π (x : S)) ^ p = π x
      rw [← hF]
      exact congrArg (fun z : f.rootSet S => π (z : S)) hx
    · intro hx
      apply e.injective
      apply Subtype.ext
      change π (σ • (x : S)) = π x
      rw [hF]
      exact hx
  exact (e.subtypeEquiv he).trans (primeFieldRootsEquiv (S ⧸ Q) f hf).symm

theorem frobeniusFixedRoots_card (f : ℤ[X]) (hf : f.Monic)
    (hsplit : (f.map (algebraMap ℤ S)).Splits)
    (hsep : (f.map (algebraMap ℤ (S ⧸ Q))).Separable)
    (σ : G) (hσ : IsArithFrobAt ℤ σ Q)
    (hcard : Nat.card (ℤ ⧸ Q.under ℤ) = p) :
    Nat.card {x : f.rootSet S // σ • x = x} = Nat.card (f.rootSet (ZMod p)) :=
  Nat.card_congr (frobeniusFixedRootsEquiv Q f hf hsplit hsep σ hσ hcard)

end Reduction
end LambertDigits.NumberFields.Ideals
