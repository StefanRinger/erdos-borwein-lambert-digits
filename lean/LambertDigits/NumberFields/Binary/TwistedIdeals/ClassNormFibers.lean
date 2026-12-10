import LambertDigits.NumberFields.Binary.TwistedIdeals.SectorAssembly
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! # Exact class and principal norm fibres for the weighted cone count -/
noncomputable section
open Set Finset NumberField NumberField.mixedEmbedding Module Submodule
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical nonZeroDivisors
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]
variable (J : (Ideal (𝓞 K))⁰)

/-- The actual integer norm magnitude of one ideal-coordinate vector. -/
def idealIntegerNorm (x : Fin (finrank ℚ K) → ℤ) : ℕ :=
  (Algebra.norm ℤ (idealIntegerMap K J x)).natAbs

/-- The actual principal norm is divisible by the chosen ideal norm. -/
theorem idealIntegerNorm_dvd (x : Fin (finrank ℚ K) → ℤ) :
    Ideal.absNorm (J : Ideal (𝓞 K)) ∣ idealIntegerNorm K J x := by
  rw [idealIntegerNorm, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (idealIntegerCoordinates K J x).2)

/-- The actual ideal-norm quotient attached to a coordinate vector. -/
def idealQuotientNorm (x : Fin (finrank ℚ K) → ℤ) : ℕ :=
  idealIntegerNorm K J x / Ideal.absNorm (J : Ideal (𝓞 K))

theorem idealIntegerNorm_eq_mul_quotient (x : Fin (finrank ℚ K) → ℤ) :
    idealIntegerNorm K J x = Ideal.absNorm (J : Ideal (𝓞 K)) * idealQuotientNorm K J x :=
  (Nat.mul_div_cancel' (idealIntegerNorm_dvd K J x)).symm

/-- The genuine norm fibre in the inverse class of the chosen ideal. -/
abbrev InverseClassNormFiber (n : ℕ) :=
  {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ ∧
    Ideal.absNorm (I : Ideal (𝓞 K)) = n}

/-- The literal multiplication-by-J bijection on each actual norm fibre. -/
def inverseClassNormFiberEquivPrincipal (n : ℕ) :
    InverseClassNormFiber K J n ≃
      {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
        Ideal.absNorm (I : Ideal (𝓞 K)) = Ideal.absNorm (J : Ideal (𝓞 K)) * n} := by
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine ((Equiv.dvd J).subtypeEquiv fun I => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ => J ∣ I) _)
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp only [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, map_mul,
    Nat.mul_left_cancel_iff (Ideal.absNorm_pos_of_nonZeroDivisors J)]
  constructor
  · intro h
    exact ⟨by rw [h.1, mul_inv_cancel], h.2⟩
  · intro h
    exact ⟨(eq_inv_iff_mul_eq_one).mpr (by simpa [mul_comm] using h.1), h.2⟩

/-- The actual count of ideals in one inverse class and one norm fibre. -/
def inverseClassNormCount (n : ℕ) : ℕ := Nat.card (InverseClassNormFiber K J n)

/-- A cone point maps to its genuine algebraic integer in the idealSet fibre. -/
def conePointNormMap (R : ℝ) (hR : 0 < R) (n : ℕ) :
    {x : Fin (finrank ℚ K) → ℤ // x ∈ idealConePoints K J R ∧ idealQuotientNorm K J x = n} →
      {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) =
        (Ideal.absNorm (J : Ideal (𝓞 K)) * n : ℕ)} := by
  intro x
  have hx := (mem_idealConePoints_iff K J hR x.1).mp x.2.1
  refine ⟨⟨mixedEmbedding K (idealIntegerMap K J x.1 : K), ?_⟩, ?_⟩
  · exact mem_idealSet.mpr ⟨hx.1, idealIntegerMap K J x.1,
      (idealIntegerCoordinates K J x.1).2, rfl⟩
  · rw [mixed_norm_integer]
    exact_mod_cast (idealIntegerNorm_eq_mul_quotient K J x.1).trans (congr_arg _ x.2.2)

/-- The norm-fibre map is injective because the actual integer coordinates are. -/
theorem conePointNormMap_injective (R : ℝ) (hR : 0 < R) (n : ℕ) :
    Function.Injective (conePointNormMap K J R hR n) := by
  intro x y he
  apply Subtype.ext
  apply (idealIntegerCoordinates K J).injective
  apply Subtype.ext
  apply RingOfIntegers.ext
  apply (mixedEmbedding K).injective
  exact congr_arg (fun a => (a.1 : mixedSpace K)) he

/-- Every genuine idealSet norm fibre has actual lattice coordinates at the same cutoff. -/
theorem conePointNormMap_surjective (R : ℝ) (hR : 0 < R) (n : ℕ)
    (hn : (Ideal.absNorm (J : Ideal (𝓞 K)) * n : ℝ) ≤ R ^ finrank ℚ K) :
    Function.Surjective (conePointNormMap K J R hR n) := by
  intro a
  obtain ⟨hc, α, hα, he⟩ := mem_idealSet.mp a.1.2
  let x := (idealIntegerCoordinates K J).symm ⟨α, hα⟩
  have hx : idealIntegerMap K J x = α := by
    change ((idealIntegerCoordinates K J) x).1 = α
    simp [x]
  have hnorm : idealIntegerNorm K J x = Ideal.absNorm (J : Ideal (𝓞 K)) * n := by
    apply Nat.cast_injective (R := ℝ)
    rw [idealIntegerNorm, ← mixed_norm_integer, hx, he]
    exact a.2
  have hmem : x ∈ idealConePoints K J R := by
    rw [mem_idealConePoints_iff K J hR, hx, he]
    exact ⟨hc, by rw [← mixed_norm_integer, he, a.2]; exact_mod_cast hn⟩
  have hq : idealQuotientNorm K J x = n := by
    rw [idealQuotientNorm, hnorm, Nat.mul_div_right]
    exact Ideal.absNorm_pos_of_nonZeroDivisors J
  refine ⟨⟨x, hmem, hq⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change mixedEmbedding K (idealIntegerMap K J x : K) = a.1.1
  rw [hx, he]

/-- The exact true weighted fibre cardinality, including the torsion multiplicity. -/
theorem conePointNorm_card (R : ℝ) (hR : 0 < R) (n : ℕ)
    (hn : (Ideal.absNorm (J : Ideal (𝓞 K)) * n : ℝ) ≤ R ^ finrank ℚ K) :
    Nat.card {x : Fin (finrank ℚ K) → ℤ // x ∈ idealConePoints K J R ∧ idealQuotientNorm K J x = n} =
      inverseClassNormCount K J n * NumberField.Units.torsionOrder K := by
  rw [inverseClassNormCount, NumberField.Units.torsionOrder, ← Nat.card_prod]
  apply Nat.card_congr
  exact (Equiv.ofBijective (conePointNormMap K J R hR n)
    ⟨conePointNormMap_injective K J R hR n, conePointNormMap_surjective K J R hR n hn⟩).trans
    ((idealSetEquivNorm K J (Ideal.absNorm (J : Ideal (𝓞 K)) * n)).trans
      ((inverseClassNormFiberEquivPrincipal K J n).symm.prodCongr (Equiv.refl _)))

end LambertDigits.NumberFields.Binary.TwistedIdeals
