import LambertDigits.NumberFields.Binary.JointFieldCounts

/-! # A genuine positive mismatch class for each contained quadratic character -/
noncomputable section
open LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LambertDigits.NumberFields.Binary

variable (K : Type*) [Field K] [NumberField K]

/-- An embedded actual quadratic character field
gives a literal positive-density prime class on which the original
Dirichlet character disagrees with the original coefficient parity.
-/
theorem containedCharacter_mismatch_subclass (h : HasBinaryValues K)
    (hbad : ¬ (fieldBinaryAction K h).IsParityCharacter)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hquad : χ.IsQuadratic) (hnon : χ ≠ 1)
    (hemb : Nonempty (quadraticCharacterField q χ →ₐ[ℚ] FieldSplittingField K)) :
    ∃ (P : Set ℕ) (κ : ℝ) (S : Finset ℕ),
      0 < κ ∧ LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ ∧
        ∀ p : ℕ, p ∈ P → p ∉ S → p.Prime ∧
          χ (p : ZMod q) ≠ ((-1 : ℝ) ^ (fieldPrimeColor K h p).val : ℂ) := by
  let F := quadraticCharacterField q χ
  let L := FieldSplittingField K
  let φ : F →ₐ[ℚ] L := Classical.choice hemb
  letI : Algebra F L := φ.toRingHom.toAlgebra
  letI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have hF : Module.finrank ℚ F = 2 := quadraticCharacterField_degree q χ hquad hnon
  let ψ := quadraticRestrictionSign F L hF
  have hψ (σ τ : L ≃ₐ[ℚ] L)
      (hc : fixedPointCount (L ≃ₐ[ℚ] L) (F →ₐ[ℚ] L) σ =
        fixedPointCount (L ≃ₐ[ℚ] L) (F →ₐ[ℚ] L) τ) : ψ σ = ψ τ := by
    have hi : ψ σ = 1 ↔ ψ τ = 1 := by
      rw [quadraticRestrictionSign_eq_one_iff_fixedCount,
        quadraticRestrictionSign_eq_one_iff_fixedCount, hc]
    rcases quadraticRestrictionSign_values F L hF σ with hs | hs
    · exact hs.trans (hi.mp hs).symm
    · have ht : ψ τ ≠ 1 := by
        intro he
        have hh := hi.mpr he
        rw [hs] at hh
        norm_num at hh
      exact hs.trans ((quadraticRestrictionSign_values F L hF τ).resolve_left ht).symm
  obtain ⟨f, hf, hfm⟩ := exists_positive_joint_mismatch_class
    (FieldGaloisGroup K) (FieldRoots K) (F →ₐ[ℚ] L) (fieldBinaryAction K h) hbad ψ hψ
  let u := idealRootPrimeCount K
  let v := idealEmbeddingPrimeCount F L
  let P := primeCountClass (jointPrimeCount (FieldRoots K) (F →ₐ[ℚ] L) u v) f
  let S := (localFrobeniusExceptions K ∪ localFrobeniusExceptions F) ∪
    quadraticRestrictionExceptions χ
  refine ⟨P, fixedPointDistribution (FieldGaloisGroup K)
    (JointAction (FieldRoots K) (F →ₐ[ℚ] L)) f, S, hf, ?_, ?_⟩
  · exact jointPrimeCount_mertens L (FieldRoots K) (F →ₐ[ℚ] L) u v
      (localFrobeniusExceptions K) (localFrobeniusExceptions F)
      (idealRootPrimeCount_common_frobenius K)
      (idealEmbeddingPrimeCount_frobenius F L) f
  · intro p hpP hpS
    obtain ⟨hp, hpf⟩ := hpP
    have hK : p ∉ localFrobeniusExceptions K :=
      fun hb => hpS (mem_union_left _ (mem_union_left _ hb))
    have hFc : p ∉ localFrobeniusExceptions F :=
      fun hb => hpS (mem_union_left _ (mem_union_right _ hb))
    have hχc : p ∉ quadraticRestrictionExceptions χ :=
      fun hb => hpS (mem_union_right _ hb)
    let pp : Nat.Primes := ⟨p, hp⟩
    let Q : IdealPrimesAbove L p :=
      idealPrimeEnumeration L p ⟨0, idealPrimeNumber_pos L hp⟩
    let σ := primeFrobenius L hp Q
    have hcu := idealRootPrimeCount_common_frobenius K pp hK Q
    have hcv := idealEmbeddingPrimeCount_frobenius F L pp hFc Q
    have hj : fixedPointValue (FieldGaloisGroup K)
        (JointAction (FieldRoots K) (F →ₐ[ℚ] L)) σ = f := by
      calc
        _ = jointPrimeCount (FieldRoots K) (F →ₐ[ℚ] L) u v pp := by
          apply Fin.ext
          change fixedPointCount (FieldGaloisGroup K)
            (JointAction (FieldRoots K) (F →ₐ[ℚ] L)) σ =
              (u pp).val + (Fintype.card (FieldRoots K) + 1) * (v pp).val
          rw [jointAction_fixedPointCount]
          exact congrArg₂ (fun x y : ℕ => x + (Fintype.card (FieldRoots K) + 1) * y)
            hcu.symm hcv.symm
        _ = f := hpf
    have hm := hfm σ hj
    have hv : idealDivisorCount K p = 2 ^ (fieldBinaryAction K h).exponent σ := by
      have hb := (fieldBinaryAction K h).binary σ
      rw [idealDivisorCount_prime K hp]
      change idealNormCount K p = fixedPointCount (FieldGaloisGroup K) (FieldRoots K) σ at hcu
      omega
    have he : (fieldBinaryAction K h).exponent σ = localExponent K p 1 := by
      change _ = (idealDivisorCount K (p ^ 1)).factorization 2
      rw [pow_one, hv, Nat.factorization_pow_self Nat.prime_two]
    refine ⟨hp, ?_⟩
    rw [← quadraticRestrictionSign_primeFrobenius L χ hquad hnon hp hχc Q]
    have hm' : ψ σ ≠ ((-1 : ℝ) ^ localExponent K p 1 : ℂ) := by
      convert hm using 1
      simp only [BinaryActionData.paritySign, he, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one]
    simpa only [ψ, σ, fieldPrimeColor_val K h hp, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one] using hm'

end LambertDigits.NumberFields.Binary
