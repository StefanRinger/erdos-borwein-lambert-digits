import LambertDigits.NumberFields.Binary.TwistedIdeals.ConeSectors
import Mathlib.NumberTheory.NumberField.Norm

/-! # The genuine norm and its fixed sign on each real cone sector -/
noncomputable section
open Finset NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

/-- The signed real determinant norm on the canonical mixed space. -/
def signedMixedNorm (x : mixedSpace K) : ℝ :=
  (∏ w : {w : InfinitePlace K // IsReal w}, x.1 w) *
    ∏ w : {w : InfinitePlace K // IsComplex w}, ‖x.2 w‖ ^ 2

/-- The literal product of real-coordinate signs of one sector. -/
def coneNormSign (s : ConeSigns K) : ℤ := ∏ w, if s w then (-1 : ℤ) else 1

theorem coneNormSign_sq (s : ConeSigns K) : coneNormSign K s * coneNormSign K s = 1 := by
  rw [← sq, coneNormSign, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro w hw
  cases s w <;> norm_num

/-- One actual infinite-place fibre contributes a real embedding or a conjugate pair. -/
theorem embedding_fiber_product (w : InfinitePlace K) (x : K) :
    (∏ φ ∈ ({φ : K →+* ℂ | mk φ = w} : Finset _), φ x) =
      if hw : IsReal w then ((embedding_of_isReal hw x : ℝ) : ℂ)
      else ((‖w.embedding x‖ : ℝ) : ℂ) ^ 2 := by
  conv_lhs =>
    congr; congr; ext
    rw [← mk_embedding w, mk_eq_iff, ComplexEmbedding.conjugate, star_involutive.eq_iff]
  simp_rw [Finset.filter_or, Finset.filter_eq' _ (embedding w),
    Finset.filter_eq' _ (ComplexEmbedding.conjugate (embedding w)), Finset.mem_univ, ite_true]
  split_ifs with hw
  · rw [ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw), Finset.union_idempotent,
      Finset.prod_singleton, embedding_of_isReal_apply]
  · have hn : embedding w ≠ ComplexEmbedding.conjugate (embedding w) := by
      rwa [Ne, eq_comm, ← ComplexEmbedding.isReal_iff, ← isReal_iff]
    rw [Finset.singleton_union, Finset.prod_pair hn]
    simpa [ComplexEmbedding.conjugate] using Complex.mul_conj' (embedding w x)

/-- The signed mixed-space norm is the actual algebraic norm of every field element. -/
theorem signedMixedNorm_mixedEmbedding (x : K) :
    signedMixedNorm K (mixedEmbedding K x) = (Algebra.norm ℚ x : ℝ) := by
  have he : (Algebra.norm ℚ x : ℂ) = ∏ φ : K →+* ℂ, φ x := by
    change (algebraMap ℚ ℂ) (Algebra.norm ℚ x) = _
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ x]
    exact (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ)
      (fun f => f x) (fun φ => φ x) (fun _ => by simp [RingHom.equivRatAlgHom_apply])).symm
  rw [← Finset.prod_fiberwise Finset.univ mk (fun φ => φ x)] at he
  simp_rw [embedding_fiber_product] at he
  rw [prod_eq_prod_mul_prod] at he
  have hr : (∏ w : {w : InfinitePlace K // IsReal w},
      if hw : IsReal w.1 then ((embedding_of_isReal hw x : ℝ) : ℂ)
      else ((‖w.1.embedding x‖ : ℝ) : ℂ) ^ 2) =
      ∏ w : {w : InfinitePlace K // IsReal w}, ((embedding_of_isReal w.2 x : ℝ) : ℂ) := by
    apply Finset.prod_congr rfl
    intro w hw
    simp only [dif_pos w.2]
  have hc : (∏ w : {w : InfinitePlace K // IsComplex w},
      if hw : IsReal w.1 then ((embedding_of_isReal hw x : ℝ) : ℂ)
      else ((‖w.1.embedding x‖ : ℝ) : ℂ) ^ 2) =
      ∏ w : {w : InfinitePlace K // IsComplex w}, ((‖w.1.embedding x‖ : ℝ) : ℂ) ^ 2 := by
    apply Finset.prod_congr rfl
    intro w hw
    rw [dif_neg (not_isReal_iff_isComplex.mpr w.2)]
  rw [hr, hc] at he
  apply Complex.ofReal_injective
  have hcast : ((signedMixedNorm K (mixedEmbedding K x) : ℝ) : ℂ) =
      (∏ w : {w : InfinitePlace K // IsReal w}, ((embedding_of_isReal w.2 x : ℝ) : ℂ)) *
      ∏ w : {w : InfinitePlace K // IsComplex w}, ((‖w.1.embedding x‖ : ℝ) : ℂ) ^ 2 := by
    simp [signedMixedNorm, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isComplex]
  rw [hcast, ← he]
  simp

/-- The algebraic integer norm agrees with the actual signed mixed-space norm. -/
theorem signedMixedNorm_integer (x : 𝓞 K) :
    signedMixedNorm K (mixedEmbedding K (x : K)) = (Algebra.norm ℤ x : ℝ) := by
  rw [signedMixedNorm_mixedEmbedding, ← Algebra.coe_norm_int x]
  norm_cast

/-- The fixed sign factor converts the signed norm into the actual positive norm
throughout the prescribed real sector. -/
theorem signedMixedNorm_sector (s : ConeSigns K) {x : mixedSpace K}
    (hx : x ∈ coneSignRegion K s) :
    signedMixedNorm K x = (coneNormSign K s : ℝ) * mixedEmbedding.norm x := by
  rw [mixedEmbedding.norm_apply, prod_eq_prod_mul_prod]
  simp only [mult_isReal, pow_one, mult_isComplex]
  have hr : (∏ w : {w : InfinitePlace K // IsReal w}, normAtPlace w.1 x) =
      ∏ w : {w : InfinitePlace K // IsReal w}, ‖x.1 w‖ := by
    apply Finset.prod_congr rfl
    intro w hw
    exact normAtPlace_apply_of_isReal w.2 x
  have hc : (∏ w : {w : InfinitePlace K // IsComplex w}, normAtPlace w.1 x ^ 2) =
      ∏ w : {w : InfinitePlace K // IsComplex w}, ‖x.2 w‖ ^ 2 := by
    apply Finset.prod_congr rfl
    intro w hw
    rw [normAtPlace_apply_of_isComplex w.2]
  rw [hr, hc]
  dsimp [signedMixedNorm, coneNormSign]
  push_cast
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  have hs := hx w
  cases hsw : s w <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  · rw [one_mul, abs_of_nonneg hs.le]
  · rw [abs_of_neg hs]
    ring

end LambertDigits.NumberFields.Binary.TwistedIdeals
