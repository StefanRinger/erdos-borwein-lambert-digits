import LambertDigits.NumberFields.Ideals.GaloisValues
import LambertDigits.NumberFields.Ideals.LocalFrobenius
import LambertDigits.Applications.Classical.IdealsMStar

/-! # Fixed embeddings, complete splitting, and genuine common Frobenius

The cardinality of all embeddings is the actual field degree. For a
normal subfield, fixing one embedding is equivalent to fixing the whole
subfield pointwise. This supplies the arithmetic split-prime interface
used for quadratic character fields and their composita.
-/

noncomputable section
open Polynomial LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LambertDigits.NumberFields.Binary

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [IsGalois ℚ L]

/-- All embeddings into a normal ambient field have the field degree
as their exact finite cardinality. -/
theorem embeddings_card_eq_degree : Nat.card (K →ₐ[ℚ] L) = Module.finrank ℚ K := by
  let pb := fieldPowerBasis K
  let ι := IsScalarTower.toAlgHom ℚ K L
  have hs : ((minpoly ℚ pb.gen).map (algebraMap ℚ L)).Splits := by
    have h := Normal.splits' (F := ℚ) (ι pb.gen)
    rwa [minpoly.algHom_eq ι ι.injective] at h
  calc
    _ = Nat.card ((minpoly ℚ pb.gen).rootSet L) :=
      Nat.card_congr (embeddingsEquivRoots K L pb)
    _ = (minpoly ℚ pb.gen).natDegree := by
      rw [Nat.card_eq_fintype_card]
      exact Polynomial.card_rootSet_eq_natDegree
        (Algebra.IsSeparable.isSeparable ℚ pb.gen) hs
    _ = Module.finrank ℚ K := pb.natDegree_minpoly.trans pb.finrank.symm

variable [IsGalois ℚ K]

/-- A normal subfield has a fixed embedding exactly when the ambient
automorphism fixes its actual inclusion pointwise. -/
theorem fixedEmbeddings_pos_iff (σ : L ≃ₐ[ℚ] L) :
    0 < Nat.card (MulAction.fixedBy (K →ₐ[ℚ] L) σ) ↔
      ∀ x : K, σ (algebraMap K L x) = algebraMap K L x := by
  let ι := IsScalarTower.toAlgHom ℚ K L
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := (Nat.card_pos_iff.mp h).1
    have hi := normal_fixed_embedding_all K L σ φ ι hφ
    exact fun x => DFunLike.congr_fun hi x
  · intro h
    have hi : σ • ι = ι := by ext x; exact h x
    exact Nat.card_pos_iff.mpr ⟨⟨⟨ι, hi⟩⟩, inferInstance⟩

/-- A positive fixed embedding count of a normal subfield equals its
full degree. -/
theorem fixedEmbeddings_eq_degree_of_pos (σ : L ≃ₐ[ℚ] L)
    (h : 0 < Nat.card (MulAction.fixedBy (K →ₐ[ℚ] L) σ)) :
    Nat.card (MulAction.fixedBy (K →ₐ[ℚ] L) σ) = Module.finrank ℚ K := by
  obtain ⟨φ, hφ⟩ := (Nat.card_pos_iff.mp h).1
  have hall (ψ : K →ₐ[ℚ] L) : σ • ψ = ψ := normal_fixed_embedding_all K L σ φ ψ hφ
  let e : MulAction.fixedBy (K →ₐ[ℚ] L) σ ≃ (K →ₐ[ℚ] L) :=
    { toFun := Subtype.val
      invFun := fun ψ => ⟨ψ, hall ψ⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (embeddings_card_eq_degree K L)

theorem fixedEmbeddings_eq_degree_iff (σ : L ≃ₐ[ℚ] L) :
    Nat.card (MulAction.fixedBy (K →ₐ[ℚ] L) σ) = Module.finrank ℚ K ↔
      ∀ x : K, σ (algebraMap K L x) = algebraMap K L x := by
  constructor
  · intro h
    apply (fixedEmbeddings_pos_iff K L σ).mp
    rw [h]
    exact Module.finrank_pos
  · intro h
    exact fixedEmbeddings_eq_degree_of_pos K L σ ((fixedEmbeddings_pos_iff K L σ).mpr h)

end LambertDigits.NumberFields.Binary

namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Away from ramification, the full degree-one prime count is exactly
complete splitting in a Galois number field. -/
theorem idealNormCount_eq_degree_iff_split {p : ℕ} (hp : p.Prime)
    (hu : p ∉ idealRamifiedPrimes K) :
    idealNormCount K p = Module.finrank ℚ K ↔ p ∈ idealCompletelySplitPrimes K := by
  have h := idealDivisorCount_prime_dichotomy_of_normEquivalences K
    (actualIdealPrimeNormEquivalences K) hp hu
  rw [idealDivisorCount_prime K hp] at h
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hs : p ∈ idealCompletelySplitPrimes K <;> simp only [hs, ite_true, ite_false] at h
  · exact ⟨fun _ => hs, fun _ => by omega⟩
  · exact ⟨fun he => by omega, fun he => (hs he).elim⟩

variable (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsScalarTower ℚ K L] [IsGalois ℚ L]

/-- Complete splitting is counted by the same actual Frobenius in
every normal subfield of a common ambient Galois field. -/
theorem primeFrobenius_fixes_iff_split {p : ℕ} (hp : p.Prime)
    (hu : p ∉ idealRamifiedPrimes K) (hgood : p ∉ localFrobeniusExceptions K)
    (Q : IdealPrimesAbove L p) :
    (∀ x : K, primeFrobenius L hp Q (algebraMap K L x) = algebraMap K L x) ↔
      p ∈ idealCompletelySplitPrimes K := by
  have hc : idealNormCount K p =
      Nat.card (MulAction.fixedBy (K →ₐ[ℚ] L) (primeFrobenius L hp Q)) :=
    idealNormCount_prime_eq_fixedEmbeddings_primeFrobenius K L hp hgood Q
  rw [← fixedEmbeddings_eq_degree_iff K L, ← hc,
    idealNormCount_eq_degree_iff_split K hp hu]

#print axioms embeddings_card_eq_degree
#print axioms fixedEmbeddings_eq_degree_iff
#print axioms idealNormCount_eq_degree_iff_split
#print axioms primeFrobenius_fixes_iff_split
end LambertDigits.NumberFields.Binary
