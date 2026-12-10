import LambertDigits.Pisot.Transfer.TargetIntervals
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Growth of actual half-open cube words

The combinatorial core counts all realized sign patterns, including points
on the affine hyperplanes. The sharp dimension is `q`, since a relation
among the normals excludes a concrete binary pattern. The existing
Sauer--Shelah theorem is then applied.
-/

noncomputable section

open Finset LambertDigits.Pisot.Geometry
open scoped Classical

namespace LambertDigits.Pisot.Transfer

section AffineSigns

variable {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The equality convention is the same everywhere: zero belongs to
the nonnegative side. -/
def affineNonnegPattern (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ)
    (b : ι → ℝ) (x : Fin q → ℝ) : Finset ι :=
  univ.filter (fun i => 0 ≤ L i x + b i)

def affineNonnegPatterns (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ)
    (b : ι → ℝ) (D : Set (Fin q → ℝ)) : Finset (Finset ι) :=
  univ.filter (fun t => ∃ x ∈ D, affineNonnegPattern L b x = t)

@[simp] theorem mem_affineNonnegPattern
    (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (x : Fin q → ℝ) (i : ι) :
    i ∈ affineNonnegPattern L b x ↔ 0 ≤ L i x + b i := by
  simp [affineNonnegPattern]

@[simp] theorem mem_affineNonnegPatterns
    (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (D : Set (Fin q → ℝ)) (t : Finset ι) :
    t ∈ affineNonnegPatterns L b D ↔
      ∃ x ∈ D, affineNonnegPattern L b x = t := by
  simp [affineNonnegPatterns]

/-- A relation among the normals with a positive coefficient excludes
at least one pattern. The affine constant determines which pattern is
excluded, thereby also covering zeros. -/
theorem affine_relation_excludes_sign
    (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (b c : ι → ℝ)
    (hc : ∑ i, c i • L i = 0) (hcpos : ∃ i, 0 < c i) :
    ¬ (∀ t : Finset ι, ∃ x : Fin q → ℝ,
      ∀ i, (0 ≤ L i x + b i) ↔ i ∈ t) := by
  intro hall
  have hzero (x : Fin q → ℝ) : ∑ i, c i * L i x = 0 := by
    have hh := congrArg (fun f : (Fin q → ℝ) →ₗ[ℝ] ℝ => f x) hc
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] using hh
  have hconstant (x : Fin q → ℝ) :
      ∑ i, c i * (L i x + b i) = ∑ i, c i * b i := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, hzero, zero_add]
  by_cases hC : 0 ≤ ∑ i, c i * b i
  · let t : Finset ι := univ.filter (fun i => c i ≤ 0)
    obtain ⟨x, hx⟩ := hall t
    have hsign (i : ι) : (0 ≤ L i x + b i) ↔ c i ≤ 0 := by
      simpa [t] using hx i
    have hterm (i : ι) : c i * (L i x + b i) ≤ 0 := by
      by_cases hi : c i ≤ 0
      · exact mul_nonpos_of_nonpos_of_nonneg hi ((hsign i).mpr hi)
      · have hv : L i x + b i < 0 := lt_of_not_ge (fun hh => hi ((hsign i).mp hh))
        exact (mul_neg_of_pos_of_neg (lt_of_not_ge hi) hv).le
    obtain ⟨i₀, hi₀⟩ := hcpos
    have hv₀ : L i₀ x + b i₀ < 0 :=
      lt_of_not_ge (fun hh => (not_le.mpr hi₀) ((hsign i₀).mp hh))
    have hstrict : (∑ i, c i * (L i x + b i)) < ∑ _i : ι, (0 : ℝ) :=
      Finset.sum_lt_sum (fun i _ => hterm i)
        ⟨i₀, mem_univ _, mul_neg_of_pos_of_neg hi₀ hv₀⟩
    rw [Finset.sum_const_zero, hconstant] at hstrict
    exact (not_lt_of_ge hC) hstrict
  · let t : Finset ι := univ.filter (fun i => 0 ≤ c i)
    obtain ⟨x, hx⟩ := hall t
    have hsign (i : ι) : (0 ≤ L i x + b i) ↔ 0 ≤ c i := by
      simpa [t] using hx i
    have hterm (i : ι) : 0 ≤ c i * (L i x + b i) := by
      by_cases hi : 0 ≤ c i
      · exact mul_nonneg hi ((hsign i).mpr hi)
      · have hv : L i x + b i < 0 := lt_of_not_ge (fun hh => hi ((hsign i).mp hh))
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt (lt_of_not_ge hi)) hv.le
    have hs : 0 ≤ ∑ i, c i * (L i x + b i) := Finset.sum_nonneg (fun i _ => hterm i)
    rw [hconstant] at hs
    exact hC hs

theorem linearIndependent_of_all_affine_sign_patterns
    (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (hall : ∀ t : Finset ι, ∃ x : Fin q → ℝ,
      ∀ i, (0 ≤ L i x + b i) ↔ i ∈ t) :
    LinearIndependent ℝ L := by
  by_contra h
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  rcases lt_or_gt_of_ne hi with hi | hi
  · have hcneg : ∑ i, (-c i) • L i = 0 := by
      have hh := congrArg (fun f : (Fin q → ℝ) →ₗ[ℝ] ℝ => (-1 : ℝ) • f) hc
      simpa only [Finset.smul_sum, smul_smul, neg_one_mul, smul_zero] using hh
    exact affine_relation_excludes_sign L b (fun i => -c i) hcneg
      ⟨i, neg_pos.mpr hi⟩ hall
  · exact affine_relation_excludes_sign L b c hc ⟨i, hi⟩ hall

/-- Shattering of a set of indices forces independence of precisely
those normal vectors, not of the augmented affine vectors. -/
theorem affineNonnegPatterns_shatters_linearIndependent
    (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (D : Set (Fin q → ℝ)) (s : Finset ι)
    (hs : (affineNonnegPatterns L b D).Shatters s) :
    LinearIndependent ℝ (fun i : s => L i.val) := by
  apply linearIndependent_of_all_affine_sign_patterns
    (fun i : s => L i.val) (fun i : s => b i.val)
  intro t
  let t' : Finset ι := t.image Subtype.val
  have ht' : t' ⊆ s := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact j.property
  obtain ⟨u, hu, hsu⟩ := hs ht'
  obtain ⟨x, _hxD, hxu⟩ := (mem_affineNonnegPatterns L b D u).mp hu
  refine ⟨x, ?_⟩
  intro i
  have himage : i.val ∈ t' ↔ i ∈ t := by
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := mem_image.mp hi
      have heq : j = i := Subtype.ext hji
      simpa only [heq] using hj
    · intro hi
      exact mem_image.mpr ⟨i, hi, rfl⟩
  have hiu : i.val ∈ u ↔ i.val ∈ t' := by
    have hh : i.val ∈ s ∩ u ↔ i.val ∈ t' := by rw [hsu]
    simpa only [mem_inter, i.property, true_and] using hh
  rw [← mem_affineNonnegPattern L b x i.val, hxu, hiu, himage]

theorem affineNonnegPatterns_shatters_card_le
    (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (D : Set (Fin q → ℝ)) (s : Finset ι)
    (hs : (affineNonnegPatterns L b D).Shatters s) : s.card ≤ q := by
  have hh := (affineNonnegPatterns_shatters_linearIndependent L b D s hs).fintype_card_le_finrank
  simpa only [Fintype.card_coe, Subspace.dual_finrank_eq, Module.finrank_pi,
    Fintype.card_fin] using hh

theorem affineNonnegPatterns_vcDim_le
    (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (D : Set (Fin q → ℝ)) : (affineNonnegPatterns L b D).vcDim ≤ q := by
  apply Finset.sup_le
  intro s hs
  exact affineNonnegPatterns_shatters_card_le L b D s (mem_shatterer.mp hs)

/-- Sauer--Shelah with the true ambient dimension. -/
theorem affineNonnegPatterns_card_le_binomial
    (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (D : Set (Fin q → ℝ)) :
    (affineNonnegPatterns L b D).card ≤
      ∑ k ∈ Finset.Iic q, (Fintype.card ι).choose k := by
  calc
    _ ≤ (affineNonnegPatterns L b D).shatterer.card := card_le_card_shatterer _
    _ ≤ ∑ k ∈ Finset.Iic (affineNonnegPatterns L b D).vcDim,
        (Fintype.card ι).choose k := card_shatterer_le_sum_vcDim
    _ ≤ _ := Finset.sum_le_sum_of_subset
      (Finset.Iic_subset_Iic.mpr (affineNonnegPatterns_vcDim_le L b D))

theorem affineNonnegPatterns_card_le_polynomial
    (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (D : Set (Fin q → ℝ)) :
    (affineNonnegPatterns L b D).card ≤
      (q + 1) * (Fintype.card ι + 1) ^ q := by
  apply (affineNonnegPatterns_card_le_binomial L b D).trans
  calc
    (∑ k ∈ Finset.Iic q, (Fintype.card ι).choose k) ≤
        ∑ _k ∈ Finset.Iic q, (Fintype.card ι + 1) ^ q := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ ≤ (Fintype.card ι) ^ k := Nat.choose_le_pow _ _
        _ ≤ (Fintype.card ι + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ (Fintype.card ι)) k
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (Finset.mem_Iic.mp hk)
    _ = _ := by simp

end AffineSigns

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.affineNonnegPatterns_card_le_polynomial
