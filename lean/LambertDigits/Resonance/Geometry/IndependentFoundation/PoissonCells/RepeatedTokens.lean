import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.SafeCell
import Mathlib.Data.Fintype.Pi

/-!
# Forgetting repeated rank tokens does not change the Poisson law

Equal position values may be assigned different rank tokens. Every
unlabelled position assignment has the same number of token permutations:
an explicit transport bijection proves this, without needing to compute
the common multiplicity as a product of factorials. The common positive
factor cancels from every normalized event mass.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

open Finset

noncomputable section

variable {α β : Type*}

def assignmentProfile (q : α → β) (σ : Equiv.Perm α) : α → β :=
  fun u => q (σ.symm u)

def transportLabels (σ τ ρ : Equiv.Perm α) : Equiv.Perm α :=
  ρ.trans (σ.symm.trans τ)

lemma transportLabels_inverse (σ τ ρ : Equiv.Perm α) :
    transportLabels τ σ (transportLabels σ τ ρ) = ρ := by
  ext u
  simp [transportLabels]

lemma transportLabels_injective (σ τ : Equiv.Perm α) :
    Function.Injective (transportLabels σ τ) :=
  Function.LeftInverse.injective (transportLabels_inverse σ τ)

/-- A permutation carrying one prescribed profile to another is an explicit bijection
on the complete token fibers. -/
lemma transportLabels_profile (q : α → β) (σ τ ρ : Equiv.Perm α)
    (hρ : assignmentProfile q ρ = assignmentProfile q σ) :
    assignmentProfile q (transportLabels σ τ ρ) = assignmentProfile q τ := by
  funext u
  have h := congrFun hρ (σ (τ.symm u))
  simpa [assignmentProfile, transportLabels] using h

variable [Fintype α] [DecidableEq α] [DecidableEq β]

def profileFiber (q : α → β) (y : α → β) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun σ => assignmentProfile q σ = y

def profileImage (q : α → β) : Finset (α → β) :=
  Finset.univ.image (assignmentProfile q)

/-- The finite profile orbit is exactly the set of assignments with the same value counts,
so it is the literal fixed-multiset fiber, including repeated values. -/
theorem mem_profileImage_iff_counts (q y : α → β) :
    y ∈ profileImage q ↔ ∀ b,
      (Finset.univ.filter fun u => y u = b).card =
        (Finset.univ.filter fun u => q u = b).card := by
  constructor
  · intro hy b
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.card_bij (fun u _ => σ.symm u)
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u hu v hv heq
      exact σ.symm.injective heq
    · intro u hu
      refine ⟨σ u, ?_, σ.symm_apply_apply u⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change q (σ.symm (σ u)) = b
      rw [Equiv.symm_apply_apply]
      exact (Finset.mem_filter.mp hu).2
  · intro hcounts
    let e : ∀ b, {u // q u = b} ≃ {u // y u = b} := fun b =>
      Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using (hcounts b).symm)
    let σ : Equiv.Perm α := Equiv.ofFiberEquiv e
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
    funext u
    change q (σ.symm u) = y u
    have h := Equiv.ofFiberEquiv_map e (σ.symm u)
    simpa only [show Equiv.ofFiberEquiv e = σ from rfl,
      Equiv.apply_symm_apply] using h.symm

lemma card_profileFiber_eq (q : α → β) (σ τ : Equiv.Perm α) :
    (profileFiber q (assignmentProfile q σ)).card =
      (profileFiber q (assignmentProfile q τ)).card := by
  apply Finset.card_bij (fun ρ _ => transportLabels σ τ ρ)
  · intro ρ hρ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      transportLabels_profile q σ τ ρ (Finset.mem_filter.mp hρ).2⟩
  · intro ρ hρ ρ' hρ' heq
    exact transportLabels_injective σ τ heq
  · intro ρ hρ
    refine ⟨transportLabels τ σ ρ, ?_, transportLabels_inverse τ σ ρ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      transportLabels_profile q τ σ ρ (Finset.mem_filter.mp hρ).2⟩

def tokenMultiplicity (q : α → β) : ℕ :=
  (profileFiber q (assignmentProfile q (Equiv.refl α))).card

lemma tokenMultiplicity_pos (q : α → β) : 0 < tokenMultiplicity q := by
  apply Finset.card_pos.mpr
  exact ⟨Equiv.refl α, by simp [profileFiber]⟩

lemma card_profileFiber_of_mem (q : α → β) {y : α → β} (hy : y ∈ profileImage q) :
    (profileFiber q y).card = tokenMultiplicity q := by
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hy
  exact card_profileFiber_eq q σ (Equiv.refl α)

/-- Token multiplicity is the same positive factor for every function of the physical profile. -/
theorem sum_profile_weights (q : α → β) (v : (α → β) → ℝ) :
    (∑ σ : Equiv.Perm α, v (assignmentProfile q σ)) =
      (tokenMultiplicity q : ℝ) * ∑ y ∈ profileImage q, v y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := profileImage q)
    (g := assignmentProfile q) (fun σ hσ => Finset.mem_image_of_mem _ hσ)
    (fun σ => v (assignmentProfile q σ))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have heq : (∑ σ ∈ Finset.univ with assignmentProfile q σ = y,
      v (assignmentProfile q σ)) = ∑ σ ∈ profileFiber q y, v y := by
    exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
  rw [heq, Finset.sum_const, nsmul_eq_mul, card_profileFiber_of_mem q hy]

/-- Exact normalized event law after forgetting the artificial labels of equal tokens. -/
theorem normalized_profile_event (q : α → β) (v : (α → β) → ℝ)
    (P : (α → β) → Prop) [DecidablePred P] :
    (∑ σ : Equiv.Perm α, if P (assignmentProfile q σ) then v (assignmentProfile q σ) else 0) /
        (∑ σ : Equiv.Perm α, v (assignmentProfile q σ)) =
      (∑ y ∈ profileImage q, if P y then v y else 0) /
        (∑ y ∈ profileImage q, v y) := by
  rw [sum_profile_weights q (fun y => if P y then v y else 0), sum_profile_weights q v]
  have hm : (tokenMultiplicity q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (tokenMultiplicity_pos q))
  exact mul_div_mul_left _ _ hm

def physicalPoissonWeight (μ : ℝ) (A : α → ℤ) (y : α → ℤ) : ℝ :=
  ∏ u : α, poissonWeight μ (A u - y u).toNat

omit [DecidableEq α] in
lemma physicalPoissonWeight_profile (μ : ℝ) (A q : α → ℤ) (σ : Equiv.Perm α) :
    physicalPoissonWeight μ A (assignmentProfile q σ) =
      poissonAssignmentWeight μ (safeExponents A q) σ := rfl

/-- The rank-tokenized model has exactly the product-Poisson law on physical assignments,
conditioned on the fixed position multiset. -/
theorem normalized_poisson_profile_event (μ : ℝ) (A q : α → ℤ)
    (P : (α → ℤ) → Prop) [DecidablePred P] :
    (∑ σ : Equiv.Perm α, if P (assignmentProfile q σ)
        then poissonAssignmentWeight μ (safeExponents A q) σ else 0) /
      (∑ σ : Equiv.Perm α, poissonAssignmentWeight μ (safeExponents A q) σ) =
    (∑ y ∈ profileImage q, if P y then physicalPoissonWeight μ A y else 0) /
      (∑ y ∈ profileImage q, physicalPoissonWeight μ A y) := by
  exact normalized_profile_event q (physicalPoissonWeight μ A) P

end

end LambertDigits.Digits.Foundation.PoissonCells
