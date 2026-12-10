import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.FinitePermutation
import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.RepeatedTokens
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Filter

/-!
# The exact quotient by repeated position tokens

The token permutation model is a constant-multiplicity cover of the actual
assignments of an unordered position multiset. Its multiplicity is proved
by explicit fiber bijections; it is not an extra probabilistic assumption.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

open Finset
open scoped Classical
noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

def permutedValue (q : α → β) (σ : Equiv.Perm α) : α → β :=
  fun u => q (σ.symm u)

def orbitAssignments (q : α → β) : Finset (α → β) :=
  univ.image (permutedValue q)

def tokenFiber (q : α → β) (v : α → β) : Finset (Equiv.Perm α) :=
  univ.filter fun σ => permutedValue q σ = v

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
def tokenShift (σ₀ σ₁ σ : Equiv.Perm α) : Equiv.Perm α :=
  σ.trans (σ₀.symm.trans σ₁)

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
@[simp] lemma tokenShift_inverse (σ₀ σ₁ σ : Equiv.Perm α) :
    tokenShift σ₁ σ₀ (tokenShift σ₀ σ₁ σ) = σ := by
  ext u
  simp [tokenShift]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
lemma tokenShift_injective (σ₀ σ₁ : Equiv.Perm α) :
    Function.Injective (tokenShift σ₀ σ₁) :=
  Function.LeftInverse.injective (tokenShift_inverse σ₀ σ₁)

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
lemma permutedValue_tokenShift (q : α → β) (σ₀ σ₁ σ : Equiv.Perm α)
    (h : permutedValue q σ = permutedValue q σ₀) :
    permutedValue q (tokenShift σ₀ σ₁ σ) = permutedValue q σ₁ := by
  funext u
  have hh := congrFun h (σ₀ (σ₁.symm u))
  simpa [permutedValue, tokenShift] using hh

lemma tokenFiber_card_eq (q : α → β) (σ₀ σ₁ : Equiv.Perm α) :
    (tokenFiber q (permutedValue q σ₀)).card =
      (tokenFiber q (permutedValue q σ₁)).card := by
  apply Finset.card_bij (fun σ _ => tokenShift σ₀ σ₁ σ)
  · intro σ hσ
    simpa only [tokenFiber, mem_filter, mem_univ, true_and] using
      permutedValue_tokenShift q σ₀ σ₁ σ (by simpa [tokenFiber] using hσ)
  · intro σ hσ τ hτ h
    exact tokenShift_injective σ₀ σ₁ h
  · intro σ hσ
    refine ⟨tokenShift σ₁ σ₀ σ, ?_, tokenShift_inverse σ₁ σ₀ σ⟩
    simpa only [tokenFiber, mem_filter, mem_univ, true_and] using
      permutedValue_tokenShift q σ₁ σ₀ σ (by simpa [tokenFiber] using hσ)

lemma tokenFiber_card (q : α → β) {v : α → β} (hv : v ∈ orbitAssignments q) :
    (tokenFiber q v).card = tokenMultiplicity q := by
  obtain ⟨σ, _, rfl⟩ := mem_image.mp hv
  exact tokenFiber_card_eq q σ (Equiv.refl α)

theorem sum_permutedValue (q : α → β) (f : (α → β) → ℝ) :
    (∑ σ : Equiv.Perm α, f (permutedValue q σ)) =
      (tokenMultiplicity q : ℝ) * ∑ v ∈ orbitAssignments q, f v := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := orbitAssignments q)
    (g := permutedValue q) (fun σ hσ => mem_image_of_mem _ hσ)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  calc
    (∑ σ ∈ univ.filter (fun σ => permutedValue q σ = v), f (permutedValue q σ)) =
        ∑ σ ∈ tokenFiber q v, f v := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [(mem_filter.mp hσ).2]
    _ = (tokenMultiplicity q : ℝ) * f v := by
      rw [sum_const, nsmul_eq_mul, tokenFiber_card q hv]

/-- The visible position multiset, retaining all multiplicities. -/
def valueMultiset (v : α → β) : Multiset β := univ.val.map v

omit [DecidableEq α] in
lemma valueMultiset_count (v : α → β) (b : β) :
    (valueMultiset v).count b = Fintype.card {u : α // v u = b} := by
  simp only [valueMultiset, Multiset.count_map, ← Finset.filter_val,
    ← Finset.card_def, Fintype.card_subtype]
  congr 1
  ext u
  simp [eq_comm]

omit [DecidableEq α] in
lemma valueMultiset_permutedValue (q : α → β) (σ : Equiv.Perm α) :
    valueMultiset (permutedValue q σ) = valueMultiset q := by
  apply Multiset.ext.mpr
  intro b
  rw [valueMultiset_count, valueMultiset_count]
  apply Fintype.card_congr
  exact
    { toFun := fun u => ⟨σ.symm u, u.property⟩
      invFun := fun u => ⟨σ u, by simpa [permutedValue] using u.property⟩
      left_inv := fun u => by ext; simp
      right_inv := fun u => by ext; simp }

theorem mem_orbitAssignments_iff_multiset (q v : α → β) :
    v ∈ orbitAssignments q ↔ valueMultiset v = valueMultiset q := by
  constructor
  · rintro h
    obtain ⟨σ, _, rfl⟩ := mem_image.mp h
    exact valueMultiset_permutedValue q σ
  · intro h
    have hc : ∀ b, Fintype.card {u : α // v u = b} =
        Fintype.card {u : α // q u = b} := by
      intro b
      rw [← valueMultiset_count, ← valueMultiset_count, h]
    let e : α ≃ α := Equiv.ofFiberEquiv (fun b => Fintype.equivOfCardEq (hc b))
    apply mem_image.mpr
    refine ⟨e.symm, mem_univ _, ?_⟩
    funext u
    exact Equiv.ofFiberEquiv_map (fun b => Fintype.equivOfCardEq (hc b)) u

end
end LambertDigits.Digits.Foundation.PoissonCells
