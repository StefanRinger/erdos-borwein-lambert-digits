import LambertDigits.Resonance.Geometry.Converse.Interchange
import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PermutationEventStep
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.TriangularAtoms

/-!
# Causal card chains with several admissible places

The prefix partition is used. The one-step estimate
uses only nonnegative product weights and the comparison with the current
card, as in the paper. A deterministic small set of admissible places
replaces the stronger one-place condition in the original chain theorem.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.Pivot

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem prefix_event_mass_le_places
    (s : Finset α) (τ : Equiv.Perm α) (r : α) (hr : r ∉ s)
    (p : α → α → ℝ) (hp : ∀ u c, 0 ≤ p u c)
    (Λ θ : ℝ) (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ)
    (hpair : fixedCardComparison s τ r p Λ)
    (A : Finset α) (hsize : Λ * A.card / (availableLabels s τ).card ≤ θ)
    (P Q : Equiv.Perm α → Prop)
    (hP : ∀ σ ∈ prefixPerms s τ, P σ ↔ P τ)
    (hQ : ∀ σ ∈ prefixPerms s τ, Q σ → σ r ∈ A) :
    (∑ σ ∈ (prefixPerms s τ).filter (fun σ => P σ ∧ Q σ), assignmentWeight p σ) ≤
      θ * ∑ σ ∈ (prefixPerms s τ).filter P, assignmentWeight p σ := by
  have hw : ∀ σ, 0 ≤ assignmentWeight p σ := assignmentWeight_nonneg p hp
  by_cases hpτ : P τ
  · have hpa : ∀ σ ∈ prefixPerms s τ, P σ := fun σ hσ => (hP σ hσ).mpr hpτ
    have hfilter : (prefixPerms s τ).filter P = prefixPerms s τ := filter_eq_self.mpr hpa
    rw [hfilter]
    have hsub : (prefixPerms s τ).filter (fun σ => P σ ∧ Q σ) ⊆ placementEvent s τ r A := by
      intro σ hσ
      obtain ⟨hpre, hPQ⟩ := mem_filter.mp hσ
      exact mem_filter.mpr ⟨hpre, hQ σ hpre hPQ.2⟩
    have hnonneg : 0 ≤ ∑ σ ∈ prefixPerms s τ, assignmentWeight p σ :=
      sum_nonneg (fun σ _ => hw σ)
    by_cases htotal : 0 < ∑ σ ∈ prefixPerms s τ, assignmentWeight p σ
    · have hx := exchange_conditional s τ r hr A p hp Λ hΛ htotal hpair
      have hm := (div_le_iff₀ htotal).mp (hx.trans hsize)
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ => hw σ)).trans hm
    · have hz : (∑ σ ∈ prefixPerms s τ, assignmentWeight p σ) = 0 := by linarith
      rw [hz, mul_zero]
      calc
        _ ≤ ∑ σ ∈ prefixPerms s τ, assignmentWeight p σ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun σ _ _ => hw σ)
        _ = 0 := hz
  · have hnone : ∀ σ ∈ prefixPerms s τ, ¬ P σ := fun σ hσ h => hpτ ((hP σ hσ).mp h)
    have hempty : (prefixPerms s τ).filter P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      exact hnone σ (mem_filter.mp hσ).1 (mem_filter.mp hσ).2
    have hempty' : (prefixPerms s τ).filter (fun σ => P σ ∧ Q σ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      exact hnone σ (mem_filter.mp hσ).1 (mem_filter.mp hσ).2.1
    rw [hempty, hempty', sum_empty, mul_zero]

theorem permutation_event_mass_le_places
    (s : Finset α) (r : α) (hr : r ∉ s)
    (p : α → α → ℝ) (hp : ∀ u c, 0 ≤ p u c)
    (Λ θ : ℝ) (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ)
    (hpair : ∀ τ, fixedCardComparison s τ r p Λ)
    (A : Equiv.Perm α → Finset α)
    (hsize : ∀ τ, Λ * (A τ).card / (availableLabels s τ).card ≤ θ)
    (P Q : Equiv.Perm α → Prop)
    (hP : ∀ τ σ, σ ∈ prefixPerms s τ → (P σ ↔ P τ))
    (hQ : ∀ τ σ, σ ∈ prefixPerms s τ → Q σ → σ r ∈ A τ) :
    (∑ σ ∈ univ.filter (fun σ => P σ ∧ Q σ), assignmentWeight p σ) ≤
      θ * ∑ σ ∈ univ.filter P, assignmentWeight p σ := by
  simp only [sum_filter]
  rw [← sum_permutationPrefixCode_fibers s
    (fun σ => if P σ ∧ Q σ then assignmentWeight p σ else 0),
    ← sum_permutationPrefixCode_fibers s
      (fun σ => if P σ then assignmentWeight p σ else 0), mul_sum]
  apply sum_le_sum
  intro t ht
  by_cases he : ∃ τ, permutationPrefixCode s τ = t
  · obtain ⟨τ, rfl⟩ := he
    rw [permutationPrefixCode_fiber]
    simpa only [sum_filter] using
      prefix_event_mass_le_places s τ r hr p hp Λ θ hΛ hθ (hpair τ)
        (A τ) (hsize τ) P Q (fun σ hσ => hP τ σ hσ) (fun σ hσ => hQ τ σ hσ)
  · have hempty : univ.filter (fun σ => permutationPrefixCode s σ = t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      exact he ⟨σ, (mem_filter.mp hσ).2⟩
    simp only [hempty, sum_empty, mul_zero, le_rfl]

theorem permutation_factor_event_mass_le_places
    {Ω β : Type*} [Fintype Ω] [Fintype β]
    (E : Ω ≃ β × Equiv.Perm α)
    (s : Finset α) (r : α) (hr : r ∉ s)
    (p : β → α → α → ℝ) (hp : ∀ z u c, 0 ≤ p z u c)
    (q : β → ℝ) (hq : ∀ z, 0 ≤ q z)
    (w : Ω → ℝ) (hw : ∀ z σ, w (E.symm (z, σ)) = q z * assignmentWeight (p z) σ)
    (Λ θ : ℝ) (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ)
    (hpair : ∀ z τ, fixedCardComparison s τ r (p z) Λ)
    (A : β → Equiv.Perm α → Finset α)
    (hsize : ∀ z τ, Λ * (A z τ).card / (availableLabels s τ).card ≤ θ)
    (P Q : Ω → Prop)
    (hP : ∀ z τ σ, σ ∈ prefixPerms s τ →
      (P (E.symm (z, σ)) ↔ P (E.symm (z, τ))))
    (hQ : ∀ z τ σ, σ ∈ prefixPerms s τ →
      Q (E.symm (z, σ)) → σ r ∈ A z τ) :
    (∑ x ∈ univ.filter (fun x => P x ∧ Q x), w x) ≤
      θ * ∑ x ∈ univ.filter P, w x := by
  simp only [sum_filter]
  rw [← E.symm.sum_comp (fun x => if P x ∧ Q x then w x else 0),
    ← E.symm.sum_comp (fun x => if P x then w x else 0),
    Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro z hz
  simp_rw [hw]
  have h := mul_le_mul_of_nonneg_left
    (permutation_event_mass_le_places s r hr (p z) (hp z) Λ θ hΛ hθ (hpair z)
      (A z) (hsize z) (fun σ => P (E.symm (z, σ)))
      (fun σ => Q (E.symm (z, σ))) (hP z) (hQ z)) (hq z)
  simpa only [sum_filter, mul_sum, mul_ite, mul_zero,
    mul_assoc, mul_left_comm, mul_comm] using h

/-- Joint contraction of the actual permutation factors. The admissible
place sets may depend on all other cells and the already exposed cards.
Earlier events are required to be invariant on exactly those prefixes. -/
theorem causal_card_chain_mass_le {Ω : Type*} [Fintype Ω] {R : ℕ}
    (α β : Fin R → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (β i)]
    (E : ∀ i, Ω ≃ β i × Equiv.Perm (α i))
    (s : ∀ i, Finset (α i)) (rank : ∀ i, α i) (hrank : ∀ i, rank i ∉ s i)
    (p : ∀ i, β i → α i → α i → ℝ) (hp : ∀ i z u c, 0 ≤ p i z u c)
    (q : ∀ i, β i → ℝ) (hq : ∀ i z, 0 ≤ q i z)
    (w : Ω → ℝ)
    (hw : ∀ i z σ, w ((E i).symm (z, σ)) = q i z * assignmentWeight (p i z) σ)
    (Λ θ : ℝ) (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ)
    (hpair : ∀ i z τ, fixedCardComparison (s i) τ (rank i) (p i z) Λ)
    (A : ∀ i, β i → Equiv.Perm (α i) → Finset (α i))
    (hsize : ∀ i z τ,
      Λ * (A i z τ).card / (availableLabels (s i) τ).card ≤ θ)
    (row : Fin R → Ω → Prop)
    (hcausal : ∀ i j, j.val < i.val → ∀ z τ σ, σ ∈ prefixPerms (s i) τ →
      (row j ((E i).symm (z, σ)) ↔ row j ((E i).symm (z, τ))))
    (hplaces : ∀ i z τ σ, σ ∈ prefixPerms (s i) τ →
      row i ((E i).symm (z, σ)) → σ (rank i) ∈ A i z τ) :
    (∑ x ∈ univ.filter (fun x => ∀ i, row i x), w x) ≤ θ ^ R * ∑ x, w x := by
  have hpref : ∀ n, n ≤ R →
      (∑ x ∈ univ.filter (rowPrefix row n), w x) ≤ θ ^ n * ∑ x, w x := by
    intro n
    induction n with
    | zero =>
        intro hn
        simp only [rowPrefix_zero, filter_true, pow_zero, one_mul, le_rfl]
    | succ n ih =>
        intro hn
        have hnR : n < R := by omega
        let i : Fin R := ⟨n, hnR⟩
        have hstep := permutation_factor_event_mass_le_places
          (E i) (s i) (rank i) (hrank i) (p i) (hp i) (q i) (hq i) w (hw i)
          Λ θ hΛ hθ (hpair i) (A i) (hsize i) (rowPrefix row n) (row i)
          (by
            intro z τ σ hσ
            constructor <;> intro h j hj
            · exact (hcausal i j hj z τ σ hσ).mp (h j hj)
            · exact (hcausal i j hj z τ σ hσ).mpr (h j hj))
          (hplaces i)
        have hstep' : (∑ x ∈ univ.filter (rowPrefix row (n + 1)), w x) ≤
            θ * ∑ x ∈ univ.filter (rowPrefix row n), w x := by
          simpa only [rowPrefix_succ hnR row] using hstep
        calc
          _ ≤ θ * ∑ x ∈ univ.filter (rowPrefix row n), w x := hstep'
          _ ≤ θ * (θ ^ n * ∑ x, w x) := mul_le_mul_of_nonneg_left (ih (by omega)) hθ
          _ = θ ^ (n + 1) * ∑ x, w x := by rw [pow_succ]; ring
  have hfinal : rowPrefix row R = fun x => ∀ i, row i x := by
    funext x
    exact propext ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
  simpa only [hfinal] using hpref R le_rfl

/-- A target event included in all causal row events has the resulting
joint atom bound. Zero single-entry weights are allowed throughout. -/
theorem causal_card_chain_probability_le {Ω : Type*} [Fintype Ω] {R : ℕ}
    (α β : Fin R → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (β i)]
    (E : ∀ i, Ω ≃ β i × Equiv.Perm (α i))
    (s : ∀ i, Finset (α i)) (rank : ∀ i, α i) (hrank : ∀ i, rank i ∉ s i)
    (p : ∀ i, β i → α i → α i → ℝ) (hp : ∀ i z u c, 0 ≤ p i z u c)
    (q : ∀ i, β i → ℝ) (hq : ∀ i z, 0 ≤ q i z)
    (w : Ω → ℝ) (hwnonneg : ∀ x, 0 ≤ w x)
    (hw : ∀ i z σ, w ((E i).symm (z, σ)) = q i z * assignmentWeight (p i z) σ)
    (htotal : 0 < ∑ x, w x)
    (Λ θ : ℝ) (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ)
    (hpair : ∀ i z τ, fixedCardComparison (s i) τ (rank i) (p i z) Λ)
    (A : ∀ i, β i → Equiv.Perm (α i) → Finset (α i))
    (hsize : ∀ i z τ,
      Λ * (A i z τ).card / (availableLabels (s i) τ).card ≤ θ)
    (row : Fin R → Ω → Prop)
    (hcausal : ∀ i j, j.val < i.val → ∀ z τ σ, σ ∈ prefixPerms (s i) τ →
      (row j ((E i).symm (z, σ)) ↔ row j ((E i).symm (z, τ))))
    (hplaces : ∀ i z τ σ, σ ∈ prefixPerms (s i) τ →
      row i ((E i).symm (z, σ)) → σ (rank i) ∈ A i z τ)
    (target : Ω → Prop) (himp : ∀ x, target x → ∀ i, row i x) :
    (∑ x ∈ univ.filter target, w x) / (∑ x, w x) ≤ θ ^ R := by
  apply (div_le_iff₀ htotal).mpr
  have hsub : univ.filter target ⊆ univ.filter (fun x => ∀ i, row i x) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, himp x (mem_filter.mp hx).2⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hwnonneg x)).trans
    (causal_card_chain_mass_le α β E s rank hrank p hp q hq w hw Λ θ hΛ hθ hpair A hsize row
      hcausal hplaces)

#check @causal_card_chain_probability_le
#print axioms prefix_event_mass_le_places
#print axioms causal_card_chain_mass_le
#print axioms causal_card_chain_probability_le

end LambertDigits.Resonance.Geometry.Converse
