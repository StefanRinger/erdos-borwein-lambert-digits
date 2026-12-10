import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.FinitePermutation

/-!
# One causal event step from concrete permutation swaps

Prefix classes are the actual equality fibers of rank assignments. Their
partition is proved by finite Fubini. A new event can accept at most one
available label in each prefix class; no probability bound for the event
is assumed. The required mass bound is derived from the concrete swap
involution and the already proved rank-fiber comparison.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def permutationPrefixCode (s : Finset α) (σ : Equiv.Perm α) : s → α := fun i => σ i

omit [Fintype α] [DecidableEq α] in
lemma permutationPrefixCode_eq_iff (s : Finset α) (σ τ : Equiv.Perm α) :
    permutationPrefixCode s σ = permutationPrefixCode s τ ↔ ∀ i ∈ s, σ i = τ i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i i.property

lemma permutationPrefixCode_fiber (s : Finset α) (τ : Equiv.Perm α) :
    univ.filter (fun σ => permutationPrefixCode s σ = permutationPrefixCode s τ) =
      prefixPerms s τ := by
  ext σ
  simp only [mem_filter, mem_univ, true_and, mem_prefixPerms, permutationPrefixCode_eq_iff]

lemma sum_permutationPrefixCode_fibers (s : Finset α) (f : Equiv.Perm α → ℝ) :
    (∑ t : s → α, ∑ σ ∈ univ.filter (fun σ => permutationPrefixCode s σ = t), f σ) =
      ∑ σ : Equiv.Perm α, f σ :=
  sum_fiberwise_of_maps_to (s := (univ : Finset (Equiv.Perm α))) (t := univ)
    (g := permutationPrefixCode s) (fun _ _ => mem_univ _) f

/-- Within a literal prefix class, a causal prior event and a current
single-label event satisfy the local comparison factor C/(N−|s|). -/
theorem prefix_event_mass_le
    (s : Finset α) (τ : Equiv.Perm α) (r : α) (hr : r ∉ s)
    (w : Equiv.Perm α → ℝ) (hw : ∀ σ, 0 < w σ) (C : ℝ) (hC : 0 ≤ C)
    (hswap : ∀ u v, ∀ σ, w σ ≤ C * w (swapLabels u v σ))
    (P Q : Equiv.Perm α → Prop)
    (hP : ∀ σ ∈ prefixPerms s τ, P σ ↔ P τ)
    (hQ : ∀ σ ∈ prefixPerms s τ, ∀ ρ ∈ prefixPerms s τ,
      Q σ → Q ρ → σ r = ρ r) :
    (∑ σ ∈ (prefixPerms s τ).filter (fun σ => P σ ∧ Q σ), w σ) ≤
      C / ((Fintype.card α - s.card : ℕ) : ℝ) *
        ∑ σ ∈ (prefixPerms s τ).filter P, w σ := by
  by_cases hp : P τ
  · have hpa : ∀ σ ∈ prefixPerms s τ, P σ := fun σ hσ => (hP σ hσ).2 hp
    have hfilterP : (prefixPerms s τ).filter P = prefixPerms s τ :=
      filter_eq_self.mpr hpa
    have hfilterPQ : (prefixPerms s τ).filter (fun σ => P σ ∧ Q σ) =
        (prefixPerms s τ).filter Q := by
      ext σ
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hpa σ h.1, h.2⟩⟩
    rw [hfilterP, hfilterPQ]
    by_cases hnonempty : ∃ σ ∈ prefixPerms s τ, Q σ
    · obtain ⟨σ₀, hσ₀, hQ₀⟩ := hnonempty
      have hu : σ₀ r ∈ availableLabels s τ := rank_mem_available hr hσ₀
      have hsub : (prefixPerms s τ).filter Q ⊆ rankFiber s τ r (σ₀ r) := by
        intro σ hσ
        obtain ⟨hpre, hq⟩ := mem_filter.mp hσ
        exact mem_filter.mpr ⟨hpre, hQ σ hpre σ₀ hσ₀ hq hQ₀⟩
      have htotal : 0 < ∑ σ ∈ prefixPerms s τ, w σ :=
        (hw τ).trans_le (single_le_sum (fun σ _ => (hw σ).le) (self_mem_prefixPerms s τ))
      have hatom := rankFiber_probability_le s τ r hr (σ₀ r) hu w C htotal
        (fun v hv σ hσ => hswap (σ₀ r) v σ)
      have hmass := (div_le_iff₀ htotal).mp hatom
      rw [card_availableLabels] at hmass
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ => (hw σ).le)).trans hmass
    · have hempty : (prefixPerms s τ).filter Q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro σ hσ
        exact hnonempty ⟨σ, (mem_filter.mp hσ).1, (mem_filter.mp hσ).2⟩
      rw [hempty, sum_empty]
      exact mul_nonneg (div_nonneg hC (Nat.cast_nonneg _)) (sum_nonneg fun σ _ => (hw σ).le)
  · have hnone : ∀ σ ∈ prefixPerms s τ, ¬ P σ := fun σ hσ hpσ => hp ((hP σ hσ).1 hpσ)
    have hfilterP : (prefixPerms s τ).filter P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      exact hnone σ (mem_filter.mp hσ).1 (mem_filter.mp hσ).2
    have hfilterPQ : (prefixPerms s τ).filter (fun σ => P σ ∧ Q σ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      exact hnone σ (mem_filter.mp hσ).1 (mem_filter.mp hσ).2.1
    rw [hfilterP, hfilterPQ, sum_empty, mul_zero]

/-- Prefix partitioning gives the unconditional one-event step. Previous
events need only be constant on the literal prefix classes. -/
theorem permutation_event_mass_le
    (s : Finset α) (r : α) (hr : r ∉ s)
    (w : Equiv.Perm α → ℝ) (hw : ∀ σ, 0 < w σ) (C : ℝ) (hC : 0 ≤ C)
    (hswap : ∀ u v, ∀ σ, w σ ≤ C * w (swapLabels u v σ))
    (P Q : Equiv.Perm α → Prop)
    (hP : ∀ τ σ, σ ∈ prefixPerms s τ → (P σ ↔ P τ))
    (hQ : ∀ τ σ, σ ∈ prefixPerms s τ → ∀ ρ, ρ ∈ prefixPerms s τ →
      Q σ → Q ρ → σ r = ρ r) :
    (∑ σ ∈ univ.filter (fun σ => P σ ∧ Q σ), w σ) ≤
      C / ((Fintype.card α - s.card : ℕ) : ℝ) * ∑ σ ∈ univ.filter P, w σ := by
  simp only [sum_filter]
  rw [← sum_permutationPrefixCode_fibers s (fun σ => if P σ ∧ Q σ then w σ else 0),
    ← sum_permutationPrefixCode_fibers s (fun σ => if P σ then w σ else 0), mul_sum]
  apply sum_le_sum
  intro t ht
  by_cases he : ∃ τ, permutationPrefixCode s τ = t
  · obtain ⟨τ, rfl⟩ := he
    rw [permutationPrefixCode_fiber]
    simpa only [sum_filter] using
      prefix_event_mass_le s τ r hr w hw C hC hswap P Q
        (fun σ hσ => hP τ σ hσ) (fun σ hσ ρ hρ => hQ τ σ hσ ρ hρ)
  · have hf : univ.filter (fun σ => permutationPrefixCode s σ = t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      exact he ⟨σ, (mem_filter.mp hσ).2⟩
    simp only [hf, sum_empty, mul_zero, le_rfl]

end
end LambertDigits.Digits.Foundation.PoissonCells
