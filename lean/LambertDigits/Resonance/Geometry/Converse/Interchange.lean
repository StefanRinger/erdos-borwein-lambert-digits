import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.FinitePermutation

/-! # The literal finite exchange lemma from Section

Cards and positions are labeled by the same finite type. `σ` assigns
each card its position; `prefixPerms s τ` fixes only the placements
of cards in `s`. Weights may be zero. The sole positivity requirement
concerns the total mass of the fiber actually conditioned on.
The pair comparison concerns only the distinguished card.

The finite exchange bijection and fiber-mass sum use the
`FinitePermutation` component. The proofs restrict the
weight comparison to exactly the fiber on which the distinguished
card occupies the first exchange position.
-/

namespace LambertDigits.Resonance.Geometry.Converse

open Finset LambertDigits.Digits.Foundation.PoissonCells

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The event that the distinguished card lies in a prescribed set
of positions, after fixing the placements in `s`. -/
def placementEvent (s : Finset α) (τ : Equiv.Perm α) (c₀ : α)
    (S : Finset α) : Finset (Equiv.Perm α) :=
  (prefixPerms s τ).filter fun σ => σ c₀ ∈ S

/-- The pair comparison from `lem:exchange`, only for free positions
and for the distinguished card together with another still-free card. -/
def fixedCardComparison (s : Finset α) (τ : Equiv.Perm α) (c₀ : α)
    (p : α → α → ℝ) (Λ : ℝ) : Prop :=
  ∀ u ∈ availableLabels s τ, ∀ v ∈ availableLabels s τ, u ≠ v →
    ∀ c, c ∉ s → c ≠ c₀ →
      p u c₀ * p v c ≤ Λ * (p v c₀ * p u c)

/-- In every actual conditional assignment, a free position is occupied
by a card that is still free. -/
lemma inverse_available_not_fixed
    {s : Finset α} {τ σ : Equiv.Perm α} {v : α}
    (hv : v ∈ availableLabels s τ) (hσ : σ ∈ prefixPerms s τ) :
    σ.symm v ∉ s := by
  intro hc
  have hv' : σ (σ.symm v) = τ (σ.symm v) :=
    (mem_prefixPerms s τ σ).mp hσ (σ.symm v) hc
  have himage : v ∈ s.image τ := by
    refine Finset.mem_image.mpr ⟨σ.symm v, hc, ?_⟩
    simpa using hv'.symm
  exact (mem_availableLabels s τ v).mp hv himage

/-- Under an exchange, product weights change only in the two exchanged
factors. Comparing exactly these two factors suffices. -/
lemma assignmentWeight_swap_le_of_pair
    (p : α → α → ℝ) (hp : ∀ u c, 0 ≤ p u c)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) (u v : α) (σ : Equiv.Perm α)
    (hpair : u ≠ v →
      p u (σ.symm u) * p v (σ.symm v) ≤
        Λ * (p u (σ.symm v) * p v (σ.symm u))) :
    assignmentWeight p σ ≤ Λ * assignmentWeight p (swapLabels u v σ) := by
  by_cases huv : u = v
  · subst v
    have hself : swapLabels u u σ = σ := by ext i; simp [swapLabels]
    rw [hself]
    exact le_mul_of_one_le_left (assignmentWeight_nonneg p hp σ) hΛ
  · have hsplit : ∀ ρ : Equiv.Perm α, assignmentWeight p ρ =
        (p u (ρ.symm u) * p v (ρ.symm v)) *
          ∏ j ∈ ({u, v} : Finset α)ᶜ, p j (ρ.symm j) := by
      intro ρ
      unfold assignmentWeight
      rw [← Finset.prod_mul_prod_compl ({u, v} : Finset α), Finset.prod_pair huv]
    have htail : (∏ j ∈ ({u, v} : Finset α)ᶜ,
        p j ((swapLabels u v σ).symm j)) =
        ∏ j ∈ ({u, v} : Finset α)ᶜ, p j (σ.symm j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : j ≠ u ∧ j ≠ v := by simpa using hj
      rw [swapLabels_symm_apply, Equiv.swap_apply_of_ne_of_ne hj'.1 hj'.2]
    rw [hsplit σ, hsplit (swapLabels u v σ), htail]
    simp only [swapLabels_symm_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    calc
      (p u (σ.symm u) * p v (σ.symm v)) *
          (∏ j ∈ ({u, v} : Finset α)ᶜ, p j (σ.symm j))
          ≤ (Λ * (p u (σ.symm v) * p v (σ.symm u))) *
              (∏ j ∈ ({u, v} : Finset α)ᶜ, p j (σ.symm j)) :=
        mul_le_mul_of_nonneg_right (hpair huv)
          (Finset.prod_nonneg fun j hj => hp j (σ.symm j))
      _ = Λ * ((p u (σ.symm v) * p v (σ.symm u)) *
          (∏ j ∈ ({u, v} : Finset α)ᶜ, p j (σ.symm j))) := by ring

/-- On the actual `c₀` fiber, the only product comparison needed
is exactly the comparison involving the distinguished card. -/
lemma assignmentWeight_swap_le_on_fiber
    (s : Finset α) (τ : Equiv.Perm α) (c₀ u v : α)
    (hu : u ∈ availableLabels s τ) (hv : v ∈ availableLabels s τ)
    (p : α → α → ℝ) (hp : ∀ u c, 0 ≤ p u c)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hpair : fixedCardComparison s τ c₀ p Λ)
    (σ : Equiv.Perm α) (hσ : σ ∈ rankFiber s τ c₀ u) :
    assignmentWeight p σ ≤ Λ * assignmentWeight p (swapLabels u v σ) := by
  obtain ⟨hpre, hval⟩ := Finset.mem_filter.mp hσ
  have hfirst : σ.symm u = c₀ := by rw [← hval, Equiv.symm_apply_apply]
  apply assignmentWeight_swap_le_of_pair p hp Λ hΛ u v σ
  intro huv
  have hother : σ.symm v ≠ c₀ := by
    intro h
    have hsame : v = u := by
      calc
        v = σ (σ.symm v) := (σ.apply_symm_apply v).symm
        _ = σ c₀ := congrArg σ h
        _ = u := hval
    exact huv hsame.symm
  have h := hpair u hu v hv huv (σ.symm v)
    (inverse_available_not_fixed hv hpre) hother
  simpa [hfirst, mul_comm] using h

/-- A version of the existing fiber-mass comparison whose hypothesis
is required only on the fiber being summed. -/
lemma rankFiber_mass_le_on_fiber
    (s : Finset α) (τ : Equiv.Perm α) (c₀ u v : α)
    (hu : u ∈ availableLabels s τ) (hv : v ∈ availableLabels s τ)
    (w : Equiv.Perm α → ℝ) (Λ : ℝ)
    (hswap : ∀ σ ∈ rankFiber s τ c₀ u,
      w σ ≤ Λ * w (swapLabels u v σ)) :
    (∑ σ ∈ rankFiber s τ c₀ u, w σ) ≤
      Λ * ∑ σ ∈ rankFiber s τ c₀ v, w σ := by
  calc
    (∑ σ ∈ rankFiber s τ c₀ u, w σ)
        ≤ ∑ σ ∈ rankFiber s τ c₀ u, Λ * w (swapLabels u v σ) :=
      Finset.sum_le_sum hswap
    _ = Λ * ∑ σ ∈ rankFiber s τ c₀ v, w σ := by
      rw [← Finset.mul_sum, sum_swapLabels_rankFiber s τ c₀ u v hu hv]

/-- The actual conditional single-position atom from `lem:exchange`.
Positivity of total mass is required only on the conditioning set. -/
theorem exchange_conditional_atom
    (s : Finset α) (τ : Equiv.Perm α) (c₀ : α) (hc₀ : c₀ ∉ s)
    (u : α) (p : α → α → ℝ) (hp : ∀ u c, 0 ≤ p u c)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (htotal : 0 < ∑ σ ∈ prefixPerms s τ, assignmentWeight p σ)
    (hpair : fixedCardComparison s τ c₀ p Λ) :
    (∑ σ ∈ rankFiber s τ c₀ u, assignmentWeight p σ) /
      (∑ σ ∈ prefixPerms s τ, assignmentWeight p σ) ≤
        Λ / (availableLabels s τ).card := by
  have hcard : (0 : ℝ) < (availableLabels s τ).card := by
    exact_mod_cast Finset.card_pos.mpr (availableLabels_nonempty (τ := τ) hc₀)
  by_cases hu : u ∈ availableLabels s τ
  · apply (div_le_div_iff₀ htotal hcard).mpr
    calc
      (∑ σ ∈ rankFiber s τ c₀ u, assignmentWeight p σ) *
          (availableLabels s τ).card
          = ∑ v ∈ availableLabels s τ,
            ∑ σ ∈ rankFiber s τ c₀ u, assignmentWeight p σ := by
        simp [mul_comm]
      _ ≤ ∑ v ∈ availableLabels s τ,
          Λ * ∑ σ ∈ rankFiber s τ c₀ v, assignmentWeight p σ := by
        apply Finset.sum_le_sum
        intro v hv
        exact rankFiber_mass_le_on_fiber s τ c₀ u v hu hv
          (assignmentWeight p) Λ
          (assignmentWeight_swap_le_on_fiber s τ c₀ u v hu hv p hp Λ hΛ hpair)
      _ = Λ * ∑ σ ∈ prefixPerms s τ, assignmentWeight p σ := by
        rw [← Finset.mul_sum, sum_rankFibers s τ c₀ hc₀]
  · have hempty : rankFiber s τ c₀ u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      obtain ⟨hpre, hval⟩ := Finset.mem_filter.mp hσ
      exact hu (hval ▸ rank_mem_available hc₀ hpre)
    rw [hempty, Finset.sum_empty, zero_div]
    exact div_nonneg (le_trans (by norm_num) hΛ) hcard.le

/-- `lem:exchange` after fixing arbitrary other placements:
nonnegative product weights, positive conditional total mass,
and comparison only with the distinguished card. -/
theorem exchange_conditional
    (s : Finset α) (τ : Equiv.Perm α) (c₀ : α) (hc₀ : c₀ ∉ s)
    (S : Finset α) (p : α → α → ℝ) (hp : ∀ u c, 0 ≤ p u c)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (htotal : 0 < ∑ σ ∈ prefixPerms s τ, assignmentWeight p σ)
    (hpair : fixedCardComparison s τ c₀ p Λ) :
    (∑ σ ∈ placementEvent s τ c₀ S, assignmentWeight p σ) /
      (∑ σ ∈ prefixPerms s τ, assignmentWeight p σ) ≤
        Λ * S.card / (availableLabels s τ).card := by
  have hpartition : (∑ σ ∈ placementEvent s τ c₀ S, assignmentWeight p σ) =
      ∑ u ∈ S, ∑ σ ∈ rankFiber s τ c₀ u, assignmentWeight p σ := by
    exact (Finset.sum_fiberwise_eq_sum_filter (prefixPerms s τ) S
      (fun σ => σ c₀) (assignmentWeight p)).symm
  rw [hpartition]
  calc
    ((∑ u ∈ S, ∑ σ ∈ rankFiber s τ c₀ u, assignmentWeight p σ) /
        (∑ σ ∈ prefixPerms s τ, assignmentWeight p σ))
        = ∑ u ∈ S, (∑ σ ∈ rankFiber s τ c₀ u, assignmentWeight p σ) /
            (∑ σ ∈ prefixPerms s τ, assignmentWeight p σ) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ _u ∈ S, Λ / (availableLabels s τ).card :=
      Finset.sum_le_sum fun u _ =>
        exchange_conditional_atom s τ c₀ hc₀ u p hp Λ hΛ htotal hpair
    _ = Λ * S.card / (availableLabels s τ).card := by simp; ring

/-- The unconditional statement of `lem:exchange`. A distinguished
card index also guarantees the nonemptiness required in the paper. -/
theorem exchange
    (c₀ : α) (S : Finset α) (p : α → α → ℝ)
    (hp : ∀ u c, 0 ≤ p u c) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (htotal : 0 < ∑ σ : Equiv.Perm α, assignmentWeight p σ)
    (hpair : ∀ u v c, u ≠ v → c ≠ c₀ →
      p u c₀ * p v c ≤ Λ * (p v c₀ * p u c)) :
    (∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm α => σ c₀ ∈ S),
        assignmentWeight p σ) /
      (∑ σ : Equiv.Perm α, assignmentWeight p σ) ≤
        Λ * S.card / Fintype.card α := by
  have htotal' : 0 < ∑ σ ∈ prefixPerms ∅ (Equiv.refl α), assignmentWeight p σ := by
    simpa [prefixPerms] using htotal
  have hpair' : fixedCardComparison ∅ (Equiv.refl α) c₀ p Λ := by
    intro u hu v hv huv c hc hcc
    exact hpair u v c huv hcc
  simpa [placementEvent, prefixPerms, availableLabels] using
    exchange_conditional ∅ (Equiv.refl α) c₀ (by simp) S p hp Λ hΛ htotal' hpair'

omit [DecidableEq α] in
/-- The chosen product convention is exactly the product over cards
in the paper, with no different weighting of the permutation space. -/
lemma assignmentWeight_eq_card_product (p : α → α → ℝ) (σ : Equiv.Perm α) :
    assignmentWeight p σ = ∏ c : α, p (σ c) c := by
  exact (σ.prod_comp' Finset.univ p (by simp)).symm

section SeparateTypes

variable {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]

/-- The conditional paper statement for separate card and position types.
Every sum runs over the actual bijections `C ≃ F`, and the weights are
literally `∏ c, w (π c) c`. The fixed bijection `τ` describes only
the placements already fixed in `s`. -/
theorem exchange_bijections_conditional
    (s : Finset C) (τ : C ≃ F) (c₀ : C) (hc₀ : c₀ ∉ s)
    (S : Finset F) (w : F → C → ℝ) (hw : ∀ u c, 0 ≤ w u c)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (htotal : 0 < ∑ π ∈ (Finset.univ.filter fun π : C ≃ F =>
      ∀ c ∈ s, π c = τ c), ∏ c : C, w (π c) c)
    (hpair : ∀ u ∈ (Finset.univ \ s.image τ),
      ∀ v ∈ (Finset.univ \ s.image τ), u ≠ v →
      ∀ c, c ∉ s → c ≠ c₀ →
        w u c₀ * w v c ≤ Λ * (w v c₀ * w u c)) :
    (∑ π ∈ ((Finset.univ.filter fun π : C ≃ F =>
      ∀ c ∈ s, π c = τ c).filter fun π => π c₀ ∈ S),
        ∏ c : C, w (π c) c) /
      (∑ π ∈ (Finset.univ.filter fun π : C ≃ F =>
        ∀ c ∈ s, π c = τ c), ∏ c : C, w (π c) c) ≤
      Λ * S.card / (Finset.univ \ s.image τ).card := by
  let e : Equiv.Perm C ≃ (C ≃ F) := Equiv.equivCongr (Equiv.refl C) τ
  let p : C → C → ℝ := fun u c => w (τ u) c
  let S' : Finset C := S.map τ.symm.toEmbedding
  have hmass : (∑ σ ∈ prefixPerms s (Equiv.refl C), assignmentWeight p σ) =
      ∑ π ∈ (Finset.univ.filter fun π : C ≃ F => ∀ c ∈ s, π c = τ c),
        ∏ c : C, w (π c) c := by
    simp only [prefixPerms, Finset.sum_filter]
    simpa [e, p, assignmentWeight_eq_card_product] using
      (e.sum_comp fun π => if (∀ c ∈ s, π c = τ c) then ∏ c : C, w (π c) c else 0)
  have hevent : (∑ σ ∈ placementEvent s (Equiv.refl C) c₀ S', assignmentWeight p σ) =
      ∑ π ∈ ((Finset.univ.filter fun π : C ≃ F =>
        ∀ c ∈ s, π c = τ c).filter fun π => π c₀ ∈ S),
        ∏ c : C, w (π c) c := by
    simp only [placementEvent, prefixPerms, Finset.sum_filter]
    apply Fintype.sum_equiv e
    intro σ
    simp [e, p, S', assignmentWeight_eq_card_product]
    split_ifs <;> simp_all
  have hfree (u : C) (hu : u ∈ availableLabels s (Equiv.refl C)) :
      τ u ∈ (Finset.univ \ s.image τ) := by
    have hnu : u ∉ s := by simpa [availableLabels] using hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    rintro ⟨c, hc, heq⟩
    exact hnu (τ.injective heq ▸ hc)
  have hpair' : fixedCardComparison s (Equiv.refl C) c₀ p Λ := by
    intro u hu v hv huv c hc hcc
    exact hpair (τ u) (hfree u hu) (τ v) (hfree v hv)
      (fun h => huv (τ.injective h)) c hc hcc
  have hcard : (availableLabels s (Equiv.refl C)).card =
      (Finset.univ \ s.image τ).card := by
    rw [card_availableLabels, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_image_of_injective s τ.injective,
      Fintype.card_congr τ]
  have h := exchange_conditional s (Equiv.refl C) c₀ hc₀ S' p
    (fun u c => hw (τ u) c) Λ hΛ (hmass.symm ▸ htotal) hpair'
  rw [hevent, hmass, hcard] at h
  simpa [S'] using h

/-- `lem:exchange` without conditioning, literally for two equal-sized
finite card and position types and their actual bijections. -/
theorem exchange_bijections
    (hcard : Fintype.card C = Fintype.card F)
    (c₀ : C) (S : Finset F) (w : F → C → ℝ)
    (hw : ∀ u c, 0 ≤ w u c) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (htotal : 0 < ∑ π : C ≃ F, ∏ c : C, w (π c) c)
    (hpair : ∀ u v c, u ≠ v → c ≠ c₀ →
      w u c₀ * w v c ≤ Λ * (w v c₀ * w u c)) :
    (∑ π ∈ (Finset.univ.filter fun π : C ≃ F => π c₀ ∈ S),
        ∏ c : C, w (π c) c) /
      (∑ π : C ≃ F, ∏ c : C, w (π c) c) ≤
      Λ * S.card / Fintype.card F := by
  let τ : C ≃ F := Fintype.equivOfCardEq hcard
  have htotal' : 0 < ∑ π ∈ (Finset.univ.filter fun π : C ≃ F =>
      ∀ c ∈ (∅ : Finset C), π c = τ c), ∏ c : C, w (π c) c := by
    simpa using htotal
  have hpair' : ∀ u ∈ (Finset.univ \ (∅ : Finset C).image τ),
      ∀ v ∈ (Finset.univ \ (∅ : Finset C).image τ), u ≠ v →
      ∀ c, c ∉ (∅ : Finset C) → c ≠ c₀ →
        w u c₀ * w v c ≤ Λ * (w v c₀ * w u c) := by
    intro u hu v hv huv c hc hcc
    exact hpair u v c huv hcc
  simpa using exchange_bijections_conditional ∅ τ c₀ (by simp) S w hw Λ hΛ htotal' hpair'

end SeparateTypes

#print axioms exchange_conditional_atom
#print axioms exchange_conditional
#print axioms exchange
#print axioms exchange_bijections_conditional
#print axioms exchange_bijections

end

end LambertDigits.Resonance.Geometry.Converse
