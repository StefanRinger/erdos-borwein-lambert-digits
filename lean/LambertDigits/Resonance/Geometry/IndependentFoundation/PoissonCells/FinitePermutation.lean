import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PoissonCells.PoissonSwap
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# A finite weighted permutation model for swap pivots

Ranks and labels are elements of one finite type. A permutation assigns a
label to each rank. The prefix constraints are concrete equalities, and a
label transposition is an explicit involution preserving those constraints
when both labels remain available. The resulting fiber bijection proves an
atom bound for the normalized weighted permutation law.

The atom bound is not an assumption. Its only weight input is the local
two-label comparison, later instantiated with the actual Poisson product
weights from `PoissonSwap`.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

open Finset

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def prefixPerms (s : Finset α) (τ : Equiv.Perm α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun σ => ∀ i ∈ s, σ i = τ i

def availableLabels (s : Finset α) (τ : Equiv.Perm α) : Finset α :=
  Finset.univ \ s.image τ

def rankFiber (s : Finset α) (τ : Equiv.Perm α) (r u : α) :
    Finset (Equiv.Perm α) := (prefixPerms s τ).filter fun σ => σ r = u

def swapLabels (u v : α) (σ : Equiv.Perm α) : Equiv.Perm α :=
  σ.trans (Equiv.swap u v)

@[simp] lemma mem_prefixPerms (s : Finset α) (τ σ : Equiv.Perm α) :
    σ ∈ prefixPerms s τ ↔ ∀ i ∈ s, σ i = τ i := by simp [prefixPerms]

@[simp] lemma mem_availableLabels (s : Finset α) (τ : Equiv.Perm α) (u : α) :
    u ∈ availableLabels s τ ↔ u ∉ s.image τ := by simp [availableLabels]

@[simp] lemma self_mem_prefixPerms (s : Finset α) (τ : Equiv.Perm α) :
    τ ∈ prefixPerms s τ := by simp

omit [Fintype α] in
@[simp] lemma swapLabels_apply (u v : α) (σ : Equiv.Perm α) (r : α) :
    swapLabels u v σ r = Equiv.swap u v (σ r) := rfl

omit [Fintype α] in
@[simp] lemma swapLabels_involutive (u v : α) (σ : Equiv.Perm α) :
    swapLabels u v (swapLabels u v σ) = σ := by
  ext r
  simp

omit [Fintype α] in
lemma swapLabels_injective (u v : α) : Function.Injective (swapLabels u v) :=
  Function.LeftInverse.injective (fun σ => swapLabels_involutive u v σ)

lemma available_ne_prefix_image {s : Finset α} {τ : Equiv.Perm α} {u i : α}
    (hu : u ∈ availableLabels s τ) (hi : i ∈ s) : τ i ≠ u := by
  intro heq
  exact (mem_availableLabels s τ u).mp hu (heq ▸ Finset.mem_image_of_mem τ hi)

/-- Every remaining rank is assigned an available label in every prefix fiber. -/
lemma rank_mem_available {s : Finset α} {τ σ : Equiv.Perm α} {r : α}
    (hr : r ∉ s) (hσ : σ ∈ prefixPerms s τ) :
    σ r ∈ availableLabels s τ := by
  rw [mem_availableLabels]
  intro hmem
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
  have hsame : σ i = σ r := (mem_prefixPerms s τ σ).mp hσ i hi |>.trans heq
  exact hr (σ.injective hsame ▸ hi)

lemma availableLabels_nonempty {s : Finset α} {τ : Equiv.Perm α} {r : α}
    (hr : r ∉ s) : (availableLabels s τ).Nonempty :=
  ⟨τ r, rank_mem_available hr (self_mem_prefixPerms s τ)⟩

lemma card_availableLabels (s : Finset α) (τ : Equiv.Perm α) :
    (availableLabels s τ).card = Fintype.card α - s.card := by
  rw [availableLabels, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_image_of_injective s τ.injective]

/-- An available-label transposition preserves all recorded prefix equalities. -/
lemma swapLabels_mem_prefix {s : Finset α} {τ σ : Equiv.Perm α} {u v : α}
    (hu : u ∈ availableLabels s τ) (hv : v ∈ availableLabels s τ)
    (hσ : σ ∈ prefixPerms s τ) : swapLabels u v σ ∈ prefixPerms s τ := by
  rw [mem_prefixPerms]
  intro i hi
  rw [swapLabels_apply, (mem_prefixPerms s τ σ).mp hσ i hi]
  exact Equiv.swap_apply_of_ne_of_ne
    (available_ne_prefix_image hu hi) (available_ne_prefix_image hv hi)

/-- The same concrete involution carries the rank-`u` fiber onto the rank-`v` fiber. -/
lemma swapLabels_mem_rankFiber {s : Finset α} {τ σ : Equiv.Perm α} {r u v : α}
    (hu : u ∈ availableLabels s τ) (hv : v ∈ availableLabels s τ)
    (hσ : σ ∈ rankFiber s τ r u) :
    swapLabels u v σ ∈ rankFiber s τ r v := by
  obtain ⟨hpre, hval⟩ := Finset.mem_filter.mp hσ
  exact Finset.mem_filter.mpr ⟨swapLabels_mem_prefix hu hv hpre,
    by simp [hval]⟩

lemma sum_swapLabels_rankFiber (s : Finset α) (τ : Equiv.Perm α) (r u v : α)
    (hu : u ∈ availableLabels s τ) (hv : v ∈ availableLabels s τ)
    (w : Equiv.Perm α → ℝ) :
    (∑ σ ∈ rankFiber s τ r u, w (swapLabels u v σ)) =
      ∑ σ ∈ rankFiber s τ r v, w σ := by
  refine Finset.sum_bij (fun σ _ => swapLabels u v σ)
    (fun σ hσ => swapLabels_mem_rankFiber hu hv hσ)
    (fun σ _ σ' _ h => swapLabels_injective u v h) ?_ (fun _ _ => rfl)
  intro σ hσ
  refine ⟨swapLabels u v σ, ?_, swapLabels_involutive u v σ⟩
  have h := swapLabels_mem_rankFiber hv hu hσ
  simpa [swapLabels, Equiv.swap_comm] using h

lemma sum_rankFibers (s : Finset α) (τ : Equiv.Perm α) (r : α) (hr : r ∉ s)
    (w : Equiv.Perm α → ℝ) :
    (∑ u ∈ availableLabels s τ, ∑ σ ∈ rankFiber s τ r u, w σ) =
      ∑ σ ∈ prefixPerms s τ, w σ := by
  exact Finset.sum_fiberwise_of_maps_to
    (fun σ hσ => rank_mem_available hr hσ) w

/-- The local likelihood comparison gives the corresponding comparison of entire fibers. -/
lemma rankFiber_mass_le (s : Finset α) (τ : Equiv.Perm α) (r u v : α)
    (hu : u ∈ availableLabels s τ) (hv : v ∈ availableLabels s τ)
    (w : Equiv.Perm α → ℝ) (C : ℝ)
    (hswap : ∀ σ ∈ prefixPerms s τ, w σ ≤ C * w (swapLabels u v σ)) :
    (∑ σ ∈ rankFiber s τ r u, w σ) ≤
      C * ∑ σ ∈ rankFiber s τ r v, w σ := by
  calc
    (∑ σ ∈ rankFiber s τ r u, w σ)
        ≤ ∑ σ ∈ rankFiber s τ r u, C * w (swapLabels u v σ) :=
      Finset.sum_le_sum fun σ hσ => hswap σ (Finset.mem_filter.mp hσ).1
    _ = C * ∑ σ ∈ rankFiber s τ r v, w σ := by
      rw [← Finset.mul_sum, sum_swapLabels_rankFiber s τ r u v hu hv]

/-- The finite normalized atom bound is derived by summing all available-label fibers. -/
theorem rankFiber_probability_le (s : Finset α) (τ : Equiv.Perm α) (r : α)
    (hr : r ∉ s) (u : α) (hu : u ∈ availableLabels s τ)
    (w : Equiv.Perm α → ℝ) (C : ℝ)
    (htotal : 0 < ∑ σ ∈ prefixPerms s τ, w σ)
    (hswap : ∀ v ∈ availableLabels s τ, ∀ σ ∈ prefixPerms s τ,
      w σ ≤ C * w (swapLabels u v σ)) :
    (∑ σ ∈ rankFiber s τ r u, w σ) /
        (∑ σ ∈ prefixPerms s τ, w σ) ≤ C / (availableLabels s τ).card := by
  have hcard : (0 : ℝ) < (availableLabels s τ).card := by
    exact_mod_cast Finset.card_pos.mpr (availableLabels_nonempty (τ := τ) hr)
  apply (div_le_div_iff₀ htotal hcard).mpr
  calc
    (∑ σ ∈ rankFiber s τ r u, w σ) * (availableLabels s τ).card
        = ∑ v ∈ availableLabels s τ, ∑ σ ∈ rankFiber s τ r u, w σ := by
      simp [mul_comm]
    _ ≤ ∑ v ∈ availableLabels s τ, C * ∑ σ ∈ rankFiber s τ r v, w σ :=
      Finset.sum_le_sum fun v hv => rankFiber_mass_le s τ r u v hu hv w C (hswap v hv)
    _ = C * ∑ σ ∈ prefixPerms s τ, w σ := by
      rw [← Finset.mul_sum, sum_rankFibers s τ r hr w]

/-- Product of genuine coordinate weights after assigning the rank tokens to labels. -/
def assignmentWeight (p : α → α → ℝ) (σ : Equiv.Perm α) : ℝ :=
  ∏ u : α, p u (σ.symm u)

omit [DecidableEq α] in
lemma assignmentWeight_nonneg (p : α → α → ℝ) (hp : ∀ u r, 0 ≤ p u r)
    (σ : Equiv.Perm α) : 0 ≤ assignmentWeight p σ :=
  Finset.prod_nonneg fun u _ => hp u (σ.symm u)

omit [DecidableEq α] in
lemma assignmentWeight_pos (p : α → α → ℝ) (hp : ∀ u r, 0 < p u r)
    (σ : Equiv.Perm α) : 0 < assignmentWeight p σ :=
  Finset.prod_pos fun u _ => hp u (σ.symm u)

omit [Fintype α] in
@[simp] lemma swapLabels_symm_apply (u v : α) (σ : Equiv.Perm α) (r : α) :
    (swapLabels u v σ).symm r = σ.symm (Equiv.swap u v r) := rfl

/-- Only the two exchanged labels change in the product; every other factor cancels. -/
theorem assignmentWeight_swap_le (p : α → α → ℝ) (hp : ∀ u r, 0 ≤ p u r)
    (C : ℝ) (hC : 1 ≤ C)
    (hpair : ∀ u v r t, p u r * p v t ≤ C * (p u t * p v r))
    (u v : α) (σ : Equiv.Perm α) :
    assignmentWeight p σ ≤ C * assignmentWeight p (swapLabels u v σ) := by
  by_cases huv : u = v
  · subst v
    have hself : swapLabels u u σ = σ := by ext i; simp [swapLabels]
    rw [hself]
    exact le_mul_of_one_le_left (assignmentWeight_nonneg p hp σ) hC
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
          ≤ (C * (p u (σ.symm v) * p v (σ.symm u))) *
              (∏ j ∈ ({u, v} : Finset α)ᶜ, p j (σ.symm j)) :=
        mul_le_mul_of_nonneg_right (hpair u v (σ.symm u) (σ.symm v))
          (Finset.prod_nonneg fun j hj => hp j (σ.symm j))
      _ = C * ((p u (σ.symm v) * p v (σ.symm u)) *
          (∏ j ∈ ({u, v} : Finset α)ᶜ, p j (σ.symm j))) := by ring

lemma prefix_assignmentWeight_pos (s : Finset α) (τ : Equiv.Perm α)
    (p : α → α → ℝ) (hp : ∀ u r, 0 < p u r) :
    0 < ∑ σ ∈ prefixPerms s τ, assignmentWeight p σ := by
  exact (assignmentWeight_pos p hp τ).trans_le
    (Finset.single_le_sum (fun σ hσ => assignmentWeight_nonneg p (fun u r => (hp u r).le) σ)
      (self_mem_prefixPerms s τ))

/-- The concrete product-weight model has the claimed conditional rank atom bound. -/
theorem assignment_rank_probability_le
    (s : Finset α) (τ : Equiv.Perm α) (r : α) (hr : r ∉ s)
    (u : α) (hu : u ∈ availableLabels s τ)
    (p : α → α → ℝ) (hp : ∀ u r, 0 < p u r) (C : ℝ) (hC : 1 ≤ C)
    (hpair : ∀ u v r t, p u r * p v t ≤ C * (p u t * p v r)) :
    (∑ σ ∈ rankFiber s τ r u, assignmentWeight p σ) /
        (∑ σ ∈ prefixPerms s τ, assignmentWeight p σ) ≤
      C / (availableLabels s τ).card := by
  exact rankFiber_probability_le s τ r hr u hu (assignmentWeight p) C
    (prefix_assignmentWeight_pos s τ p hp)
    (fun v hv σ hσ => assignmentWeight_swap_le p (fun u r => (hp u r).le) C hC hpair u v σ)

def wordFiber {β : Type*} [DecidableEq β] (s : Finset α) (τ : Equiv.Perm α)
    (r : α) (code : α → β) (b : β) : Finset (Equiv.Perm α) :=
  (prefixPerms s τ).filter fun σ => code (σ r) = b

/-- An injective code on the available labels inherits the rank atom bound. -/
theorem wordFiber_probability_le {β : Type*} [DecidableEq β]
    (s : Finset α) (τ : Equiv.Perm α) (r : α) (hr : r ∉ s)
    (code : α → β) (hcode : ∀ u ∈ availableLabels s τ,
      ∀ v ∈ availableLabels s τ, code u = code v → u = v)
    (w : Equiv.Perm α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (htotal : 0 < ∑ σ ∈ prefixPerms s τ, w σ)
    (hswap : ∀ u ∈ availableLabels s τ, ∀ v ∈ availableLabels s τ,
      ∀ σ ∈ prefixPerms s τ, w σ ≤ C * w (swapLabels u v σ)) (b : β) :
    (∑ σ ∈ wordFiber s τ r code b, w σ) /
        (∑ σ ∈ prefixPerms s τ, w σ) ≤ C / (availableLabels s τ).card := by
  rcases (wordFiber s τ r code b).eq_empty_or_nonempty with hempty | hnonempty
  · rw [hempty, Finset.sum_empty, zero_div]
    exact div_nonneg hC (Nat.cast_nonneg _)
  · obtain ⟨σ₀, hσ₀⟩ := hnonempty
    obtain ⟨hpre₀, hval₀⟩ := Finset.mem_filter.mp hσ₀
    have hu : σ₀ r ∈ availableLabels s τ := rank_mem_available hr hpre₀
    have hfiber : wordFiber s τ r code b = rankFiber s τ r (σ₀ r) := by
      ext σ
      constructor
      · intro hσ
        obtain ⟨hpre, hval⟩ := Finset.mem_filter.mp hσ
        exact Finset.mem_filter.mpr ⟨hpre,
          hcode (σ r) (rank_mem_available hr hpre) (σ₀ r) hu (hval.trans hval₀.symm)⟩
      · intro hσ
        obtain ⟨hpre, hval⟩ := Finset.mem_filter.mp hσ
        exact Finset.mem_filter.mpr ⟨hpre, by rw [hval]; exact hval₀⟩
    rw [hfiber]
    exact rankFiber_probability_le s τ r hr (σ₀ r) hu w C htotal (hswap (σ₀ r) hu)

end

end LambertDigits.Digits.Foundation.PoissonCells
