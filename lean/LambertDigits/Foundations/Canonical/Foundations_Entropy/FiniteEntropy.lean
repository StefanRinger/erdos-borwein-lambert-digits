import LambertDigits.Foundations.Canonical.Foundations_Entropy.CrossEntropyFramework
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite entropy tools for the framework

The source may have infinite discrete support. Only the observed ranges
are finite. Every statement uses entropy in bits from the framework data module;
transport to the established finite-sample theory explicitly includes
the factor `log 2`.
-/

open Finset Real
open scoped Classical

noncomputable section

namespace LambertDigits.Foundations.Entropy

open LambertDigits.Digits.Foundation.EntropyTransfer

/-- Observations of a finite encoding: exact transport of framework
entropy to the existing finite-sample entropy in nats. -/
theorem observation_entropy {Ω ι α : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (T : Ω → ι) (f : ι → α) :
    discreteEntropyBit p (fun ω => f (T ω)) =
      (finiteObservableSample p hp hs T).H f / log 2 := by
  have hvalue (a : α) : imageMass p (fun ω => f (T ω)) a =
      (finiteObservableSample p hp hs T).law f a := by
    rw [image_mass_eq_weighted_pushforward]
    exact (finiteObservableSample_law hp hs T f a).symm
  have hC : ∀ ω, f (T ω) ∈ (univ : Finset ι).image f :=
    fun ω => mem_image_of_mem f (mem_univ (T ω))
  unfold discreteEntropyBit
  congr 1
  rw [tsum_eq_sum (s := (univ : Finset ι).image f)]
  · change (∑ a ∈ (univ : Finset ι).image f,
        -(imageMass p (fun ω => f (T ω)) a) * log (imageMass p (fun ω => f (T ω)) a)) =
      ∑ a ∈ (univ : Finset ι).image f,
        (finiteObservableSample p hp hs T).law f a *
          (-log ((finiteObservableSample p hp hs T).law f a))
    apply sum_congr rfl
    intro a _
    rw [hvalue]
    ring
  · intro a ha
    rw [image_mass_zero_outside p (fun ω => f (T ω)) _ hC ha]
    simp

/-- Nonnegativity for an actual finite observed range. -/
theorem discrete_entropy_bit_nonneg {Ω α : Type*}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Ω → α) (C : Finset α) (hX : ∀ ω, X ω ∈ C) :
    0 ≤ discreteEntropyBit p X := by
  let T : Ω → ↥C := fun ω => ⟨X ω, hX ω⟩
  have h := observation_entropy hp hs T (fun a => a.val)
  change discreteEntropyBit p X = _ at h
  rw [h]
  exact div_nonneg ((finiteObservableSample p hp hs T).H_nonneg _) (log_pos one_lt_two).le

/-- The known alphabet size bounds entropy in bits. -/
theorem discrete_entropy_bit_le_log_card {Ω α : Type*}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Ω → α) (C : Finset α) (hX : ∀ ω, X ω ∈ C) :
    discreteEntropyBit p X ≤ logb 2 C.card := by
  let T : Ω → ↥C := fun ω => ⟨X ω, hX ω⟩
  have heq := observation_entropy hp hs T (fun a => a.val)
  change discreteEntropyBit p X = _ at heq
  rw [heq, logb]
  apply div_le_div_of_nonneg_right _ (log_pos one_lt_two).le
  exact (finiteObservableSample p hp hs T).H_le_log_card
    (fun a => a.val) C (fun a _ => a.property)

/-- Joint observation does not lose information about the first component. -/
theorem discrete_entropy_bit_le_pair {Ω α β : Type*}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Ω → α) (Y : Ω → β) (C : Finset α) (R : Finset β)
    (hX : ∀ ω, X ω ∈ C) (hY : ∀ ω, Y ω ∈ R) :
    discreteEntropyBit p X ≤ discreteEntropyBit p (fun ω => (X ω, Y ω)) := by
  let T : Ω → ↥C × ↥R := fun ω => (⟨X ω, hX ω⟩, ⟨Y ω, hY ω⟩)
  let S := finiteObservableSample p hp hs T
  have hx := observation_entropy hp hs T (fun a => a.1.val)
  have hxy := observation_entropy hp hs T (fun a => (a.1.val, a.2.val))
  change discreteEntropyBit p X = S.H (fun a => a.1.val) / log 2 at hx
  change discreteEntropyBit p (fun ω => (X ω, Y ω)) =
    S.H (fun a => (a.1.val, a.2.val)) / log 2 at hxy
  rw [hx, hxy]
  apply div_le_div_of_nonneg_right _ (log_pos one_lt_two).le
  apply S.H_le_of_determined
  intro a _ b _ hab
  exact congrArg Prod.fst hab

/-- The reconstruction inequality in exactly the framework's definition. -/
theorem discrete_entropy_bit_recovery {Ω α β : Type*}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Ω → α) (Y : Ω → β) (C : Finset α) (R : Finset β)
    (hX : ∀ ω, X ω ∈ C) (hY : ∀ ω, Y ω ∈ R) :
    discreteEntropyBit p X ≤ discreteEntropyBit p Y + conditionalEntropyBit p X Y := by
  unfold conditionalEntropyBit
  have h := discrete_entropy_bit_le_pair hp hs X Y C R hX hY
  linarith

/-- Pairwise subadditivity on an arbitrary discrete source space. -/
theorem discrete_entropy_bit_pair_le {Ω α β : Type*}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Ω → α) (Y : Ω → β) (C : Finset α) (R : Finset β)
    (hX : ∀ ω, X ω ∈ C) (hY : ∀ ω, Y ω ∈ R) :
    discreteEntropyBit p (fun ω => (X ω, Y ω)) ≤
      discreteEntropyBit p X + discreteEntropyBit p Y := by
  let T : Ω → ↥C × ↥R := fun ω => (⟨X ω, hX ω⟩, ⟨Y ω, hY ω⟩)
  let S := finiteObservableSample p hp hs T
  have hx := observation_entropy hp hs T (fun a => a.1.val)
  have hy := observation_entropy hp hs T (fun a => a.2.val)
  have hxy := observation_entropy hp hs T (fun a => (a.1.val, a.2.val))
  change discreteEntropyBit p X = S.H (fun a => a.1.val) / log 2 at hx
  change discreteEntropyBit p Y = S.H (fun a => a.2.val) / log 2 at hy
  change discreteEntropyBit p (fun ω => (X ω, Y ω)) =
    S.H (fun a => (a.1.val, a.2.val)) / log 2 at hxy
  rw [hx, hy, hxy, ← add_div]
  exact div_le_div_of_nonneg_right
    (S.H_pair_le (fun a => a.1.val) (fun a => a.2.val)) (log_pos one_lt_two).le

/-- The actual error probability of a finite observation is the same
before and after taking its finite pushforward. -/
theorem observation_error_mass {Ω α : Type*} [Fintype α] [DecidableEq α]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (F G : Ω → α) :
    (finiteObservableSample p hp hs (fun ω => (F ω, G ω))).disagreement
      Prod.fst Prod.snd = weightedEventMass p {ω | F ω ≠ G ω} := by
  change (∑ a ∈ (univ : Finset (α × α)).filter (fun a => a.1 ≠ a.2),
    weightedPushforward p (fun ω => (F ω, G ω)) a) = _
  have hfinite := weightedEventMass_fintype
    (weightedPushforward p (fun ω => (F ω, G ω))) {a : α × α | a.1 ≠ a.2}
  simp only [Set.mem_setOf_eq] at hfinite
  rw [← hfinite, weightedEventMass_pushforward hs.summable]
  rfl

/-- Fano comparison for two coupled observed words in the common finite
alphabet. The underlying source space remains arbitrary. -/
theorem discrete_entropy_bit_coupling {Ω α : Type*}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X Y : Ω → α) (C : Finset α) (hX : ∀ ω, X ω ∈ C) (hY : ∀ ω, Y ω ∈ C)
    {δ : ℝ} (hδ : (∑' ω, if X ω ≠ Y ω then p ω else 0) ≤ δ) :
    |discreteEntropyBit p X - discreteEntropyBit p Y| ≤
      1 + δ * logb 2 C.card := by
  let Xf : Ω → ↥C := fun ω => ⟨X ω, hX ω⟩
  let Yf : Ω → ↥C := fun ω => ⟨Y ω, hY ω⟩
  let S := finiteObservableSample p hp hs (fun ω => (Xf ω, Yf ω))
  obtain ⟨a, _⟩ := S.support_nonempty
  letI : Nonempty ↥C := ⟨a.1⟩
  have hd : S.disagreement Prod.fst Prod.snd ≤ δ := by
    rw [observation_error_mass hp hs Xf Yf]
    simpa only [weightedEventMass, Set.indicator_apply, Set.mem_setOf_eq,
      Xf, Yf, ne_eq, Subtype.ext_iff] using hδ
  have h := S.abs_H_sub_le_of_disagreement_le Prod.fst Prod.snd hd
  dsimp only [S] at h
  rw [observable_entropy_nat, observable_entropy_nat] at h
  have hlog : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hdiv := div_le_div_of_nonneg_right h hlog.le
  rw [add_div, div_self hlog.ne', mul_div_assoc, ← logb] at hdiv
  have hx := discrete_entropy_bit_subtype p X C hX
  have hy := discrete_entropy_bit_subtype p Y C hY
  rw [hx, hy, entropy_bit_eq_nat_div_log_two, entropy_bit_eq_nat_div_log_two,
    ← sub_div, abs_div, abs_of_pos hlog]
  simpa only [Fintype.card_coe, Xf, Yf] using hdiv

/-- Finite joint observations are subadditive, also for an arbitrary
finite coordinate type. -/
theorem sample_entropy_pi_le_sum {ι κ α : Type*} [Fintype κ] [DecidableEq α]
    (S : LambertDigits.Digits.Foundation.EntropyTransfer.Sample ι) (X : ι → κ → α) :
    S.H X ≤ ∑ k : κ, S.H (fun i => X i k) := by
  let e := Fintype.equivFin κ
  let Y : ι → Fin (Fintype.card κ) → α := fun i j => X i (e.symm j)
  have hXY : S.H X = S.H Y := by
    apply le_antisymm
    · apply S.H_le_of_determined
      intro i hi j hj h
      funext k
      have hh := congrFun h (e k)
      simpa only [Y, Equiv.symm_apply_apply] using hh
    · apply S.H_le_of_determined
      intro i hi j hj h
      funext k
      exact congrFun h (e.symm k)
  rw [hXY]
  have hsum : (∑ j : Fin (Fintype.card κ), S.H (fun i => X i (e.symm j))) =
      ∑ k : κ, S.H (fun i => X i k) :=
    e.symm.sum_comp (fun k => S.H (fun i => X i k))
  exact (S.H_pi_le_sum Y).trans_eq hsum

/-- Joint names cost at most the sum of their row entropies.
Neither the source nor the original symbol type need be finite. -/
theorem discrete_entropy_bit_pi_le_sum {Ω κ α : Type*} [Fintype κ]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Ω → κ → α) (C : κ → Finset α) (hX : ∀ ω k, X ω k ∈ C k) :
    discreteEntropyBit p X ≤ ∑ k : κ, discreteEntropyBit p (fun ω => X ω k) := by
  let E := Fintype.piFinset C
  let T : Ω → ↥E := fun ω => ⟨X ω, Fintype.mem_piFinset.mpr (hX ω)⟩
  let S := finiteObservableSample p hp hs T
  have hleft := observation_entropy hp hs T (fun a => a.val)
  change discreteEntropyBit p X = S.H (fun a => a.val) / log 2 at hleft
  have hright (k : κ) : discreteEntropyBit p (fun ω => X ω k) =
      S.H (fun a => a.val k) / log 2 :=
    observation_entropy hp hs T (fun a => a.val k)
  rw [hleft]
  simp_rw [hright]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right
    (sample_entropy_pi_le_sum S (fun a => a.val)) (log_pos one_lt_two).le

#print axioms discrete_entropy_bit_pi_le_sum

#print axioms discrete_entropy_bit_le_log_card
#print axioms discrete_entropy_bit_recovery
#print axioms discrete_entropy_bit_pair_le
#print axioms discrete_entropy_bit_coupling

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.discrete_entropy_bit_recovery
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.discrete_entropy_bit_pi_le_sum
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.discrete_entropy_bit_coupling
