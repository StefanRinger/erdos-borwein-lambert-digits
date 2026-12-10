import LambertDigits.Primes.ShortSums.Assumptions
import LambertDigits.Primes.ShortSums.PowerSumsNewton

/-! Trivial global counting and the complete base case s=k. -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Primes.ShortSums

/-- Equal multisets of finite tuples give a permutation even
with repetitions. Equicardinality of the value fibers replaces injectivity. -/
theorem exists_perm_of_multiset_map_eq {α β : Type*} [Fintype α]
    (x y : α → β) (h : Finset.univ.val.map x = Finset.univ.val.map y) :
    ∃ σ : Equiv.Perm α, ∀ i, y i = x (σ i) := by
  classical
  have hcard (v : β) : Fintype.card {i // y i = v} = Fintype.card {i // x i = v} := by
    have hc := congrArg (Multiset.count v) h
    simpa only [Multiset.count_map, ← Finset.filter_val, Finset.card_val,
      Fintype.card_subtype, eq_comm (a := v)] using hc.symm
  let e (v : β) : {i // y i = v} ≃ {i // x i = v} := Fintype.equivOfCardEq (hcard v)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

/-- The basis case has no nonsingularity condition: repeated coordinates
are handled by the preceding fiber permutation. -/
theorem exists_perm_of_equal_first_moments (k N : ℕ) (x y : Fin k → Fin N)
    (h : ∀ j ∈ Finset.Icc 1 k,
      (∑ i : Fin k, ((x i).val + 1) ^ j) = ∑ i : Fin k, ((y i).val + 1) ^ j) :
    ∃ σ : Equiv.Perm (Fin k), y = fun i => x (σ i) := by
  let xx : Fin k → ℤ := fun i => (x i).val + 1
  let yy : Fin k → ℤ := fun i => (y i).val + 1
  have hm := multiset_eq_of_powerSums_eq xx yy
    (fun j hj _ => by exact_mod_cast (show j ≠ 0 by omega))
    (fun j hj hjk => by
      have hh := h j (Finset.mem_Icc.mpr ⟨hj, hjk⟩)
      dsimp [xx, yy]
      exact_mod_cast hh)
  obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_map_eq xx yy hm
  refine ⟨σ, funext fun i => ?_⟩
  apply Fin.ext
  have hi := hσ i
  dsimp [xx, yy] at hi
  exact_mod_cast (by linarith : ((y i).val : ℤ) = ((x (σ i)).val : ℤ))

theorem vinogradovCount_le_trivial (s k N : ℕ) :
    vinogradovCount s k N ≤ N ^ (2 * s) := by
  unfold vinogradovCount
  calc
    _ ≤ (Finset.univ : Finset ((Fin s → Fin N) × (Fin s → Fin N))).card :=
      Finset.card_filter_le _ _
    _ = _ := by simp [← pow_add]; congr 1; omega

/-- Full classical base case, uniform in k and N. -/
theorem vinogradovCount_self_le (k N : ℕ) :
    vinogradovCount k k N ≤ k.factorial * N ^ k := by
  classical
  let pred : ((Fin k → Fin N) × (Fin k → Fin N)) → Prop := fun xy =>
    ∀ j ∈ Finset.Icc 1 k,
      (∑ i : Fin k, ((xy.1 i).val + 1) ^ j) = ∑ i : Fin k, ((xy.2 i).val + 1) ^ j
  let s : Finset ((Fin k → Fin N) × (Fin k → Fin N)) := Finset.univ.filter pred
  have hfiber (x : Fin k → Fin N) : (s.filter fun xy => xy.1 = x).card ≤ k.factorial := by
    let orbit : Finset ((Fin k → Fin N) × (Fin k → Fin N)) :=
      Finset.univ.image fun σ : Equiv.Perm (Fin k) => (x, fun i => x (σ i))
    have hsub : (s.filter fun xy => xy.1 = x) ⊆ orbit := by
      rintro ⟨x', y⟩ hxy
      obtain ⟨hxy, hx⟩ := Finset.mem_filter.mp hxy
      dsimp only at hx
      subst x'
      obtain ⟨σ, hσ⟩ := exists_perm_of_equal_first_moments k N x y
        (show pred (x, y) from (Finset.mem_filter.mp hxy).2)
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, by simp only [hσ]⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (by simp [Fintype.card_perm]))
  calc
    vinogradovCount k k N = s.card := by simp only [vinogradovCount, s, pred]
    _ = ∑ x : Fin k → Fin N, (s.filter fun xy => xy.1 = x).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _x : Fin k → Fin N, k.factorial := Finset.sum_le_sum fun x _ => hfiber x
    _ = _ := by simp [Nat.mul_comm]

#print axioms exists_perm_of_equal_first_moments
#print axioms vinogradovCount_le_trivial
#print axioms vinogradovCount_self_le
end LambertDigits.Primes.ShortSums
