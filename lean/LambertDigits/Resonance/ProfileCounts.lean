import LambertDigits.Resonance.Profile
import Mathlib.Tactic.Ring

/-! # Restricted counts and the slope-one specialization -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.Normality.Divergence
open LambertDigits.Profiles.Adaptive
open LambertDigits.Resonance.ZeroBlocks

theorem distinctCount_le_totalCount (Q : Set ℕ) (n : ℕ) :
    distinctCount Q n ≤ totalCount Q n := by
  unfold distinctCount totalCount
  calc
    _ = ∑ _p ∈ n.primeFactors.filter (fun p => p ∈ Q), 1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_filter.mp hp).1
      rw [← Nat.support_factorization] at hp'
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp')

theorem totalCount_mono {Q P : Set ℕ} (hQP : Q ⊆ P) (n : ℕ) :
    totalCount Q n ≤ totalCount P n := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, hQP (mem_filter.mp hp).2⟩
  · intro p _ _
    exact Nat.zero_le _

theorem IsCountOn.le_totalCount {Q P : Set ℕ} {f : ℕ → ℕ}
    (hf : IsCountOn Q f) (hQP : Q ⊆ P) (n : ℕ) :
    f n ≤ totalCount P n := by
  rcases hf with rfl | rfl
  · exact (distinctCount_le_totalCount Q n).trans (totalCount_mono hQP n)
  · exact totalCount_mono hQP n

theorem IsCountOn.squarefree {Q : Set ℕ} {f : ℕ → ℕ} (hf : IsCountOn Q f)
    {n : ℕ} (hn : Squarefree n) : f n = distinctCount Q n := by
  rcases hf with rfl | rfl
  · rfl
  · apply le_antisymm _ (distinctCount_le_totalCount Q n)
    unfold totalCount distinctCount
    calc
      _ ≤ ∑ _p ∈ n.primeFactors.filter (fun p => p ∈ Q), 1 :=
        sum_le_sum (fun p _ => hn.natFactorization_le_one p)
      _ = _ := by simp

private theorem filter_all {Q : Set ℕ} (hQ : ∀ p : ℕ, p.Prime → p ∈ Q) (n : ℕ) :
    n.primeFactors.filter (fun p => p ∈ Q) = n.primeFactors :=
  filter_eq_self.mpr (fun p hp => hQ p (Nat.prime_of_mem_primeFactors hp))

theorem totalCount_all (n : ℕ) :
    totalCount {p : ℕ | p.Prime} n = ArithmeticFunction.cardFactors n := by
  rw [totalCount, filter_all (Q := {p : ℕ | p.Prime}) (fun _ hp => hp)]
  simp only [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]

/-- The slope-one profile used with the divisor function. -/
theorem identityProfile :
    ProfileClass (fun k : ℕ => (k : ℤ)) 0 1 1 (fun _ => 1) := by
  refine ⟨zero_lt_one, le_rfl, Or.inl ?_, fun _ _ => zero_le_one, ?_⟩
  · intro i _ j _ hij
    exact Int.ofNat_le.mpr hij
  · intro v _ i j _ hij _
    have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij.le
    simp only [variation, Int.cast_natCast, abs_of_nonneg (sub_nonneg.mpr h),
      div_one, one_mul]
    constructor <;> linarith

theorem identitySlope :
    ∀ᶠ v : ℕ in atTop, (v : ℝ) ^ ((1 / 2 : ℝ) - 1 / 2) ≤ (1 : ℝ) := by
  simp

end LambertDigits.Resonance.Lattice
