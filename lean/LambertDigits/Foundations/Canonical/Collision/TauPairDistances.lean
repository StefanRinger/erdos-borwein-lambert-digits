import LambertDigits.Collision.PairDistances
import LambertDigits.Foundations.Canonical.Collision.DistantPairsTau

/-! exact marked pair distances and source-boundary error ≤ H²/u. -/

noncomputable section
open Finset LambertDigits.Digits.Laws
open scoped BigOperators Classical

namespace LambertDigits.Collision

def markedSources (R : ℕ) (γ : OddResidue R) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun n => markU n % 2 ^ R = γ.val.val)

def fullTauPairSources (R : ℕ) (γ : OddResidue R) (a M b : ℕ) : Finset ℕ :=
  (Ioc a M).filter fun n => hTau n = hTau (n + b) ∧
    markU n % 2 ^ R = γ.val.val ∧ markU (n + b) % 2 ^ R = γ.val.val

theorem tau_pair_partition (R : ℕ) (γ : OddResidue R) (S : Finset ℕ) (K : ℕ) :
    (LambertDigits.Sieve.Shared.tauCollisionPairs R γ S).card =
      (nearPairs hTau (markedSources R γ S) K).card + (farPairsTau R γ S K).card := by
  have hs := card_filter_add_card_filter_not (s := LambertDigits.Sieve.Shared.tauCollisionPairs R γ S)
    (fun p => p.2 - p.1 ≤ K)
  have hn : (LambertDigits.Sieve.Shared.tauCollisionPairs R γ S).filter (fun p => p.2 - p.1 ≤ K) =
      nearPairs hTau (markedSources R γ S) K := by
    ext p
    simp [LambertDigits.Sieve.Shared.tauCollisionPairs, nearPairs, markedSources,
      and_assoc, and_left_comm, and_comm]
  have hf : (LambertDigits.Sieve.Shared.tauCollisionPairs R γ S).filter (fun p => ¬p.2 - p.1 ≤ K) =
      farPairsTau R γ S K := by simp only [farPairsTau, not_le]
  rw [hn, hf] at hs
  exact hs.symm

theorem tau_pair_sources_subset_full (R : ℕ) (γ : OddResidue R) (a M b : ℕ) :
    pairSources hTau (markedSources R γ (Ioc a M)) b ⊆ fullTauPairSources R γ a M b := by
  intro n hn
  simp only [pairSources, markedSources, fullTauPairSources, mem_filter] at hn ⊢
  exact ⟨hn.1.1, hn.2.2, hn.1.2, hn.2.1.2⟩

theorem full_tau_pair_sources_card_le (R : ℕ) (γ : OddResidue R) (a M b : ℕ) :
    (fullTauPairSources R γ a M b).card ≤
      (pairSources hTau (markedSources R γ (Ioc a M)) b).card + b := by
  let T := fullTauPairSources R γ a M b
  have hgood : T.filter (fun n => n + b ∈ Ioc a M) =
      pairSources hTau (markedSources R γ (Ioc a M)) b := by
    ext n
    simp [T, fullTauPairSources, pairSources, markedSources,
      and_assoc, and_left_comm, and_comm]
  have hbad : (T.filter (fun n => ¬n + b ∈ Ioc a M)).card ≤ b := by
    have hsub : T.filter (fun n => ¬n + b ∈ Ioc a M) ⊆ Ioc (M - b) M := by
      intro n hn
      simp only [T, fullTauPairSources, mem_filter, mem_Ioc] at hn ⊢
      omega
    exact (card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
  have hs := card_filter_add_card_filter_not (s := T) (fun n => n + b ∈ Ioc a M)
  rw [hgood] at hs
  change T.card ≤ _
  omega

theorem sum_full_tau_pair_sources_bounds (R : ℕ) (γ : OddResidue R) (a M K : ℕ) :
    (∑ b ∈ Icc 1 K, (pairSources hTau (markedSources R γ (Ioc a M)) b).card) ≤
        ∑ b ∈ Icc 1 K, (fullTauPairSources R γ a M b).card ∧
    (∑ b ∈ Icc 1 K, (fullTauPairSources R γ a M b).card) ≤
      (∑ b ∈ Icc 1 K, (pairSources hTau (markedSources R γ (Ioc a M)) b).card) + K ^ 2 := by
  constructor
  · exact sum_le_sum fun b _ => card_le_card (tau_pair_sources_subset_full R γ a M b)
  · calc
      _ ≤ ∑ b ∈ Icc 1 K, ((pairSources hTau (markedSources R γ (Ioc a M)) b).card + b) :=
        sum_le_sum fun b _ => full_tau_pair_sources_card_le R γ a M b
      _ = (∑ b ∈ Icc 1 K, (pairSources hTau (markedSources R γ (Ioc a M)) b).card) +
          ∑ b ∈ Icc 1 K, b := sum_add_distrib
      _ ≤ _ := by
        apply Nat.add_le_add_left
        calc
          (∑ b ∈ Icc 1 K, b) ≤ ∑ _b ∈ Icc 1 K, K :=
            sum_le_sum fun b hb => (mem_Icc.mp hb).2
          _ = K ^ 2 := by simp [pow_two]

def fullTauShortSum (R : ℕ) (γ : OddResidue R) (X u : ℝ) : ℝ :=
  (∑ b ∈ Icc 1 (H X), ((fullTauPairSources R γ ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ)) / u

theorem ctau_sub_full_tau_short_sum (R : ℕ) (γ : OddResidue R) {X u : ℝ} (hu : 0 < u) :
    |LambertDigits.Sieve.Shared.Ctau R γ u - fullTauShortSum R γ X u| ≤
      farTau R γ X u + (H X : ℝ) ^ 2 / u := by
  have hpart := tau_pair_partition R γ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)
  rw [near_pairs_card] at hpart
  have hb := sum_full_tau_pair_sources_bounds R γ ⌊u⌋₊ ⌊2 * u⌋₊ (H X)
  have hpartR : ((LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).card : ℝ) =
      (∑ b ∈ Icc 1 (H X),
        ((pairSources hTau (markedSources R γ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)) b).card : ℝ)) +
        ((farPairsTau R γ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)).card : ℝ) := by exact_mod_cast hpart
  have hlo : (∑ b ∈ Icc 1 (H X),
      ((pairSources hTau (markedSources R γ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)) b).card : ℝ)) ≤
      ∑ b ∈ Icc 1 (H X), ((fullTauPairSources R γ ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ) := by
    exact_mod_cast hb.1
  have hhi : (∑ b ∈ Icc 1 (H X), ((fullTauPairSources R γ ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ)) ≤
      (∑ b ∈ Icc 1 (H X),
        ((pairSources hTau (markedSources R γ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)) b).card : ℝ)) +
        (H X : ℝ) ^ 2 := by exact_mod_cast hb.2
  unfold LambertDigits.Sieve.Shared.Ctau fullTauShortSum farTau
  rw [hpartR]
  rw [← sub_div, abs_div, abs_of_pos hu, ← add_div]
  apply div_le_div_of_nonneg_right _ hu.le
  have hf0 : (0 : ℝ) ≤ ((farPairsTau R γ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)).card : ℝ) :=
    Nat.cast_nonneg _
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (H X : ℝ)]

#print axioms ctau_sub_full_tau_short_sum

end LambertDigits.Collision
