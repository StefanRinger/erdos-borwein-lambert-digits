import LambertDigits.Collision.DistantPairs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Positive source gaps and the exact endpoint boundary

Paper 2407–2433. The rearrangement concerns unordered pairs n<m,
so only b=m−n>0 is used. For each gap, the shifted upper source
endpoint costs at most b sources.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Collision

def nearPairs (h : ℕ → ℕ) (S : Finset ℕ) (K : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ h p.1 = h p.2 ∧ p.2 - p.1 ≤ K

def pairSources (h : ℕ → ℕ) (S : Finset ℕ) (b : ℕ) : Finset ℕ :=
  S.filter fun n => n + b ∈ S ∧ h n = h (n + b)

theorem near_pairs_card (h : ℕ → ℕ) (S : Finset ℕ) (K : ℕ) :
    (nearPairs h S K).card = ∑ b ∈ Icc 1 K, (pairSources h S b).card := by
  rw [← card_sigma]
  apply card_bij (fun p _ => (⟨p.2 - p.1, p.1⟩ : (b : ℕ) × ℕ))
  · intro p hp
    simp only [nearPairs, mem_filter, mem_product] at hp
    simp only [mem_sigma, mem_Icc, pairSources, mem_filter]
    have he : p.1 + (p.2 - p.1) = p.2 := by omega
    exact ⟨⟨by omega, hp.2.2.2⟩, hp.1.1, by simpa only [he] using hp.1.2,
      by simpa only [he] using hp.2.2.1⟩
  · intro p hp q hq he
    simp only [nearPairs, mem_filter, mem_product] at hp hq
    have hfst : p.2 - p.1 = q.2 - q.1 := congrArg Sigma.fst he
    have hsnd : p.1 = q.1 := congrArg (fun z : (b : ℕ) × ℕ => z.2) he
    exact Prod.ext hsnd (by omega)
  · intro p hp
    simp only [mem_sigma, mem_Icc, pairSources, mem_filter] at hp
    refine ⟨(p.2, p.2 + p.1), ?_, ?_⟩
    · simp only [nearPairs, mem_filter, mem_product]
      exact ⟨⟨hp.2.1, hp.2.2.1⟩, by omega, hp.2.2.2, by omega⟩
    · simp

theorem minus_pair_partition (S : Finset ℕ) (K : ℕ) :
    (collisionPairsMinus S).card =
      (nearPairs hMinus S K).card + (farPairsMinus S K).card := by
  have hs := card_filter_add_card_filter_not (s := collisionPairsMinus S)
    (fun p => p.2 - p.1 ≤ K)
  have hnear : (collisionPairsMinus S).filter (fun p => p.2 - p.1 ≤ K) =
      nearPairs hMinus S K := by
    ext p
    simp [collisionPairsMinus, nearPairs, and_assoc]
  have hfar : (collisionPairsMinus S).filter (fun p => ¬p.2 - p.1 ≤ K) =
      farPairsMinus S K := by
    simp only [farPairsMinus, not_le]
  rw [hnear, hfar] at hs
  exact hs.symm

def fullPairSources (h : ℕ → ℕ) (a M b : ℕ) : Finset ℕ :=
  (Ioc a M).filter fun n => h n = h (n + b)

theorem pair_sources_subset_full (h : ℕ → ℕ) (a M b : ℕ) :
    pairSources h (Ioc a M) b ⊆ fullPairSources h a M b := by
  intro n hn
  simp only [pairSources, fullPairSources, mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2⟩

/-- No estimated window mass: the finite upper source boundary really
has at most b elements, even for very small windows. -/
theorem full_pair_sources_card_le (h : ℕ → ℕ) (a M b : ℕ) :
    (fullPairSources h a M b).card ≤ (pairSources h (Ioc a M) b).card + b := by
  let T := fullPairSources h a M b
  have hgood : T.filter (fun n => n + b ∈ Ioc a M) = pairSources h (Ioc a M) b := by
    ext n
    simp [T, fullPairSources, pairSources, and_assoc, and_left_comm, and_comm]
  have hbad : (T.filter (fun n => ¬n + b ∈ Ioc a M)).card ≤ b := by
    have hsub : T.filter (fun n => ¬n + b ∈ Ioc a M) ⊆ Ioc (M - b) M := by
      intro n hn
      simp only [T, fullPairSources, mem_filter, mem_Ioc] at hn ⊢
      omega
    exact (card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
  have hs := card_filter_add_card_filter_not (s := T) (fun n => n + b ∈ Ioc a M)
  rw [hgood] at hs
  change T.card ≤ _
  omega

theorem sum_full_pair_sources_bounds (h : ℕ → ℕ) (a M K : ℕ) :
    (∑ b ∈ Icc 1 K, (pairSources h (Ioc a M) b).card) ≤
        ∑ b ∈ Icc 1 K, (fullPairSources h a M b).card ∧
    (∑ b ∈ Icc 1 K, (fullPairSources h a M b).card) ≤
      (∑ b ∈ Icc 1 K, (pairSources h (Ioc a M) b).card) + K ^ 2 := by
  constructor
  · exact sum_le_sum fun b _ => card_le_card (pair_sources_subset_full h a M b)
  · calc
      _ ≤ ∑ b ∈ Icc 1 K, ((pairSources h (Ioc a M) b).card + b) :=
        sum_le_sum fun b _ => full_pair_sources_card_le h a M b
      _ = (∑ b ∈ Icc 1 K, (pairSources h (Ioc a M) b).card) + ∑ b ∈ Icc 1 K, b :=
        sum_add_distrib
      _ ≤ _ := by
        apply Nat.add_le_add_left
        calc
          (∑ b ∈ Icc 1 K, b) ≤ ∑ _b ∈ Icc 1 K, K :=
            sum_le_sum fun b hb => (mem_Icc.mp hb).2
          _ = K ^ 2 := by simp [pow_two]

def fullMinusShortSum (X u : ℝ) : ℝ :=
  (∑ b ∈ Icc 1 (H X), ((fullPairSources hMinus ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ)) / u

/-- The actual collision count differs from the full positive gap sum
only by distant pairs and the explicit boundary H²/u. -/
theorem cminus_sub_full_minus_short_sum {X u : ℝ} (hu : 0 < u) :
    |Cminus u - fullMinusShortSum X u| ≤ farMinus X u + (H X : ℝ) ^ 2 / u := by
  have hpart := minus_pair_partition (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)
  rw [near_pairs_card] at hpart
  have hb := sum_full_pair_sources_bounds hMinus ⌊u⌋₊ ⌊2 * u⌋₊ (H X)
  have hpartR : ((collisionPairsMinus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).card : ℝ) =
      (∑ b ∈ Icc 1 (H X), ((pairSources hMinus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) b).card : ℝ)) +
        ((farPairsMinus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)).card : ℝ) := by
    exact_mod_cast hpart
  have hlo : (∑ b ∈ Icc 1 (H X), ((pairSources hMinus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) b).card : ℝ)) ≤
      ∑ b ∈ Icc 1 (H X), ((fullPairSources hMinus ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ) := by
    exact_mod_cast hb.1
  have hhi : (∑ b ∈ Icc 1 (H X), ((fullPairSources hMinus ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ)) ≤
      (∑ b ∈ Icc 1 (H X), ((pairSources hMinus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) b).card : ℝ)) +
        (H X : ℝ) ^ 2 := by exact_mod_cast hb.2
  unfold Cminus intervalCollisionCountMinus fullMinusShortSum farMinus
  rw [hpartR]
  rw [← sub_div, abs_div, abs_of_pos hu, ← add_div]
  apply div_le_div_of_nonneg_right _ hu.le
  have hf0 : (0 : ℝ) ≤ ((farPairsMinus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)).card : ℝ) :=
    Nat.cast_nonneg _
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (H X : ℝ)]

end LambertDigits.Collision
