import LambertDigits.Partial.OriginalCollisionUpper
import LambertDigits.Collision.GlobalMertens

/-! # Exact upper-source boundary for original positive-gap Fourier sums

The marks, exponent, slope and real source interval are literal.
Each positive gap b loses at most b sources at the right boundary.
This supplements the one-sided upper route; it does not change it.
-/

noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical BigOperators Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
the actual right source endpoint costs at most b points at gap b.
-/
theorem originalShortBoundaryLe (r R γ a M b : ℕ) :
    (originalShortSources d r R γ (Ioc a M) b).card ≤
      ((originalShortSources d r R γ (Ioc a M) b).filter
        (fun n => n + b ∈ Ioc a M)).card + b := by
  let T := originalShortSources d r R γ (Ioc a M) b
  have hbad : (T.filter (fun n => n + b ∉ Ioc a M)).card ≤ b := by
    have hsub : T.filter (fun n => n + b ∉ Ioc a M) ⊆ Ioc (M - b) M := by
      intro n hn
      simp only [T, originalShortSources, mem_filter, mem_Ioc] at hn ⊢
      omega
    exact (card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
  have hs := card_filter_add_card_filter_not (s := T) (fun n => n + b ∈ Ioc a M)
  change T.card ≤ (T.filter (fun n => n + b ∈ Ioc a M)).card + b
  omega

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
valid original short sources inject into the actual unordered pair set.
-/
theorem originalShortInsideCardLePairs (r R γ : ℕ) (S : Finset ℕ) (K : ℕ) :
    (∑ b ∈ Icc 1 K, ((originalShortSources d r R γ S b).filter
      (fun n => n + b ∈ S)).card) ≤ (originalPairSet d r R γ S).card := by
  let candidates := ((Icc 1 K) ×ˢ S).filter (fun p =>
    originalClass d r R γ p.2 ∧ originalClass d r R γ (p.2 + p.1) ∧
      (d.exponent (p.2 + p.1) : ℤ) - d.exponent p.2 = (r : ℤ) * p.1 ∧
        p.2 + p.1 ∈ S)
  have hc : candidates.card =
      ∑ b ∈ Icc 1 K, ((originalShortSources d r R γ S b).filter
        (fun n => n + b ∈ S)).card := by
    simp only [candidates, originalShortSources, filter_filter, card_filter, sum_product]
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro n hn
    congr 1
    apply propext
    tauto
  rw [← hc]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2, p.2 + p.1))
  · intro p hp
    obtain ⟨hpS, hP, hP', heq, hright⟩ := mem_filter.mp hp
    have hb := (mem_Icc.mp (mem_product.mp hpS).1).1
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨(mem_product.mp hpS).2, hright⟩, ?_⟩
    apply (originalPairIff d r R γ _ _).mpr
    refine ⟨by change p.2 < p.2 + p.1; omega, hP, hP', ?_⟩
    change (d.exponent (p.2 + p.1) : ℤ) - d.exponent p.2 =
      (r : ℤ) * ((p.2 + p.1 : ℕ) - (p.2 : ℤ))
    push_cast
    simpa only [add_sub_cancel_left] using heq
  · intro p hp q hq hpq
    have hfirst := congrArg Prod.fst hpq
    have hsecond := congrArg Prod.snd hpq
    change p.2 = q.2 at hfirst
    change p.2 + p.1 = q.2 + q.1 at hsecond
    exact Prod.ext (by omega) hfirst

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
all positive short gaps cost at most K squared actual endpoint sources.
-/
theorem originalShortSourcesSumLePairs (r R γ a M K : ℕ) :
    (∑ b ∈ Icc 1 K, (originalShortSources d r R γ (Ioc a M) b).card) ≤
      (originalPairSet d r R γ (Ioc a M)).card + K ^ 2 := by
  calc
    _ ≤ ∑ b ∈ Icc 1 K,
        (((originalShortSources d r R γ (Ioc a M) b).filter
          (fun n => n + b ∈ Ioc a M)).card + b) :=
      sum_le_sum fun b hb => originalShortBoundaryLe d r R γ a M b
    _ = (∑ b ∈ Icc 1 K, ((originalShortSources d r R γ (Ioc a M) b).filter
        (fun n => n + b ∈ Ioc a M)).card) + ∑ b ∈ Icc 1 K, b := sum_add_distrib
    _ ≤ (originalPairSet d r R γ (Ioc a M)).card + ∑ b ∈ Icc 1 K, K :=
      Nat.add_le_add (originalShortInsideCardLePairs d r R γ (Ioc a M) K)
        (sum_le_sum fun b hb => (mem_Icc.mp hb).2)
    _ = _ := by simp [pow_two]

end LambertDigits.Partial
