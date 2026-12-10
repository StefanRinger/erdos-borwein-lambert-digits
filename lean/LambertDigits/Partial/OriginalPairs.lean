import LambertDigits.NumberFields.Galois.ResonanceLowerBounds
import LambertDigits.Collision.FourierPairs
import LambertDigits.Collision.SourcesMean
import LambertDigits.Collision.CorrelationIntegrability

/-!
# Original marked pairs and their exact Fourier representation

All classes below use the original integer mark modulo `(c^r)^R` and
all defects use the original exponent.  Short sources retain the left
source interval but drop the right endpoint condition only in an upper
bound.  No proxy height or truncated original mark is introduced.
-/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Collision
open scoped BigOperators Classical Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the literal original class.
-/
def originalClass (r R γ n : ℕ) : Prop :=
  d.unitMark n ≠ 0 ∧ d.unitMark n % ((c ^ r) ^ R : ℕ) = γ

/-- Paper: thm:res-partial (Theorem 3.19(ii)), original pairs on a finite source.
-/
def originalPairSet (r R γ : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => d.IsClassPair r R γ p.1 p.2)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the original short positive-gap sources.
-/
def originalShortSources (r R γ : ℕ) (S : Finset ℕ) (b : ℕ) : Finset ℕ :=
  S.filter (fun n => originalClass d r R γ n ∧ originalClass d r R γ (n + b) ∧
    (d.exponent (n + b) : ℤ) - d.exponent n = (r : ℤ) * b)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), large gaps for the original exponent.
-/
def originalFarPairs (r : ℕ) (S : Finset ℕ) (K : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧
    (d.exponent p.2 : ℤ) - d.exponent p.1 = (r : ℤ) * ((p.2 : ℤ) - p.1) ∧
    K < p.2 - p.1)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), no change of the original pair predicate.
-/
theorem originalPairIff (r R γ n m : ℕ) :
    d.IsClassPair r R γ n m ↔ n < m ∧ originalClass d r R γ n ∧
      originalClass d r R γ m ∧
      (d.exponent m : ℤ) - d.exponent n = (r : ℤ) * ((m : ℤ) - n) := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.IsClassPair, originalClass]
  tauto

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the exact source interval of the original collision.
-/
theorem originalCollisionCountEq (r R γ : ℕ) (u : ℝ) :
    d.collisionCount r R γ u =
      (originalPairSet d r R γ (LambertDigits.Arithmetic.Model.sample u)).card := rfl

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
positive gaps give an upper bound without any endpoint replacement error.
-/
theorem originalPairsShortFar (r R γ : ℕ) (S : Finset ℕ) (K : ℕ) :
    (originalPairSet d r R γ S).card ≤
      (∑ b ∈ Icc 1 K, (originalShortSources d r R γ S b).card) +
        (originalFarPairs d r S K).card := by
  let near := (originalPairSet d r R γ S).filter (fun p => p.2 - p.1 ≤ K)
  let candidates := ((Icc 1 K) ×ˢ S).filter (fun p =>
    originalClass d r R γ p.2 ∧ originalClass d r R γ (p.2 + p.1) ∧
      (d.exponent (p.2 + p.1) : ℤ) - d.exponent p.2 = (r : ℤ) * p.1)
  have hc : candidates.card =
      ∑ b ∈ Icc 1 K, (originalShortSources d r R γ S b).card := by
    simp only [candidates, originalShortSources, card_filter, sum_product]
  have hn : near.card ≤ candidates.card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2 - p.1, p.1))
    · intro p hp
      obtain ⟨hclass, hgap⟩ := mem_filter.mp hp
      obtain ⟨hpS, hpair⟩ := mem_filter.mp hclass
      obtain ⟨hpq, hP, hP', heq⟩ := (originalPairIff d r R γ _ _).mp hpair
      have hrec : p.1 + (p.2 - p.1) = p.2 := Nat.add_sub_of_le hpq.le
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by change 1 ≤ p.2 - p.1; omega, hgap⟩,
        (mem_product.mp hpS).1⟩, ?_⟩
      change originalClass d r R γ p.1 ∧ originalClass d r R γ (p.1 + (p.2 - p.1)) ∧ _
      rw [hrec, Int.natCast_sub hpq.le]
      exact ⟨hP, hP', heq⟩
    · intro p hp q hq hpq
      obtain ⟨hpc, _⟩ := mem_filter.mp hp
      obtain ⟨hqc, _⟩ := mem_filter.mp hq
      have hpord := ((originalPairIff d r R γ _ _).mp (mem_filter.mp hpc).2).1
      have hqord := ((originalPairIff d r R γ _ _).mp (mem_filter.mp hqc).2).1
      have hgap := congrArg Prod.fst hpq
      have hfirst := congrArg Prod.snd hpq
      apply Prod.ext hfirst
      change p.2 - p.1 = q.2 - q.1 at hgap
      change p.1 = q.1 at hfirst
      omega
  have hcover : originalPairSet d r R γ S ⊆ near ∪ originalFarPairs d r S K := by
    intro p hp
    by_cases hgap : p.2 - p.1 ≤ K
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hgap⟩)
    · obtain ⟨hpS, hpair⟩ := mem_filter.mp hp
      obtain ⟨hpq, _, _, heq⟩ := (originalPairIff d r R γ _ _).mp hpair
      exact mem_union_right _ (mem_filter.mpr ⟨hpS, hpq, heq, lt_of_not_ge hgap⟩)
  rw [hc] at hn
  exact ((card_le_card hcover).trans (card_union_le _ _)).trans (Nat.add_le_add_right hn _)

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
the actual normalized collision is bounded by the short positive gaps and actual far pairs.
-/
theorem originalCollisionShortFar (r R γ K : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    d.collision r R γ u ≤
      (∑ b ∈ Icc 1 K, ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) / u +
      ((originalFarPairs d r (LambertDigits.Arithmetic.Model.sample u) K).card : ℝ) / u := by
  have hh : ((originalPairSet d r R γ (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) ≤
      (∑ b ∈ Icc 1 K, ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) +
        ((originalFarPairs d r (LambertDigits.Arithmetic.Model.sample u) K).card : ℝ) := by
    exact_mod_cast originalPairsShortFar d r R γ (LambertDigits.Arithmetic.Model.sample u) K
  simpa only [LambertDigits.NumberFields.Galois.PartiallyActiveData.collision, originalCollisionCountEq,
    add_div] using div_le_div_of_nonneg_right hh hu

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
the original marked exponential mean on the actual source interval.
-/
def originalPairPhaseMean (r R γ b : ℕ) (u θ : ℝ) : ℂ :=
  sourcesMean u (fun n =>
    (if originalClass d r R γ n ∧ originalClass d r R γ (n + b) then 1 else 0) *
      ePhase (θ * (((d.exponent (n + b) : ℤ) - d.exponent n - (r : ℤ) * b : ℤ) : ℝ)))

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
continuity of the original marked source mean.
-/
theorem originalPairPhaseMeanContinuous (r R γ b : ℕ) (u : ℝ) :
    Continuous (originalPairPhaseMean d r R γ b u) := by
  apply Continuous.div_const
  apply continuous_finset_sum
  intro n hn
  exact continuous_const.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
exact Fourier orthogonality for one true positive-gap class.
-/
theorem originalShortSourcesFourier (r R γ b : ℕ) (u : ℝ) :
    (∫ θ, originalPairPhaseMean d r R γ b u θ ∂frequencyMass) =
      ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℂ) / u := by
  let S := (LambertDigits.Arithmetic.Model.sample u).filter (fun n =>
    originalClass d r R γ n ∧ originalClass d r R γ (n + b))
  let v : ℕ → ℤ := fun n => (d.exponent (n + b) : ℤ) - d.exponent n - (r : ℤ) * b
  have hsum (θ : ℝ) : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      (if originalClass d r R γ n ∧ originalClass d r R γ (n + b) then (1 : ℂ) else 0) *
        ePhase (θ * (v n : ℝ))) = ∑ n ∈ S, ePhase (θ * (v n : ℝ)) := by
    simp only [S, sum_filter]
    apply sum_congr rfl
    intro n hn
    split_ifs <;> simp
  have hset : S.filter (fun n => v n = 0) =
      originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b := by
    ext n
    simp only [S, mem_filter, originalShortSources, v, sub_eq_zero]
    tauto
  have hcount := finite_count_fourier S v
  rw [hset] at hcount
  unfold originalPairPhaseMean sourcesMean
  change (∫ θ, (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      (if originalClass d r R γ n ∧ originalClass d r R γ (n + b) then (1 : ℂ) else 0) *
        ePhase (θ * (v n : ℝ))) / (u : ℂ) ∂frequencyMass) = _
  simp_rw [hsum]
  rw [integral_div]
  congr 1
  rw [frequencyMass, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  exact hcount.symm

end LambertDigits.Partial
