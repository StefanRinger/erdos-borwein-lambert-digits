import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SievePatternCRT
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SievePatternExact

/-!
# Fundamental-lemma weights imply actual exact-pattern counts

Only the universal finite lower/upper sieve-weight inequalities are inputs.
The application to actual arithmetic samples, the CRT remainder, and the
finite Fubini transfer are proved here. No actual joint count is assumed.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def IsLowerFiniteSieve (P : Finset ℕ) (w : Finset ℕ → ℝ) : Prop :=
  ∀ D ⊆ P, (∑ S ∈ D.powerset, w S) ≤ if D = ∅ then 1 else 0

def IsUpperFiniteSieve (P : Finset ℕ) (w : Finset ℕ → ℝ) : Prop :=
  ∀ D ⊆ P, (if D = ∅ then (1 : ℝ) else 0) ≤ ∑ S ∈ D.powerset, w S

namespace PrimePatternGeometry

variable (G : PrimePatternGeometry)

noncomputable def sieveBaseMass (N : ℕ) : ℝ :=
  (N : ℝ) / (G.modulus * (∏ p ∈ G.selected, p))

noncomputable def sieveDensity (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (G.localMultiplicity p : ℝ) / p

noncomputable def weightedIntersectionSum (N : ℕ) (w : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ G.primes.powerset, w S * G.intersectionCount N S

noncomputable def sieveMainSum (w : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ G.primes.powerset, w S * G.sieveDensity S

noncomputable def sieveRemainderSum (w : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ G.primes.powerset, |w S| * (∏ p ∈ S, G.localMultiplicity p)

theorem sieveBaseMass_nonneg (N : ℕ) : 0 ≤ G.sieveBaseMass N := by
  unfold sieveBaseMass
  positivity

theorem intersectionCount_eq_sum (N : ℕ) (S : Finset ℕ) :
    (G.intersectionCount N S : ℝ) =
      ∑ n ∈ Ioc N (2 * N), if G.basePattern n ∧ S ⊆ G.badPrimes n then 1 else 0 := by
  simp only [intersectionCount, sum_boole]

theorem siftedCount_eq_sum (N : ℕ) :
    (G.siftedCount N : ℝ) =
      ∑ n ∈ Ioc N (2 * N), if G.basePattern n ∧ G.badPrimes n = ∅ then 1 else 0 := by
  unfold siftedCount
  simp only [sum_boole]
  apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
  ext n
  simp only [mem_filter, exactPattern]

theorem weightedIntersectionSum_eq (N : ℕ) (w : Finset ℕ → ℝ) :
    G.weightedIntersectionSum N w =
      ∑ n ∈ Ioc N (2 * N), if G.basePattern n then
        ∑ S ∈ (G.badPrimes n).powerset, w S else 0 := by
  unfold weightedIntersectionSum
  simp_rw [G.intersectionCount_eq_sum, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _hn
  by_cases hb : G.basePattern n
  · simp only [hb, true_and, if_true]
    rw [← sum_filter]
    have he : G.primes.powerset.filter (fun S => S ⊆ G.badPrimes n) =
        (G.badPrimes n).powerset := by
      ext S
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (filter_subset _ _), h⟩⟩
    rw [he]
  · simp only [hb, false_and, if_false, sum_const_zero]

theorem lower_weight_le_siftedCount (N : ℕ) (w : Finset ℕ → ℝ)
    (hw : IsLowerFiniteSieve G.primes w) :
    G.weightedIntersectionSum N w ≤ G.siftedCount N := by
  rw [G.weightedIntersectionSum_eq, G.siftedCount_eq_sum]
  apply sum_le_sum
  intro n _hn
  by_cases hb : G.basePattern n
  · simpa only [hb, true_and, if_true] using hw (G.badPrimes n) (filter_subset _ _)
  · simp only [hb, false_and, if_false, le_refl]

theorem siftedCount_le_upper_weight (N : ℕ) (w : Finset ℕ → ℝ)
    (hw : IsUpperFiniteSieve G.primes w) :
    (G.siftedCount N : ℝ) ≤ G.weightedIntersectionSum N w := by
  rw [G.weightedIntersectionSum_eq, G.siftedCount_eq_sum]
  apply sum_le_sum
  intro n _hn
  by_cases hb : G.basePattern n
  · simpa only [hb, true_and, if_true] using hw (G.badPrimes n) (filter_subset _ _)
  · simp only [hb, false_and, if_false, le_refl]

theorem intersectionCount_density_error (N : ℕ) (S : Finset ℕ) (hS : S ⊆ G.primes) :
    |(G.intersectionCount N S : ℝ) - G.sieveBaseMass N * G.sieveDensity S| ≤
      (∏ p ∈ S, G.localMultiplicity p) := by
  have he : G.sieveBaseMass N * G.sieveDensity S =
      ((N : ℝ) / (G.modulus * (∏ p ∈ G.selected, p) * ∏ p ∈ S, p)) *
        (∏ p ∈ S, G.localMultiplicity p) := by
    unfold sieveBaseMass sieveDensity
    rw [prod_div_distrib]
    push_cast
    ring
  rw [he]
  exact G.intersectionCount_error N S hS

theorem weightedIntersectionSum_error (N : ℕ) (w : Finset ℕ → ℝ) :
    |G.weightedIntersectionSum N w - G.sieveBaseMass N * G.sieveMainSum w| ≤
      G.sieveRemainderSum w := by
  have he : G.weightedIntersectionSum N w - G.sieveBaseMass N * G.sieveMainSum w =
      ∑ S ∈ G.primes.powerset, w S *
        ((G.intersectionCount N S : ℝ) - G.sieveBaseMass N * G.sieveDensity S) := by
    unfold weightedIntersectionSum sieveMainSum
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro S _hS
    ring
  rw [he]
  calc
    _ ≤ ∑ S ∈ G.primes.powerset,
        |w S * ((G.intersectionCount N S : ℝ) - G.sieveBaseMass N * G.sieveDensity S)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ G.sieveRemainderSum w := by
      apply sum_le_sum
      intro S hS
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (G.intersectionCount_density_error N S (mem_powerset.mp hS)) (abs_nonneg _)

theorem siftedCount_sandwich (N : ℕ) (lo hi : Finset ℕ → ℝ)
    (hlo : IsLowerFiniteSieve G.primes lo) (hhi : IsUpperFiniteSieve G.primes hi) :
    G.sieveBaseMass N * G.sieveMainSum lo - G.sieveRemainderSum lo ≤ G.siftedCount N ∧
      (G.siftedCount N : ℝ) ≤ G.sieveBaseMass N * G.sieveMainSum hi + G.sieveRemainderSum hi := by
  have hl := G.lower_weight_le_siftedCount N lo hlo
  have hu := G.siftedCount_le_upper_weight N hi hhi
  have hel := abs_le.mp (G.weightedIntersectionSum_error N lo)
  have heu := abs_le.mp (G.weightedIntersectionSum_error N hi)
  constructor <;> linarith

/-- The fundamental-lemma main-sum estimates are combined with the proved
CRT remainder to obtain the actual exact-pattern count. -/
theorem exactPatternCount_error_of_sieve_weights (N : ℕ) (lo hi : Finset ℕ → ℝ)
    (hlo : IsLowerFiniteSieve G.primes lo) (hhi : IsUpperFiniteSieve G.primes hi)
    (V ε E : ℝ) (hlomain : (1 - ε) * V ≤ G.sieveMainSum lo)
    (hhimain : G.sieveMainSum hi ≤ (1 + ε) * V)
    (hlorem : G.sieveRemainderSum lo ≤ E) (hhirem : G.sieveRemainderSum hi ≤ E) :
    |(exactPatternCount N G.modulus G.residue G.primes G.shifts
      (fun j => G.assignedCore j) : ℝ) - G.sieveBaseMass N * V| ≤
        G.sieveBaseMass N * ε * V + E := by
  rw [← G.siftedCount_eq_exactPatternCount]
  have hb := G.siftedCount_sandwich N lo hi hlo hhi
  have hl := mul_le_mul_of_nonneg_left hlomain (G.sieveBaseMass_nonneg N)
  have hu := mul_le_mul_of_nonneg_left hhimain (G.sieveBaseMass_nonneg N)
  apply abs_le.mpr
  constructor <;> nlinarith

end PrimePatternGeometry
end LambertDigits.Digits.Foundation.Resonant
