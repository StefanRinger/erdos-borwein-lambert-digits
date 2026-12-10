import LambertDigits.Poisson.Hits.MarksStatistics
import LambertDigits.Arithmetic.Model.SquareRates

/-!
# Global comparison with the actual τ arithmetic

The three error events are the full model coupling, the remainder
cutoff and a large prime square. The absolute value precedes the
class average.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits.TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def squareEvent (Y : ℝ) (n : ℕ) : Prop :=
  ∃ t ∈ candidates Y, ∃ p : ℕ, p.Prime ∧ P Y < p ∧ p ^ 2 ∣ n + t

def classesError (Y : ℝ) (s : Fin (Q Y)) : ℝ :=
  4 / lambda Y ^ 4 +
    (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) +
    ∑ n ∈ probe Y, sampleWeight Y s n * (if squareEvent Y n then 1 else 0)

def comparisonError (Y : ℝ) : ℝ := 4 / lambda Y ^ 4 + restCapMass Y + squareMass Y

theorem classes_error_mean (Y : ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s * classesError Y s) = comparisonError Y := by
  unfold classesError comparisonError
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, initial_weight_sum, one_mul,
    class_mean_eq_assembly, class_mean_eq_assembly]
  congr 1
  · unfold restCapMass
    congr 1
    apply sum_congr rfl
    intro n _
    congr 1
    by_cases h : ∃ t ∈ candidates Y, w Y <
      ((n + t).primeFactors.filter (fun p : ℕ => windowUpper Y < (p : ℝ))).card <;>
      simp only [remainderCapping, h, if_true, if_false]
  · unfold squareMass
    apply sum_congr rfl
    intro n _
    congr 1
    by_cases h : ∃ t ∈ candidates Y, ∃ p : ℕ,
      p.Prime ∧ P Y < p ∧ p ^ 2 ∣ n + t <;>
      simp only [squareEvent, h, if_true, if_false]

/-- The absolute conditional error before any further average. The bounds
concern only the model and arithmetic paths, not other hypothetical paths. -/
theorem model_coupling_bounded_test (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (f : (Fin (k Y) → Finset (Fin (J Y η * G R))) → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (hm0 : ∀ nz, 0 ≤ f (modelListsPath Y η R hR (goodClass Y) s nz))
    (hmU : ∀ nz, f (modelListsPath Y η R hR (goodClass Y) s nz) ≤ U)
    (ha0 : ∀ n, 0 ≤ f (arithList Y η R hR (goodClass Y) s n))
    (haU : ∀ n, f (arithList Y η R hR (goodClass Y) s n) ≤ U) :
    |K.law.mean (fun nz => f (modelListsPath Y η R hR (goodClass Y) s nz)) -
      (∑ n ∈ probe Y, sampleWeight Y s n * f (arithList Y η R hR (goodClass Y) s n))| ≤
        U * classesError Y s := by
  have hh := K.law.mean_global_error_bounded
    (fun nz => f (modelListsPath Y η R hR (goodClass Y) s nz))
    (fun nz => f (arithList Y η R hR (goodClass Y) s nz.1))
    (fun nz => modelError Y nz ∨ remainderCapping Y nz.1 ∨ squareEvent Y nz.1) U
    hm0 hmU (fun nz => ha0 nz.1) (fun nz => haU nz.1)
    (fun nz hnz hgood => by
      have hrest : ∀ t ∈ candidates Y, ((nz.1 + t).primeFactors.filter
          (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y := by
        intro t ht
        by_contra h
        exact hgood (Or.inr (Or.inl ⟨t, ht, Nat.lt_of_not_ge h⟩))
      have hlarge : ∀ t ∈ candidates Y, ∀ p : ℕ,
          p.Prime → P Y < p → ¬p ^ 2 ∣ nz.1 + t := by
        intro t ht p hp hpP hpdiv
        exact hgood (Or.inr (Or.inr ⟨t, ht, p, hp, hpP, hpdiv⟩))
      have hmodel : ∀ t : Offset Y, meanCount Y nz.1 t.val = nz.2 t := by
        intro t
        by_contra h
        exact hgood (Or.inl ⟨t, h⟩)
      exact congrArg f (model_lists_path_eq_arith_list Y η R hR s K nz hnz
        hdQ hdP hPU hrest hlarge hmodel))
  have hu := K.law.event_mass_or_le (modelError Y)
    (fun nz => remainderCapping Y nz.1 ∨ squareEvent Y nz.1)
  have hu' := K.law.event_mass_or_le
    (fun nz => remainderCapping Y nz.1) (fun nz => squareEvent Y nz.1)
  have hm : K.law.eventMass (modelError Y) ≤ 4 / lambda Y ^ 4 := by
    have heq : K.law.eventMass (modelError Y) =
        ∑' nz : ℕ × (Offset Y → ℕ),
          if (∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t)
          then K.law.mass nz else 0 := by
      unfold DiscreteDistribution.eventMass modelError
      apply tsum_congr
      intro nz
      by_cases h : ∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t <;>
        simp only [h, if_true, if_false]
    rw [heq]
    exact K.error
  have hcap : K.law.eventMass (fun nz => remainderCapping Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n Y s K
      (fun n => if remainderCapping Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hsq : K.law.eventMass (fun nz => squareEvent Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if squareEvent Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n Y s K
      (fun n => if squareEvent Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hg := model_coupling_mean_n_bounded Y s K
    (fun n => f (arithList Y η R hR (goodClass Y) s n)) U ha0 haU
  rw [hg] at hh
  have hevents : K.law.eventMass
      (fun nz => modelError Y nz ∨ remainderCapping Y nz.1 ∨ squareEvent Y nz.1) ≤
        classesError Y s := by
    unfold classesError
    rw [hcap, hsq] at hu'
    linarith
  exact hh.trans (mul_le_mul_of_nonneg_left hevents hU)

/-- The sharp L′·I coupling cost for the factorial pair count. -/
theorem model_coupling_pair_comparison (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    |K.law.mean (fun nz => pairStatistic (modelListsPath Y η R hR (goodClass Y) s nz)) -
      (∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList Y η R hR (goodClass Y) s n))| ≤
        ((LPrime Y : ℝ) * I Y η) * classesError Y s :=
  model_coupling_bounded_test Y η R hR s K hdQ hdP hPU pairStatistic _
    (by positivity) (fun _ => pairStatistic_nonneg _)
    (model_lists_path_pair_statistic_le Y η R hR (goodClass Y) s)
    (fun _ => pairStatistic_nonneg _)
    (arith_list_pair_statistic_le Y η R hR (goodClass Y) s)

#print axioms model_coupling_bounded_test
#print axioms model_coupling_pair_comparison

end LambertDigits.Poisson.Hits.TauArray
