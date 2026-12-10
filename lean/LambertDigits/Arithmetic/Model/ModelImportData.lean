import LambertDigits.Arithmetic.Model.ModelData
import LambertDigits.Arithmetic.Model.Positions

/-! # The single-color count vector input of Lemma

This data module describes the coupling between the actual finite
prime count vector and an independent Poisson vector. The natural
source `n` is not yet part of the coupling space. Its count vector
has exactly the pushforward of the uniform sample in the prescribed
residue class as its distribution.

Mathematical hypotheses for existence of such a coupling belong
exclusively in the central assumptions file. Neither existence nor
asymptotic model properties are assumed here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelImport

/-- The actual sample in `(N,2N]` within the fixed initial class. -/
def probe (N : ℝ) (Q : ℕ) (s : Fin Q) : Finset ℕ :=
  initialClass N Q s.val

/-- Each candidate shift is a coordinate exactly once. -/
abbrev Offset (T : Finset ℕ) := ↥T

/-- Single-color prime counting at the nonnegative candidate shifts. -/
def count (T P : Finset ℕ) (n : ℕ) : Offset T → ℕ :=
  fun t => (P.filter fun p => p ∣ n + t.val).card

/-- The common Poisson mean of the given prime window. -/
def mean (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

/-- The exact finite fiber of an arithmetic count vector. -/
def countFiber (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (v : Offset T → ℕ) : Finset ℕ :=
  (probe N Q s).filter fun n => count T P n = v

theorem mem_count_fiber_iff (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (v : Offset T → ℕ) (n : ℕ) :
    n ∈ countFiber N Q T P s v ↔ n ∈ probe N Q s ∧ count T P n = v :=
  mem_filter

theorem count_fiber_subset (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (v : Offset T → ℕ) : countFiber N Q T P s v ⊆ probe N Q s :=
  filter_subset _ _

theorem mean_nonneg (P : Finset ℕ) : 0 ≤ mean P := by
  apply sum_nonneg
  intro p hp
  positivity

/-- The single-color finite dimensional content of Lemma before
lifting to the source `n`. The error concerns the entire vector;
there is no additional factor counting the coordinates read.
-/
structure CountCoupling (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q) where
  law : DiscreteDistribution ((Offset T → ℕ) × (Offset T → ℕ))
  arith_marginal : ∀ v, (∑' z, law.mass (v, z)) =
    ((countFiber N Q T P s v).card : ℝ) / (probe N Q s).card
  poisson_marginal : ∀ z, (∑' v, law.mass (v, z)) =
    ∏ t : Offset T, PaperParameter.poissonMass (mean P) (z t)
  error : (∑' vz, if (∃ t : Offset T, vz.1 t ≠ vz.2 t)
    then law.mass vz else 0) ≤ 4 / xi ^ 4

/-- Identification of the sample, including the real floor endpoints. -/
theorem sample_paper_eq_class_sample (Y : ℝ) (s : Fin (PaperParameter.Q Y)) :
    probe (PaperParameter.N Y) (PaperParameter.Q Y) s =
      PaperParameter.classSample Y s := by
  unfold probe initialClass sample PaperParameter.classSample PaperParameter.probe
  apply filter_congr
  intro n hn
  change n % PaperParameter.Q Y = s.val % PaperParameter.Q Y ↔
    n % PaperParameter.Q Y = s.val
  rw [Nat.mod_eq_of_lt s.isLt]

/-- The generic coordinate counts exactly the middle primes of the array. -/
theorem count_paper_eq_mean_count (Y : ℝ) (n : ℕ)
    (t : Offset (PaperParameter.candidates Y)) :
    count (PaperParameter.candidates Y) (PaperParameter.meanPrimes Y) n t =
      PaperParameter.meanCount Y n t.val := rfl

/-- The generic prime window mean agrees with the existing Poisson mean. -/
theorem mean_paper_eq_poisson_mean (Y : ℝ) :
    mean (PaperParameter.meanPrimes Y) = PaperParameter.poissonMean Y := by
  simp only [mean, PaperParameter.poissonMean, one_div]

/-- The entire finite fiber also agrees with the sample already used. -/
theorem count_fiber_paper_eq (Y : ℝ) (s : Fin (PaperParameter.Q Y))
    (v : PaperParameter.Offset Y → ℕ) :
    countFiber (PaperParameter.N Y) (PaperParameter.Q Y)
      (PaperParameter.candidates Y) (PaperParameter.meanPrimes Y) s v =
      (PaperParameter.classSample Y s).filter
        (fun n => (fun t : PaperParameter.Offset Y =>
          PaperParameter.meanCount Y n t.val) = v) := by
  unfold countFiber
  rw [sample_paper_eq_class_sample]
  rfl

#print axioms sample_paper_eq_class_sample
#print axioms count_paper_eq_mean_count
#print axioms mean_paper_eq_poisson_mean
#print axioms count_fiber_paper_eq

end LambertDigits.Arithmetic.Model.ModelImport
