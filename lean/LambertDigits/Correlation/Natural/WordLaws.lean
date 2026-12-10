import LambertDigits.Correlation.Natural.HittingLaws
import LambertDigits.Correlation.Natural.Prefix
import LambertDigits.Digits.Laws.ScalesWords

/-! # Natural word frequencies from all-scale hitting tests

Counting uses `LambertDigits.Digits.Foundation.BinaryObstruction.wordAt` unchanged and the actual positions
`1 ≤ m ≤ floor X`. Transfer from dyadic intervals to this prefix is
established for arbitrary predicates before the existing atomless cylinder
laws are inserted.
-/

noncomputable section
open Finset Filter LambertDigits.Digits.Laws
open scoped BigOperators Topology Classical

namespace LambertDigits.Correlation.Natural

/-- The prefix adapter for actual words; no model indicator replaces `wordAt`. -/
theorem natWordFrequencyReal_tendsto_of_scaleWordFrequency
    (B R : ℕ) (α : ℝ) (v : ℕ) (a : ℝ)
    (h : Tendsto (scaleWordFrequency B R α v) atTop (𝓝 a)) :
    Tendsto (natWordFrequencyReal B R α v) atTop (𝓝 a) := by
  apply natFrequencyReal_tendsto_of_dyadic
  apply h.congr'
  filter_upwards [] with Y
  dsimp only [scaleWordFrequency, scalePositions, LambertDigits.Arithmetic.Model.dyadicCount]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / Y)
  ext m
  simp only [Finset.mem_filter]

/-- Every dyadic Q₂ word law from the all-scale positive excess. -/
theorem q_two_scales_word_laws_nat_from_excess
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0)) (R v : ℕ) :
    Tendsto (scaleWordFrequency 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
    Tendsto (uniformScaleWordFrequency 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) := by
  have ht : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
      Tendsto (scaleMean (testMinus R θ)) (atTop ⊓ 𝓟 (Set.univ : Set ℝ))
        (𝓝 (poissonMinus R θ)) := by
    simpa using hits_minus_nat_from_excess hEx
  simpa using qTwo_scale_word_frequencies_on Set.univ ht R v

/-- Every dyadic E(2) word law, with each resolution fixed before the limit. -/
theorem erdos_borwein_scales_word_laws_nat_from_excess
    (hEx : ∀ R : ℕ, 1 ≤ R → Tendsto
      (LambertDigits.Sieve.Shared.excessTau elementaryMarkDensity R) atTop (𝓝 0)) (R v : ℕ) :
    Tendsto (scaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) ∧
    Tendsto (uniformScaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) := by
  have ht : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) (atTop ⊓ 𝓟 (Set.univ : Set ℝ))
        (𝓝 (poissonTau elementaryMarkDensity R θ)) := by
    simpa using hits_tau_nat_from_excess hEx
  simpa using erdosBorwein_two_scale_word_frequencies_on
    elementaryMarkDensity_spec Set.univ ht R v

/-- The actual natural prefix frequency of every Q₂ binary word is its cylinder mass. -/
theorem q_two_word_law_nat_from_excess
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0))
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (natWordFrequencyReal 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤ unmarkedCircleLaw.real (binaryWordInterval R v) ∧
    unmarkedCircleLaw.real (binaryWordInterval R v) ≤ binaryParityUpper ^ R := by
  exact ⟨natWordFrequencyReal_tendsto_of_scaleWordFrequency 2 R qTwo v _
    (q_two_scales_word_laws_nat_from_excess hEx R v).1,
    unmarkedCircleLaw_Ico_bounds R v hv⟩

/-- The actual natural prefix frequency of every E(2) binary word is its cylinder mass. -/
theorem erdos_borwein_word_law_nat_from_excess
    (hEx : ∀ R : ℕ, 1 ≤ R → Tendsto
      (LambertDigits.Sieve.Shared.excessTau elementaryMarkDensity R) atTop (𝓝 0))
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (natWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤
      (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ∧
    (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ≤
      binaryParityUpper ^ R := by
  exact ⟨natWordFrequencyReal_tendsto_of_scaleWordFrequency
    2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v _
    (erdos_borwein_scales_word_laws_nat_from_excess hEx R v).1,
    tauCircleLaw_Ico_bounds elementaryMarkDensity elementaryMarkDensity_spec R v hv⟩

/-- The natural Q₂ word frequency in exactly the original normality
predicate's convention, including position zero. -/
theorem q_two_word_law_nat_range_from_excess
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0))
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (fun N : ℕ => (((range N).filter
      (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R qTwo m = v)).card : ℝ) / N)
      atTop (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) := by
  have h := natFrequency_range_tendsto_of_natFrequencyReal
    (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R qTwo m = v)
    (unmarkedCircleLaw.real (binaryWordInterval R v))
    (q_two_word_law_nat_from_excess hEx R v hv).1
  apply h.congr'
  filter_upwards [] with N
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (N : ℝ))
  ext m
  simp only [Finset.mem_filter]

/-- The natural E(2) word frequency with the canonical word convention. -/
theorem erdos_borwein_word_law_nat_range_from_excess
    (hEx : ∀ R : ℕ, 1 ≤ R → Tendsto
      (LambertDigits.Sieve.Shared.excessTau elementaryMarkDensity R) atTop (𝓝 0))
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (fun N : ℕ => (((range N).filter
      (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) m = v)).card : ℝ) / N)
      atTop (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) := by
  have h := natFrequency_range_tendsto_of_natFrequencyReal
    (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) m = v)
    ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
      (binaryWordInterval R v))
    (erdos_borwein_word_law_nat_from_excess hEx R v hv).1
  apply h.congr'
  filter_upwards [] with N
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (N : ℝ))
  ext m
  simp only [Finset.mem_filter]

#print axioms natFrequencyReal_tendsto_of_dyadic
#print axioms natWordFrequencyReal_tendsto_of_scaleWordFrequency
#print axioms natFrequency_range_tendsto_of_natFrequencyReal
#print axioms q_two_scales_word_laws_nat_from_excess
#print axioms erdos_borwein_scales_word_laws_nat_from_excess
#print axioms q_two_word_law_nat_from_excess
#print axioms erdos_borwein_word_law_nat_from_excess
#print axioms q_two_word_law_nat_range_from_excess
#print axioms erdos_borwein_word_law_nat_range_from_excess

end LambertDigits.Correlation.Natural
