import LambertDigits.Poisson.Hits.PositionsComplex
import LambertDigits.Probability.WindowDistribution
import LambertDigits.Digits.Laws.ScalesLog
import LambertDigits.Digits.Laws.Products

/-!
# From scalar characteristic tests to Poisson point masses

The discrete count is regarded as an actual probability measure on ℝ.
Lévy and the continuity set argument for (k−1/2,k+1/2) give the
individual Poisson mass. Cardinality normalization of the finite
experiment is transferred back to the original real scale
normalization using its established rounding error.
-/

noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal NNReal

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- The actual uniform distribution on the finite sample space. -/
def samplesLaw (A : Type*) [Fintype A] [Nonempty A] : LambertDigits.Probability.Law A where
  mass _ := 1 / (Fintype.card A : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [h]

@[simp] theorem samples_law_mass {A : Type*} [Fintype A] [Nonempty A] (a : A) :
    (samplesLaw A).mass a = 1 / (Fintype.card A : ℝ) := rfl

/-- The pushforward of the actual uniform distribution on a finite sample. -/
def finsetCountDistribution (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → ℕ) :
    ProbabilityMeasure ℝ := by
  letI : Nonempty {n // n ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  letI : MeasurableSpace {n // n ∈ s} := ⊤
  exact ⟨(LambertDigits.Probability.massOfLaw (samplesLaw {n // n ∈ s})).map
    (fun n => (a n.val : ℝ)), (Measure.isProbabilityMeasure_map_iff .of_discrete).mpr inferInstance⟩

theorem finset_count_distribution_integral_c (s : Finset ℕ) (hs : s.Nonempty)
    (a : ℕ → ℕ) (g : ℝ → ℂ) (hg : Measurable g) :
    (∫ x, g x ∂(finsetCountDistribution s hs a : Measure ℝ)) =
      meanFinC s (fun n => g (a n)) := by
  let : Nonempty {n // n ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  let : MeasurableSpace {n // n ∈ s} := ⊤
  change (∫ x, g x ∂(LambertDigits.Probability.massOfLaw
    (samplesLaw {n // n ∈ s})).map (fun n => (a n.val : ℝ))) = _
  rw [integral_map .of_discrete hg.aestronglyMeasurable,
    LambertDigits.Probability.integral_c_mass_of_law]
  simp only [LambertDigits.Probability.expectationC, samples_law_mass, Fintype.card_coe, ← mul_sum]
  change ((1 / (s.card : ℝ) : ℝ) : ℂ) *
    (∑ n : {n // n ∈ s}, g (a n.val)) = meanFinC s (fun n => g (a n))
  have hsumeq : (∑ n : {n // n ∈ s}, g (a n.val)) = ∑ n ∈ s, g (a n) :=
    Finset.sum_coe_sort s (fun n => g (a n))
  rw [hsumeq]
  unfold meanFinC
  push_cast
  ring

theorem finset_count_distribution_char_fun (s : Finset ℕ) (hs : s.Nonempty)
    (a : ℕ → ℕ) (theta : ℝ) :
    charFun (finsetCountDistribution s hs a : Measure ℝ) theta =
      meanFinC s (fun n => LambertDigits.Digits.Laws.expI (theta * a n)) := by
  rw [charFun_apply, finset_count_distribution_integral_c s hs a _ (by fun_prop)]
  congr 1

/-- A window with half-integer endpoints contains exactly the desired integer. -/
theorem nat_mem_poisson_window (n k : ℕ) :
    (n : ℝ) ∈ Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ↔ n = k := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hnk : n < k + 1 := by exact_mod_cast (show (n : ℝ) < k + 1 by linarith)
    have hkn : k < n + 1 := by exact_mod_cast (show (k : ℝ) < n + 1 by linarith)
    omega
  · rintro rfl
    constructor <;> linarith

/-- The exact finite point probability, with the original sample cardinality. -/
theorem finset_count_distribution_point_mass (s : Finset ℕ) (hs : s.Nonempty)
    (a : ℕ → ℕ) (k : ℕ) :
    (((finsetCountDistribution s hs a : Measure ℝ).real
      (Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))) : ℂ) =
      meanFinC s (fun n => if a n = k then 1 else 0) := by
  have hi := integral_indicator_const (μ := (finsetCountDistribution s hs a : Measure ℝ))
    (1 : ℂ) (s := Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) measurableSet_Ioo
  simp only [Complex.real_smul, mul_one] at hi
  rw [← hi, finset_count_distribution_integral_c s hs a _
    (measurable_const.indicator measurableSet_Ioo)]
  congr 1
  funext n
  simp only [Set.indicator_apply, nat_mem_poisson_window]

/-- The Poisson distribution of parameter one, embedded in ℝ. -/
def poissonOneDistribution : ProbabilityMeasure ℝ :=
  ⟨(poissonMeasure 1).map (Nat.cast : ℕ → ℝ), inferInstance⟩

theorem poisson_one_distribution_char_fun (theta : ℝ) :
    charFun (poissonOneDistribution : Measure ℝ) theta =
      Complex.exp (LambertDigits.Digits.Laws.expI theta - 1) := by
  simpa [poissonOneDistribution, LambertDigits.Digits.Laws.expI] using
    charFun_map_cast_poissonMeasure 1 theta

private theorem nat_ne_half_boundary (n k : ℕ) :
    (n : ℝ) ≠ (k : ℝ) - 1 / 2 ∧ (n : ℝ) ≠ (k : ℝ) + 1 / 2 := by
  constructor <;> intro h
  · have hnk : n < k := by exact_mod_cast (show (n : ℝ) < k by linarith)
    have hkn : k < n + 1 := by exact_mod_cast (show (k : ℝ) < n + 1 by linarith)
    omega
  · have hkn : k < n := by exact_mod_cast (show (k : ℝ) < n by linarith)
    have hnk : n < k + 1 := by exact_mod_cast (show (n : ℝ) < k + 1 by linarith)
    omega

/-- The interval with half-integer endpoints is a continuity set of the limiting measure. -/
theorem poisson_one_distribution_zero_boundary (k : ℕ) :
    (poissonOneDistribution : Measure ℝ)
      (frontier (Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))) = 0 := by
  rw [frontier_Ioo (by linarith : (k : ℝ) - 1 / 2 < (k : ℝ) + 1 / 2)]
  change (poissonMeasure 1).map (Nat.cast : ℕ → ℝ) _ = 0
  rw [Measure.map_apply .of_discrete (by measurability)]
  have he : (Nat.cast : ℕ → ℝ) ⁻¹' {(k : ℝ) - 1 / 2, (k : ℝ) + 1 / 2} = ∅ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_or]
    exact nat_ne_half_boundary n k
  rw [he, measure_empty]

theorem poisson_one_distribution_point_mass (k : ℕ) :
    (poissonOneDistribution : Measure ℝ).real
      (Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) =
        Real.exp (-1) / (Nat.factorial k : ℝ) := by
  change ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)).real _ = _
  rw [measureReal_def, Measure.map_apply .of_discrete measurableSet_Ioo]
  have he : (Nat.cast : ℕ → ℝ) ⁻¹'
      Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) = {k} := by
    ext n
    exact nat_mem_poisson_window n k
  rw [he]
  simpa only [measureReal_def, NNReal.coe_one, one_pow, mul_one] using
    poissonMeasure_real_singleton 1 k

/-- The sequential Lévy theorem in Mathlib suffices on every countably
generated scale filter. No new scale sequence is chosen or fixed. -/
theorem count_weak_of_characteristic {A : Type*} {l : Filter A}
    [l.IsCountablyGenerated] (mu : A → ProbabilityMeasure ℝ)
    (hchar : ∀ theta : ℝ, Tendsto (fun y => charFun (mu y : Measure ℝ) theta) l
      (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1)))) :
    Tendsto mu l (𝓝 poissonOneDistribution) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro x hx
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro theta
  rw [poisson_one_distribution_char_fun]
  exact (hchar theta).comp hx

#print axioms finset_count_distribution_char_fun
#print axioms finset_count_distribution_point_mass
#print axioms poisson_one_distribution_zero_boundary
#print axioms poisson_one_distribution_point_mass
#print axioms count_weak_of_characteristic

end LambertDigits.Poisson.Hits
