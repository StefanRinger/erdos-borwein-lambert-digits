import LambertDigits.Poisson.Hits.MomentsVectorData
import LambertDigits.Poisson.Hits.MomentsPoissonMasses
import LambertDigits.Poisson.Hits.WindowCharacteristic

/-! # Actual empirical vector distributions and the Poisson characteristic function -/
noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal NNReal

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- The pushforward of the actual finite sample under the natural count vector. -/
def finsetVectorDistribution {r : ℕ} (s : Finset ℕ) (hs : s.Nonempty)
    (a : ℕ → Fin r → ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin r)) := by
  letI : Nonempty {n // n ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  letI : MeasurableSpace {n // n ∈ s} := ⊤
  exact ⟨(LambertDigits.Probability.massOfLaw (samplesLaw {n // n ∈ s})).map
    (fun n => natCountVector (a n.val)),
      (Measure.isProbabilityMeasure_map_iff (.of_discrete)).mpr inferInstance⟩

theorem finset_vector_distribution_integral_c {r : ℕ} (s : Finset ℕ) (hs : s.Nonempty)
    (a : ℕ → Fin r → ℕ) (g : EuclideanSpace ℝ (Fin r) → ℂ) (hg : Measurable g) :
    (∫ x, g x ∂(finsetVectorDistribution s hs a : Measure _)) =
      meanFinC s (fun n => g (natCountVector (a n))) := by
  let : Nonempty {n // n ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  let : MeasurableSpace {n // n ∈ s} := ⊤
  change (∫ x, g x ∂(LambertDigits.Probability.massOfLaw
    (samplesLaw {n // n ∈ s})).map (fun n => natCountVector (a n.val))) = _
  rw [integral_map .of_discrete hg.aestronglyMeasurable,
    LambertDigits.Probability.integral_c_mass_of_law]
  simp only [LambertDigits.Probability.expectationC, samples_law_mass, Fintype.card_coe, ← mul_sum]
  change ((1 / (s.card : ℝ) : ℝ) : ℂ) *
    (∑ n : {n // n ∈ s}, g (natCountVector (a n.val))) =
      meanFinC s (fun n => g (natCountVector (a n)))
  have hsumeq : (∑ n : {n // n ∈ s}, g (natCountVector (a n.val))) =
      ∑ n ∈ s, g (natCountVector (a n)) :=
    Finset.sum_coe_sort s (fun n => g (natCountVector (a n)))
  rw [hsumeq]
  unfold meanFinC
  push_cast
  ring

theorem finset_vector_distribution_char_fun {r : ℕ} (s : Finset ℕ) (hs : s.Nonempty)
    (a : ℕ → Fin r → ℕ) (theta : EuclideanSpace ℝ (Fin r)) :
    charFun (finsetVectorDistribution s hs a : Measure _) theta =
      meanFinC s (fun n => windowVectorTest (fun j => theta j) (a n)) := by
  calc
    _ = meanFinC s (fun n => Complex.exp
        ((inner ℝ (natCountVector (a n)) theta : ℝ) * Complex.I)) := by
      rw [charFun_apply, finset_vector_distribution_integral_c s hs a _ (by fun_prop)]
    _ = _ := congrArg (meanFinC s) (funext fun n => by
      simp [windowVectorTest, LambertDigits.Digits.Laws.expI, PiLp.inner_apply,
        RCLike.inner_apply, nat_count_vector_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, mul_comm])

/-- The exact probability of every measurable set in the empirical vector law. -/
theorem finset_vector_distribution_event_c {r : ℕ} (s : Finset ℕ) (hs : s.Nonempty)
    (a : ℕ → Fin r → ℕ) (E : Set (EuclideanSpace ℝ (Fin r))) (hE : MeasurableSet E) :
    (((finsetVectorDistribution s hs a : Measure _).real E) : ℂ) =
      meanFinC s (fun n => if natCountVector (a n) ∈ E then 1 else 0) := by
  have hi := integral_indicator_const (μ := (finsetVectorDistribution s hs a : Measure _))
    (1 : ℂ) (s := E) hE
  simp only [Complex.real_smul, mul_one] at hi
  simpa only [Set.indicator_apply] using hi.symm.trans
    (finset_vector_distribution_integral_c s hs a _ (measurable_const.indicator hE))

/-- The literal characteristic function of independent Poisson coordinates. -/
def poissonVectorCF {r : ℕ} (mu : Fin r → ℝ≥0) (theta : Fin r → ℝ) : ℂ :=
  ∏ j, Complex.exp ((mu j : ℂ) * (LambertDigits.Digits.Laws.expI (theta j) - 1))

theorem poisson_vector_distribution_char_fun {r : ℕ} (mu : Fin r → ℝ≥0)
    (theta : EuclideanSpace ℝ (Fin r)) :
    charFun (LambertDigits.Probability.poissonVectorDistribution mu : Measure _) theta =
      poissonVectorCF mu (fun j => theta j) := by
  change charFun (LambertDigits.Probability.poissonVectorMass mu) theta = _
  rw [LambertDigits.Probability.poisson_vector_mass_char_fun, poissonVectorCF, ← Complex.exp_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [LambertDigits.Digits.Laws.expI, mul_comm Complex.I]

@[simp] theorem poisson_vector_cf_one {r : ℕ} (theta : Fin r → ℝ) :
    poissonVectorCF (fun _ => 1) theta = LambertDigits.Digits.Laws.poissonMinus r theta := by
  simp only [poissonVectorCF, NNReal.coe_one, Complex.ofReal_one, one_mul,
    LambertDigits.Digits.Laws.poissonMinus]

/-- The established Lévy theorem on every countably generated index filter. -/
theorem vector_weak_of_characteristic {A : Type*} {l : Filter A}
    [l.IsCountablyGenerated] {r : ℕ}
    (p : A → ProbabilityMeasure (EuclideanSpace ℝ (Fin r))) (mu : Fin r → ℝ≥0)
    (hchar : ∀ theta : EuclideanSpace ℝ (Fin r),
      Tendsto (fun y => charFun (p y : Measure _) theta) l
        (𝓝 (poissonVectorCF mu (fun j => theta j)))) :
    Tendsto p l (𝓝 (LambertDigits.Probability.poissonVectorDistribution mu)) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro x hx
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro theta
  rw [poisson_vector_distribution_char_fun]
  exact (hchar theta).comp hx

#print axioms finset_vector_distribution_char_fun
#print axioms finset_vector_distribution_event_c
#print axioms poisson_vector_distribution_char_fun
#print axioms vector_weak_of_characteristic

end LambertDigits.Poisson.Hits
