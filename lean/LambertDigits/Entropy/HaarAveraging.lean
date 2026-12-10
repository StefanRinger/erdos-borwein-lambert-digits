import LambertDigits.Entropy.FiniteGibbs
import LambertDigits.Pisot.Transfer.CubeMassEntropy
import LambertDigits.Pisot.Transfer.WeakTorusMean
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite partitions under an independent Haar shift

This part of A3 holds for every measurable finite torus observation.
In particular, before any KL identity, Haar-null cells are explicitly
shown to be ν-null for almost every shift as well.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology

namespace LambertDigits.Entropy

variable {q : ℕ} {α : Type} [Fintype α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem haarLaw_isAddHaar (q : ℕ) :
    Measure.IsAddHaarMeasure (LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))) := by
  change Measure.IsAddHaarMeasure
    (Measure.pi (fun _ : Fin q => AddCircle.haarAddCircle))
  infer_instance

/-- The actual finite masses of an observation shifted by t. -/
def translatedObservationMass
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (t : UnitAddTorus (Fin q)) (a : α) : ℝ :=
  (ν : Measure (UnitAddTorus (Fin q))).real {x | F (x - t) = a}

/-- The Haar reference is taken on the unshifted observation. -/
def haarObservationMass (F : UnitAddTorus (Fin q) → α) (a : α) : ℝ :=
  (LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))).real (F ⁻¹' {a})

theorem translatedObservationMass_nonneg
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (t : UnitAddTorus (Fin q)) (a : α) :
    0 ≤ translatedObservationMass ν F t a := measureReal_nonneg

theorem translatedObservationMass_le_one
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (t : UnitAddTorus (Fin q)) (a : α) :
    translatedObservationMass ν F t a ≤ 1 := measureReal_le_one

theorem measurable_translatedObservationMass
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) (a : α) :
    Measurable (fun t => translatedObservationMass ν F t a) := by
  have hs : MeasurableSet
      {p : UnitAddTorus (Fin q) × UnitAddTorus (Fin q) | F (p.2 - p.1) = a} :=
    (hF.comp (measurable_snd.sub measurable_fst)) (measurableSet_singleton a)
  exact (measurable_measure_prodMk_left (ν := (ν : Measure _)) hs).ennreal_toReal

theorem integrable_translatedObservationMass
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) (a : α) :
    Integrable (fun t => translatedObservationMass ν F t a)
      (LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))) := by
  exact LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const _ _
    (measurable_translatedObservationMass ν F hF a) 1
    (fun t => translatedObservationMass_nonneg ν F t a)
    (fun t => translatedObservationMass_le_one ν F t a)

theorem translatedObservationMass_sum
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) (t : UnitAddTorus (Fin q)) :
    ∑ a, translatedObservationMass ν F t a = 1 := by
  exact (LambertDigits.Pisot.Transfer.probabilityObservationSample ν (fun x => F (x - t))
    (hF.comp (measurable_id.sub_const t))).sum_w

theorem haarObservationMass_sum (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) :
    ∑ a, haarObservationMass F a = 1 := by
  exact (LambertDigits.Pisot.Transfer.probabilityObservationSample (LambertDigits.Pisot.Transfer.haarLaw q) F hF).sum_w

/-- Haar masses stay exactly equal for each individual shift. -/
theorem translatedObservationMass_haar (F : UnitAddTorus (Fin q) → α)
    (hF : Measurable F) (t : UnitAddTorus (Fin q)) (a : α) :
    translatedObservationMass (LambertDigits.Pisot.Transfer.haarLaw q) F t a = haarObservationMass F a := by
  letI := haarLaw_isAddHaar q
  exact (measurePreserving_sub_right
    (LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))) t).measureReal_preimage
      (hF (measurableSet_singleton a)).nullMeasurableSet

/-- The exact Fubini identity; ν need be neither invariant nor absolutely continuous. -/
theorem integral_translatedObservationMass
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) (a : α) :
    (∫ t, translatedObservationMass ν F t a
      ∂(LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q)))) = haarObservationMass F a := by
  letI := haarLaw_isAddHaar q
  let m : Measure (UnitAddTorus (Fin q)) := LambertDigits.Pisot.Transfer.haarLaw q
  letI : Measure.IsAddHaarMeasure m := haarLaw_isAddHaar q
  letI : Measure.IsNegInvariant m := by
    exact Measure.IsAddHaarMeasure.isNegInvariant_of_regular m
  let f : UnitAddTorus (Fin q) → ℝ := (F ⁻¹' {a}).indicator 1
  have hf : Measurable f := measurable_const.indicator (hF (measurableSet_singleton a))
  have hbound (z : UnitAddTorus (Fin q)) : ‖f z‖ ≤ 1 := by
    by_cases hz : F z = a <;> simp [f, Set.indicator_apply, hz]
  have hprod : Integrable
      (fun p : UnitAddTorus (Fin q) × UnitAddTorus (Fin q) => f (p.2 - p.1))
      (m.prod (ν : Measure (UnitAddTorus (Fin q)))) := by
    apply (integrable_const (μ := m.prod (ν : Measure _)) (1 : ℝ)).mono'
      (hf.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    exact Eventually.of_forall (fun p => hbound (p.2 - p.1))
  have hinner (t : UnitAddTorus (Fin q)) :
      (∫ x, f (x - t) ∂(ν : Measure (UnitAddTorus (Fin q)))) =
        translatedObservationMass ν F t a := by
    have hs := (hF.comp (measurable_id.sub_const t)) (measurableSet_singleton a)
    exact integral_indicator_one hs
  change (∫ t, translatedObservationMass ν F t a ∂m) = _
  calc
    _ = ∫ t, ∫ x, f (x - t) ∂(ν : Measure (UnitAddTorus (Fin q))) ∂m := by
      simp_rw [hinner]
    _ = ∫ x, ∫ t, f (x - t) ∂m ∂(ν : Measure (UnitAddTorus (Fin q))) :=
      integral_integral_swap hprod
    _ = ∫ x, (∫ z, f z ∂m) ∂(ν : Measure (UnitAddTorus (Fin q))) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => integral_sub_left_eq_self f m x)
    _ = ∫ z, f z ∂m := by simp
    _ = haarObservationMass F a := integral_indicator_one (hF (measurableSet_singleton a))

/-- A Haar-null cell also has no ν mass for almost every t. -/
theorem ae_translatedObservationMass_support
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) :
    ∀ᵐ t ∂(LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))),
      ∀ a, translatedObservationMass ν F t a ≠ 0 → haarObservationMass F a ≠ 0 := by
  have hz (a : α) : ∀ᵐ t ∂(LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))),
      haarObservationMass F a = 0 → translatedObservationMass ν F t a = 0 := by
    by_cases ha : haarObservationMass F a = 0
    · have hi : (∫ t, translatedObservationMass ν F t a
          ∂(LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q)))) = 0 := by
        rw [integral_translatedObservationMass ν F hF a, ha]
      have he := (integral_eq_zero_iff_of_nonneg
        (fun t => translatedObservationMass_nonneg ν F t a)
        (integrable_translatedObservationMass ν F hF a)).mp hi
      filter_upwards [he] with t ht
      exact fun _ => ht
    · exact Eventually.of_forall (fun _ h => (ha h).elim)
  filter_upwards [ae_all_iff.mpr hz] with t ht
  intro a hp hq
  exact hp (ht a hq)

theorem integrable_translatedObservationEntropy
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) :
    Integrable (fun t => LambertDigits.Averages.finiteEntropy (translatedObservationMass ν F t))
      (LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))) := by
  apply LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const _ _
    (LambertDigits.Averages.continuous_finiteEntropy.measurable.comp
      (Measurable.of_eval (fun a => measurable_translatedObservationMass ν F hF a)))
    (Real.logb 2 (Fintype.card α))
  · intro t
    exact LambertDigits.Pisot.Transfer.probabilityObservationEntropy_nonneg ν (fun x => F (x - t))
      (hF.comp (measurable_id.sub_const t))
  · intro t
    exact LambertDigits.Pisot.Transfer.probabilityObservationEntropy_le_log_card ν (fun x => F (x - t))
      (hF.comp (measurable_id.sub_const t))

theorem integrable_translatedCrossEntropy
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) :
    Integrable (fun t => finiteCrossEntropyNat (translatedObservationMass ν F t)
      (haarObservationMass F)) (LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))) := by
  exact integrable_finsetSum _ (fun a _ =>
    (integrable_translatedObservationMass ν F hF a).mul_const _)

/-- Averaged cross-entropy is exactly Haar entropy in nats. -/
theorem integral_translatedCrossEntropy
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) :
    (∫ t, finiteCrossEntropyNat (translatedObservationMass ν F t) (haarObservationMass F)
      ∂(LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q)))) =
      LambertDigits.Averages.finiteEntropy (haarObservationMass F) * Real.log 2 := by
  unfold finiteCrossEntropyNat
  rw [integral_finsetSum _ (fun a _ =>
    (integrable_translatedObservationMass ν F hF a).mul_const _)]
  simp_rw [integral_mul_const, integral_translatedObservationMass ν F hF]
  rw [LambertDigits.Foundations.Entropy.entropy_bit_mul_log_two]
  simp [LambertDigits.Probability.entropy, mul_neg, Finset.sum_neg_distrib]

/-- Relative entropy is integrable despite possible zero-reference cells;
the algebraic identity is used only on the established full-measure set. -/
theorem integrable_translatedRelativeEntropy
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) :
    Integrable (fun t => finiteRelativeEntropyNat (translatedObservationMass ν F t)
      (haarObservationMass F)) (LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))) := by
  apply ((integrable_translatedCrossEntropy ν F hF).sub
    ((integrable_translatedObservationEntropy ν F hF).mul_const (Real.log 2))).congr
  filter_upwards [ae_translatedObservationMass_support ν F hF] with t ht
  exact (finiteRelativeEntropyNat_eq_crossEntropy_sub_entropyBit
    (translatedObservationMass ν F t) (haarObservationMass F) ht).symm

/-- The exact mean KL identity, including all null cells. -/
theorem integral_translatedRelativeEntropy
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) :
    (∫ t, finiteRelativeEntropyNat (translatedObservationMass ν F t) (haarObservationMass F)
      ∂(LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q)))) =
      LambertDigits.Averages.finiteEntropy (haarObservationMass F) * Real.log 2 -
        ∫ t, LambertDigits.Averages.finiteEntropy (translatedObservationMass ν F t) * Real.log 2
          ∂(LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))) := by
  calc
    _ = ∫ t, finiteCrossEntropyNat (translatedObservationMass ν F t) (haarObservationMass F) -
        LambertDigits.Averages.finiteEntropy (translatedObservationMass ν F t) * Real.log 2
        ∂(LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q))) := by
      apply integral_congr_ae
      filter_upwards [ae_translatedObservationMass_support ν F hF] with t ht
      exact finiteRelativeEntropyNat_eq_crossEntropy_sub_entropyBit _ _ ht
    _ = _ := by
      rw [integral_sub (integrable_translatedCrossEntropy ν F hF)
        ((integrable_translatedObservationEntropy ν F hF).mul_const (Real.log 2)),
        integral_translatedCrossEntropy ν F hF]

/-- A4 as a general checked consequence of a translation-entropy bound. -/
theorem integral_translatedRelativeEntropy_le
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : UnitAddTorus (Fin q) → α) (hF : Measurable F) (b : ℝ)
    (hb : ∀ t, b ≤ LambertDigits.Averages.finiteEntropy (translatedObservationMass ν F t) * Real.log 2) :
    (∫ t, finiteRelativeEntropyNat (translatedObservationMass ν F t) (haarObservationMass F)
      ∂(LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q)))) ≤
      LambertDigits.Averages.finiteEntropy (haarObservationMass F) * Real.log 2 - b := by
  rw [integral_translatedRelativeEntropy ν F hF]
  have hh := integral_mono
    (integrable_const (μ := (LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q)))) b)
    ((integrable_translatedObservationEntropy ν F hF).mul_const (Real.log 2)) hb
  simpa using sub_le_sub_left hh
    (LambertDigits.Averages.finiteEntropy (haarObservationMass F) * Real.log 2)

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.integral_translatedObservationMass
#print axioms LambertDigits.Entropy.ae_translatedObservationMass_support
#print axioms LambertDigits.Entropy.integral_translatedCrossEntropy
#print axioms LambertDigits.Entropy.integral_translatedRelativeEntropy_le
