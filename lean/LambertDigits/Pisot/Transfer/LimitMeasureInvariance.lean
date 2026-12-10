import LambertDigits.Pisot.Transfer.WeakTorusMean

/-!
# Invariance of actual weak dyadic orbit limits

The two endpoint terms in a consecutive orbit average are estimated
explicitly. Every weak cluster probability is then invariant under the
actual integer torus endomorphism; no entropy input is used here.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology BigOperators ENNReal

namespace LambertDigits.Pisot.Transfer

theorem sum_Ioc_shift_difference (a : ℕ → ℝ) {l n : ℕ} (hln : l ≤ n) :
    (∑ m ∈ Ioc l n, (a (m + 1) - a m)) = a (n + 1) - a (l + 1) := by
  induction n, hln using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
      rw [sum_Ioc_succ_top hn, ih]
      ring

theorem realFiniteMean_shift_difference (a : ℕ → ℝ) {l n : ℕ} (hln : l ≤ n) :
    realFiniteMean (Ioc l n) (fun m => a (m + 1)) - realFiniteMean (Ioc l n) a =
      (a (n + 1) - a (l + 1)) / ((Ioc l n).card : ℝ) := by
  rw [realFiniteMean, realFiniteMean, ← sub_div, ← sum_sub_distrib,
    sum_Ioc_shift_difference a hln]

theorem positions_card_tendsto :
    Tendsto (fun Y : ℝ => ((LambertDigits.Foundations.Entropy.positions Y).card : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max 1 (b + 1))] with Y hY
  have hY1 : 1 ≤ Y := (le_max_left _ _).trans hY
  have hb : b + 1 ≤ Y := (le_max_right _ _).trans hY
  have hc : Y - 1 ≤ ((LambertDigits.Foundations.Entropy.positions Y).card : ℝ) :=
    LambertDigits.Averages.dyadicSet_card_ge hY1
  linarith

theorem dyadic_shift_difference_tendsto (a : ℕ → ℝ) {M : ℝ}
    (ha : ∀ n, |a n| ≤ M) :
    Tendsto (fun Y : ℝ =>
      realFiniteMean (LambertDigits.Foundations.Entropy.positions Y) (fun n => a (n + 1)) -
        realFiniteMean (LambertDigits.Foundations.Entropy.positions Y) a) atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y : ℝ => 2 * M / ((LambertDigits.Foundations.Entropy.positions Y).card : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop positions_card_tendsto
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  have hfloor : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_le_floor (by linarith)
  change ‖realFiniteMean (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (fun n => a (n + 1)) -
    realFiniteMean (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) a‖ ≤ _
  rw [realFiniteMean_shift_difference a hfloor, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) from Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (abs_sub _ _).trans (by linarith [ha (⌊2 * Y⌋₊ + 1), ha (⌊Y⌋₊ + 1)])

theorem finiteOrbitMeasure_integral_real {q : ℕ}
    (x : ℕ → UnitAddTorus (Fin q)) (s : Finset ℕ)
    (F : UnitAddTorus (Fin q) → ℝ) :
    (∫ z, F z ∂finiteOrbitMeasure x s) = realFiniteMean s (fun n => F (x n)) := by
  rw [finiteOrbitMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    realFiniteMean, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem dyadic_real_test_tendsto {q : ℕ}
    (x : ℕ → UnitAddTorus (Fin q)) {Y : ℕ → ℝ}
    (hY : Tendsto Y atTop atTop) {ν : ProbabilityMeasure (UnitAddTorus (Fin q))}
    (hν : Tendsto (fun j => dyadicOrbitLaw x (Y j)) atTop (𝓝 ν))
    (F : BoundedContinuousFunction (UnitAddTorus (Fin q)) ℝ) :
    Tendsto (fun j => realFiniteMean (LambertDigits.Foundations.Entropy.positions (Y j)) (fun n => F (x n)))
      atTop (𝓝 (∫ z, F z ∂(ν : Measure (UnitAddTorus (Fin q))))) := by
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν F
  apply htest.congr'
  filter_upwards [hY.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
  rw [dyadicOrbitLaw_coe x hj, finiteOrbitMeasure_integral_real]

/-- Invariance of every genuine weak limit along scales tending to infinity. -/
theorem measurePreserving_of_dyadic_limit {q : ℕ}
    (T : UnitAddTorus (Fin q) → UnitAddTorus (Fin q)) (hT : Continuous T)
    (x : ℕ → UnitAddTorus (Fin q)) (hx : ∀ n, x (n + 1) = T (x n))
    {Y : ℕ → ℝ} (hY : Tendsto Y atTop atTop)
    {ν : ProbabilityMeasure (UnitAddTorus (Fin q))}
    (hν : Tendsto (fun j => dyadicOrbitLaw x (Y j)) atTop (𝓝 ν)) :
    MeasurePreserving T (ν : Measure (UnitAddTorus (Fin q)))
      (ν : Measure (UnitAddTorus (Fin q))) := by
  have htest (F : BoundedContinuousFunction (UnitAddTorus (Fin q)) ℝ) :
      (∫ z, F (T z) ∂(ν : Measure (UnitAddTorus (Fin q)))) =
        ∫ z, F z ∂(ν : Measure (UnitAddTorus (Fin q))) := by
    have hbase := dyadic_real_test_tendsto x hY hν F
    have hshift := dyadic_real_test_tendsto x hY hν
      (F.compContinuous ⟨T, hT⟩)
    have hstep (n : ℕ) : F (T (x n)) = F (x (n + 1)) := congrArg F (hx n).symm
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      hstep] at hshift
    have hzero := (dyadic_shift_difference_tendsto (fun n => F (x n))
      (M := ‖F‖) (fun n => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (x n))).comp hY
    exact sub_eq_zero.mp (tendsto_nhds_unique (hshift.sub hbase) hzero)
  let νT : FiniteMeasure (UnitAddTorus (Fin q)) :=
    ⟨(ν : Measure (UnitAddTorus (Fin q))).map T, inferInstance⟩
  have heq : νT = ν.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro F
    change (∫ z, F z ∂(ν : Measure (UnitAddTorus (Fin q))).map T) = _
    rw [integral_map hT.measurable.aemeasurable F.continuous.aestronglyMeasurable]
    exact htest F
  exact ⟨hT.measurable, congrArg (fun η : FiniteMeasure (UnitAddTorus (Fin q)) =>
    (η : Measure (UnitAddTorus (Fin q)))) heq⟩

theorem torus_cluster_law_invariant {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (x : UnitAddTorus (Fin q))
    {ν : ProbabilityMeasure (UnitAddTorus (Fin q))}
    (hν : MapClusterPt ν atTop (dyadicOrbitLaw (matrixOrbit A x))) :
    MeasurePreserving (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)
      (ν : Measure (UnitAddTorus (Fin q))) (ν : Measure (UnitAddTorus (Fin q))) := by
  obtain ⟨Y, hlim, hY⟩ := hν.exists_seq_tendsto
  apply measurePreserving_of_dyadic_limit (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)
    (LambertDigits.Pisot.Geometry.integerTorusEndomorphism_continuous A) (matrixOrbit A x) _ hY hlim
  intro n
  exact Function.iterate_succ_apply' _ n x

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.positions_card_tendsto
#print axioms LambertDigits.Pisot.Transfer.dyadic_shift_difference_tendsto
#print axioms LambertDigits.Pisot.Transfer.measurePreserving_of_dyadic_limit
#print axioms LambertDigits.Pisot.Transfer.torus_cluster_law_invariant
