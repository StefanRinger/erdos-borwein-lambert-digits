import LambertDigits.Digits.Laws.CircleFourier
import LambertDigits.Digits.Laws.ReflectionWords

/-!
# From logarithmic Fourier averages to the circle law

The empirical measures use exactly the original weights
`1 / (m * log N)`. Their total mass need not be one for finite N.
-/

open Finset Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace LambertDigits.Digits.Laws

noncomputable section

theorem fourier_eq_circlePhase (k : ℤ) (z : UnitAddCircle) :
    fourier (T := (1 : ℝ)) k z = circlePhase k z := by
  calc
    fourier k z = fourier k (circleRep z : UnitAddCircle) := by rw [coe_circleRep]
    _ = phaseChar ((k : ℝ) * circleRep z) := fourier_unit_coe k (circleRep z)
    _ = circlePhase k z := rfl

/-- The public circle API with the same sign convention as the paper. -/
theorem finiteMeasure_tendsto_of_circleFourier {ι : Type*} {L : Filter ι}
    {μs : ι → FiniteMeasure UnitAddCircle} {ν : FiniteMeasure UnitAddCircle}
    (h : ∀ k : ℤ, Tendsto (fun i => circleFourier (μs i) k) L (𝓝 (circleFourier ν k))) :
    Tendsto μs L (𝓝 ν) := by
  apply finiteMeasure_tendsto_of_fourier
  intro k
  simpa only [fourier_eq_circlePhase, circleFourier] using h k

/-- Fourier evaluation of each finite weighted orbit distribution. -/
theorem circleFourier_weightedCircleEmpirical (B : ℕ) (α : ℝ) (s : Finset ℕ)
    (w : ℕ → ℝ≥0) (k : ℤ) :
    circleFourier (weightedCircleEmpirical B α s w) k =
      ∑ m ∈ s, ((w m : ℝ) : ℂ) * phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α)) := by
  unfold circleFourier weightedCircleEmpirical
  rw [FiniteMeasure.toMeasure_sum, integral_finsetSum_measure]
  · apply sum_congr rfl
    intro m hm
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
    change (w m : ℝ) • (∫ z, circlePhase k z ∂Measure.dirac (circleOrbit B α m)) = _
    rw [integral_dirac]
    simp only [circleOrbit, circlePhase_coe, Complex.real_smul]
  · intro m hm
    exact (BoundedContinuousFunction.mkOfCompact
      (⟨circlePhase k, continuous_circlePhase k⟩ : C(UnitAddCircle, ℂ))).integrable
        ((w m • circlePointMass (circleOrbit B α m) : FiniteMeasure UnitAddCircle) :
          Measure UnitAddCircle)

/-- Nonnegative original weights; the values N=0,1 are harmlessly defined as zero. -/
def logCircleWeight (N m : ℕ) : ℝ≥0 :=
  Real.toNNReal (1 / ((m : ℝ) * Real.log (N : ℝ)))

theorem logCircleWeight_coe {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    (logCircleWeight N m : ℝ) = 1 / ((m : ℝ) * Real.log (N : ℝ)) := by
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  unfold logCircleWeight
  rw [Real.coe_toNNReal]
  positivity

def logCircleEmpirical (B : ℕ) (α : ℝ) (N : ℕ) : FiniteMeasure UnitAddCircle :=
  weightedCircleEmpirical B α (Icc 1 N) (logCircleWeight N)

/-- No renormalization: the empirical Fourier integral is exactly the logarithmic average. -/
theorem circleFourier_logCircleEmpirical (B : ℕ) (α : ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    circleFourier (logCircleEmpirical B α N) k =
      logMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))) N := by
  rw [logCircleEmpirical, circleFourier_weightedCircleEmpirical]
  unfold logMean
  rw [sum_div]
  apply sum_congr rfl
  intro m hm
  rw [logCircleWeight_coe hN]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- All logarithmic Fourier limits give weak convergence of the logarithmic
orbit measures with unchanged weights. -/
theorem logCircleEmpirical_tendsto_of_fourier (B : ℕ) (α : ℝ)
    {ν : FiniteMeasure UnitAddCircle}
    (h : ∀ k : ℤ,
      Tendsto (logMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))))
        atTop (𝓝 (circleFourier ν k))) :
    Tendsto (logCircleEmpirical B α) atTop (𝓝 ν) := by
  apply finiteMeasure_tendsto_of_circleFourier
  intro k
  apply (h k).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  exact (circleFourier_logCircleEmpirical B α hN k).symm

/-- Logarithmic frequency of an arbitrary circle set with original weights. -/
def logCircleFrequency (B : ℕ) (α : ℝ) (E : Set UnitAddCircle) (N : ℕ) : ℝ :=
  (∑ m ∈ (Icc 1 N).filter (fun m => circleOrbit B α m ∈ E), (1 : ℝ) / m) /
    Real.log (N : ℝ)

theorem logCircleFrequency_eq_empirical (B : ℕ) (α : ℝ) (E : Set UnitAddCircle)
    {N : ℕ} (hN : 2 ≤ N) :
    (logCircleEmpirical B α N E : ℝ) = logCircleFrequency B α E N := by
  rw [logCircleEmpirical, weightedCircleEmpirical_apply]
  unfold logCircleFrequency
  rw [NNReal.coe_sum, sum_filter, sum_div]
  apply sum_congr rfl
  intro m hm
  by_cases hmem : circleOrbit B α m ∈ E
  · simp only [if_pos hmem, logCircleWeight_coe hN, div_div]
  · simp only [if_neg hmem, NNReal.coe_zero, zero_div]

/-- Fourier limits give frequencies of all continuity sets of the limiting measure. -/
theorem logCircleFrequency_tendsto_of_fourier (B : ℕ) (α : ℝ)
    {ν : FiniteMeasure UnitAddCircle}
    (h : ∀ k : ℤ,
      Tendsto (logMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))))
        atTop (𝓝 (circleFourier ν k)))
    {E : Set UnitAddCircle} (hE : (ν : Measure UnitAddCircle) (frontier E) = 0) :
    Tendsto (logCircleFrequency B α E) atTop (𝓝 (ν E : ℝ)) := by
  have hw := logCircleEmpirical_tendsto_of_fourier B α h
  have he := finiteMeasure_tendsto_apply_of_null_frontier hw hE
  have hr := NNReal.continuous_coe.tendsto _ |>.comp he
  apply hr.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  exact logCircleFrequency_eq_empirical B α E hN

/-- In particular, all half-open interval frequencies converge when the limit is atomless. -/
theorem logIntervalFrequency_tendsto_of_fourier (B : ℕ) (α : ℝ)
    {ν : FiniteMeasure UnitAddCircle} [NullSingletonClass (ν : Measure UnitAddCircle)]
    (h : ∀ k : ℤ,
      Tendsto (logMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))))
        atTop (𝓝 (circleFourier ν k))) (a b : ℝ) :
    Tendsto (logCircleFrequency B α (circleCylinder a b)) atTop
      (𝓝 (ν (circleCylinder a b) : ℝ)) :=
  logCircleFrequency_tendsto_of_fourier B α h (measure_frontier_circleCylinder_zero ν a b)

/-- The word definition is `wordAt`. -/
def logWordFrequency (B r : ℕ) (α : ℝ) (v N : ℕ) : ℝ :=
  (∑ m ∈ (Icc 1 N).filter (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v),
      (1 : ℝ) / m) / Real.log (N : ℝ)

theorem logWordFrequency_eq_circle {B : ℕ} (hB : 0 < B) (r v : ℕ) (α : ℝ) (N : ℕ) :
    logWordFrequency B r α v N = logCircleFrequency B α
      (circleCylinder ((v : ℝ) / (B : ℝ) ^ r) (((v : ℝ) + 1) / (B : ℝ) ^ r)) N := by
  unfold logWordFrequency logCircleFrequency
  simp_rw [circleOrbit_mem_wordCylinder hB]

/-- Logarithmic frequency of every fixed base word from the atomless circle law. -/
theorem logWordFrequency_tendsto_of_fourier {B : ℕ} (hB : 0 < B) (α : ℝ)
    {ν : FiniteMeasure UnitAddCircle} [NullSingletonClass (ν : Measure UnitAddCircle)]
    (h : ∀ k : ℤ,
      Tendsto (logMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))))
        atTop (𝓝 (circleFourier ν k))) (r v : ℕ) :
    Tendsto (logWordFrequency B r α v) atTop
      (𝓝 (ν (circleCylinder ((v : ℝ) / (B : ℝ) ^ r)
        (((v : ℝ) + 1) / (B : ℝ) ^ r)) : ℝ)) := by
  have heq : logWordFrequency B r α v = logCircleFrequency B α
      (circleCylinder ((v : ℝ) / (B : ℝ) ^ r) (((v : ℝ) + 1) / (B : ℝ) ^ r)) :=
    funext (logWordFrequency_eq_circle hB r v α)
  rw [heq]
  exact logIntervalFrequency_tendsto_of_fourier B α h
    ((v : ℝ) / (B : ℝ) ^ r) (((v : ℝ) + 1) / (B : ℝ) ^ r)

/-- The same logarithmic word frequency at an arbitrary real upper endpoint. -/
def logWordFrequencyReal (B r : ℕ) (α : ℝ) (v : ℕ) (X : ℝ) : ℝ :=
  (∑ m ∈ (Icc 1 ⌊X⌋₊).filter (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v),
      (1 : ℝ) / m) / Real.log X

theorem logMean_wordIndicator_eq (B r : ℕ) (α : ℝ) (v N : ℕ) :
    logMean (fun m => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v then (1 : ℂ) else 0) N =
      (logWordFrequency B r α v N : ℂ) := by
  unfold logMean logWordFrequency
  push_cast
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro m hm
  split_ifs <;> simp

theorem logMeanReal_wordIndicator_eq (B r : ℕ) (α : ℝ) (v : ℕ) (X : ℝ) :
    logMeanReal (fun m => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v then (1 : ℂ) else 0) X =
      (logWordFrequencyReal B r α v X : ℂ) := by
  unfold logMeanReal logWordFrequencyReal
  push_cast
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro m hm
  split_ifs <;> simp

theorem logWordFrequencyReal_tendsto_of_nat (B r : ℕ) (α : ℝ) (v : ℕ) {b : ℝ}
    (h : Tendsto (logWordFrequency B r α v) atTop (𝓝 b)) :
    Tendsto (logWordFrequencyReal B r α v) atTop (𝓝 b) := by
  have hc := (Complex.continuous_ofReal.tendsto b).comp h
  have hn : Tendsto
      (logMean (fun m => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v then (1 : ℂ) else 0))
      atTop (𝓝 (b : ℂ)) := by
    change Tendsto (fun N : ℕ =>
      logMean (fun m => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v then (1 : ℂ) else 0) N)
      atTop (𝓝 (b : ℂ))
    simpa only [Function.comp_def, logMean_wordIndicator_eq] using hc
  have hr := logMeanReal_tendsto_iff.2 hn
  have hre := (Complex.continuous_re.tendsto (b : ℂ)).comp hr
  simpa only [Function.comp_def, logMeanReal_wordIndicator_eq, Complex.ofReal_re] using hre

/-- Real endpoints: all logarithmic Fourier limits imply each word frequency. -/
theorem logWordFrequencyReal_tendsto_of_fourier {B : ℕ} (hB : 0 < B) (α : ℝ)
    {ν : FiniteMeasure UnitAddCircle} [NullSingletonClass (ν : Measure UnitAddCircle)]
    (h : ∀ k : ℤ,
      Tendsto (logMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))))
        atTop (𝓝 (circleFourier ν k))) (r v : ℕ) :
    Tendsto (logWordFrequencyReal B r α v) atTop
      (𝓝 (ν (circleCylinder ((v : ℝ) / (B : ℝ) ^ r)
        (((v : ℝ) + 1) / (B : ℝ) ^ r)) : ℝ)) :=
  logWordFrequencyReal_tendsto_of_nat B r α v
    (logWordFrequency_tendsto_of_fourier hB α h r v)

/-- A finite occurrence set has logarithmic word frequency zero. -/
theorem logWordFrequency_tendsto_zero_of_finite (B r : ℕ) (α : ℝ) (v : ℕ)
    (hfin : Set.Finite {m : ℕ | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v}) :
    Tendsto (logWordFrequency B r α v) atTop (𝓝 0) := by
  let C : ℝ := ∑ m ∈ hfin.toFinset, (1 : ℝ) / m
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC : Tendsto (fun N : ℕ => C / Real.log (N : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hlog.inv_tendsto_atTop.const_mul C
  apply squeeze_zero_norm' _ hC
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hsub : (Icc 1 N).filter (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v) ⊆
      hfin.toFinset := by
    intro m hm
    exact hfin.mem_toFinset.2 (mem_filter.mp hm).2
  have hnum :
      (∑ m ∈ (Icc 1 N).filter (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v),
        (1 : ℝ) / m) ≤ C :=
    sum_le_sum_of_subset_of_nonneg hsub (fun m hm hnot => by positivity)
  have hn : 0 ≤ logWordFrequency B r α v N := by
    unfold logWordFrequency
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact div_le_div_of_nonneg_right hnum hlogN.le

/-- Positive logarithmic word mass forces infinitely many actual occurrences. -/
theorem infinite_word_occurrences_of_logFrequency (B r : ℕ) (α : ℝ) (v : ℕ)
    {b : ℝ} (hb : 0 < b)
    (h : Tendsto (logWordFrequency B r α v) atTop (𝓝 b)) :
    Set.Infinite {m : ℕ | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v} := by
  by_contra hnot
  have hz := logWordFrequency_tendsto_zero_of_finite B r α v (Set.not_infinite.mp hnot)
  have heq := tendsto_nhds_unique h hz
  linarith

end
end LambertDigits.Digits.Laws
