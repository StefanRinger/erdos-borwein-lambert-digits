import LambertDigits.Pairs.Arithmetic.CountingWindowDefinitions
import LambertDigits.Additive.PhaseCountTestAlgebra

/-! # Equal mixtures of the original finite phase samples -/
noncomputable section
open Finset Filter MeasureTheory LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical NNReal ENNReal BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The actual equal mixture of the phase probability measures. -/
def equalPhaseMixture {k q : ℕ}
    (ν : Fin q → ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) :=
  (∑ ψ, (ν ψ).toFiniteMeasure).normalize

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem phaseMeasureSumMass {k q : ℕ}
    (ν : Fin q → ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) :
    (∑ ψ, (ν ψ).toFiniteMeasure).mass = q := by
  apply ENNReal.coe_injective
  simp only [FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_sum,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    Measure.coe_finsetSum, Finset.sum_apply, measure_univ, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ENNReal.coe_natCast]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The normalization is exactly 1/q, with the original phase laws. -/
theorem equalPhaseMixtureIntegral {k q : ℕ} (hq : 0 < q)
    (ν : Fin q → ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))
    (g : EuclideanSpace ℝ (Fin k) →ᵇ ℂ) :
    (∫ x, g x ∂(equalPhaseMixture ν : Measure _)) =
      (q : ℂ)⁻¹ * ∑ ψ, ∫ x, g x ∂(ν ψ : Measure _) := by
  have hne : (∑ ψ, (ν ψ).toFiniteMeasure) ≠ 0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    rw [phaseMeasureSumMass]
    exact_mod_cast hq.ne'
  rw [equalPhaseMixture, FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hne,
    integral_smul_nnreal_measure, phaseMeasureSumMass, FiniteMeasure.toMeasure_sum,
    integral_finsetSum_measure (fun ψ _ => g.integrable _)]
  simp [NNReal.smul_def, Complex.real_smul]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
Exact finite partition identity, including empty phase cells. -/
theorem finitePartitionMean {q : ℕ} (s : Finset ℕ) (phase : ℕ → Fin q)
    (f : ℕ → ℂ) :
    (∑ ψ, (((s.filter (fun n => phase n = ψ)).card : ℂ)/(s.card : ℂ)) *
      meanFinC (s.filter (fun n => phase n = ψ)) f) = meanFinC s f := by
  have hp : (∑ ψ, ∑ n ∈ s.filter (fun n => phase n = ψ), f n) =
      ∑ n ∈ s, f n := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    simp
  calc
    _ = (s.card : ℂ)⁻¹ * ∑ ψ, ∑ n ∈ s.filter (fun n => phase n = ψ), f n := by
      rw [mul_sum]
      apply sum_congr rfl
      intro ψ hψ
      by_cases hz : (s.filter (fun n => phase n = ψ)).card = 0
      · have he := Finset.card_eq_zero.mp hz
        simp [he, meanFinC]
      · have hzC : ((s.filter (fun n => phase n = ψ)).card : ℂ) ≠ 0 := by
          exact_mod_cast hz
        unfold meanFinC
        field_simp
    _ = _ := by rw [hp]; simp only [meanFinC, div_eq_mul_inv]; ring

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
Weak convergence in every cell of an actual finite partition, together
with its genuine asymptotic masses, gives the original uniform sample. -/
theorem finitePartitionWeak {k q : ℕ} (hq : 0 < q) {l : Filter ℝ}
    (s : ℝ → Finset ℕ) (phase : ℕ → Fin q) (a : ℕ → Fin k → ℕ)
    (ν : Fin q → ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))
    (hne : ∀ᶠ Y in l, (s Y).Nonempty ∧
      ∀ ψ : Fin q, ((s Y).filter (fun n => phase n = ψ)).Nonempty)
    (hweight : ∀ ψ : Fin q,
      Tendsto (fun Y => (((s Y).filter (fun n => phase n = ψ)).card : ℂ) /
        ((s Y).card : ℂ)) l (𝓝 ((q : ℂ)⁻¹)))
    (hphase : ∀ ψ : Fin q,
      Tendsto (fun Y => uniformCountLaw ((s Y).filter (fun n => phase n = ψ)) a)
        l (𝓝 (ν ψ))) :
    Tendsto (fun Y => uniformCountLaw (s Y) a) l (𝓝 (equalPhaseMixture ν)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro g
  rw [equalPhaseMixtureIntegral hq]
  have hh := tendsto_finset_sum univ (fun ψ _ => (hweight ψ).mul
    ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      (hphase ψ) g))
  have hh' : Tendsto (fun Y => ∑ ψ, (((s Y).filter
      (fun n => phase n = ψ)).card : ℂ) / ((s Y).card : ℂ) *
        ∫ x, g x ∂(uniformCountLaw ((s Y).filter (fun n => phase n = ψ)) a : Measure _))
      l (𝓝 ((q : ℂ)⁻¹ * ∑ ψ, ∫ x, g x ∂(ν ψ : Measure _))) := by
    simpa only [mul_sum] using hh
  apply hh'.congr'
  filter_upwards [hne] with Y hY
  have he : ∀ ψ : Fin q,
      (∫ x, g x ∂(uniformCountLaw ((s Y).filter (fun n => phase n = ψ)) a : Measure _)) =
        meanFinC ((s Y).filter (fun n => phase n = ψ))
          (fun n => g (natCountVector (a n))) := by
    intro ψ
    rw [uniformCountLawEq _ (hY.2 ψ),
      finset_vector_distribution_integral_c _ _ _ _ g.continuous.measurable]
  simp_rw [he]
  rw [uniformCountLawEq _ hY.1,
    finset_vector_distribution_integral_c _ _ _ _ g.continuous.measurable]
  exact finitePartitionMean (s Y) phase _

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The original residue sample has mass 1/q on every real scale. -/
theorem originalPhaseMass {q : ℕ} (hq : 0 < q) (ψ : Fin q) :
    Tendsto (fun Y : ℝ => ((LambertDigits.Binary.phasePositions q ψ.val Y).card : ℝ)/Y)
      atTop (𝓝 ((q : ℝ)⁻¹)) := by
  have he (Y : ℝ) : LambertDigits.Arithmetic.Model.initialClass Y q ψ.val =
      LambertDigits.Binary.phasePositions q ψ.val Y := by
    ext n
    simp only [LambertDigits.Arithmetic.Model.initialClass, LambertDigits.Arithmetic.Model.sample, LambertDigits.Binary.phasePositions,
      mem_filter, Nat.ModEq, Nat.mod_eq_of_lt ψ.isLt]
  have hh : Tendsto (fun Y : ℝ =>
      ((q : ℝ)*(LambertDigits.Binary.phasePositions q ψ.val Y).card)/Y) atTop (𝓝 1) := by
    simpa only [LambertDigits.Additive.phaseDyadicOneEqClass, he] using
      LambertDigits.Additive.phaseDyadicOneTendsto hq ψ
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd := hh.div_const (q : ℝ)
  convert hd using 1
  · funext Y
    rw [div_right_comm, mul_div_cancel_left₀ _ hqR]
  · simp

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem originalFullMass :
    Tendsto (fun Y : ℝ => ((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).card : ℝ)/Y)
      atTop (𝓝 1) := by
  simpa [LambertDigits.Binary.phasePositions, Nat.mod_one] using originalPhaseMass (by decide) (0 : Fin 1)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
These are the literal phase weights inside the same full finite sample. -/
theorem originalPhaseWeight {q : ℕ} (hq : 0 < q) (ψ : Fin q) :
    Tendsto (fun Y : ℝ => ((LambertDigits.Binary.phasePositions q ψ.val Y).card : ℂ) /
      ((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).card : ℂ)) atTop (𝓝 ((q : ℂ)⁻¹)) := by
  have hh := (originalPhaseMass hq ψ).div originalFullMass (by norm_num)
  have hr : Tendsto (fun Y : ℝ => ((LambertDigits.Binary.phasePositions q ψ.val Y).card : ℝ) /
      ((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).card : ℝ)) atTop (𝓝 ((q : ℝ)⁻¹)) := by
    have hd : Tendsto (fun Y : ℝ =>
        (((LambertDigits.Binary.phasePositions q ψ.val Y).card : ℝ)/Y) /
        (((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).card : ℝ)/Y)) atTop (𝓝 ((q : ℝ)⁻¹)) := by
      simpa only [Pi.div_def, div_one] using hh
    apply hd.congr'
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with Y hY
    exact div_div_div_cancel_right₀ hY _ _
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_inv] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp hr

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
Convergence of each original uniform phase gives convergence of the
original full uniform dyadic sample to the equal phase mixture. -/
theorem originalPhaseMixtureWeak {k q : ℕ} (hq : 0 < q)
    {l : Filter ℝ} (hl : l ≤ atTop) (a : ℕ → Fin k → ℕ)
    (ν : Fin q → ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))
    (hphase : ∀ ψ : Fin q,
      Tendsto (fun Y => uniformCountLaw (LambertDigits.Binary.phasePositions q ψ.val Y) a)
        l (𝓝 (ν ψ))) :
    Tendsto (fun Y => uniformCountLaw (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) a)
      l (𝓝 (equalPhaseMixture ν)) := by
  let phase : ℕ → Fin q := fun n => ⟨n % q, Nat.mod_lt n hq⟩
  have he (Y : ℝ) (ψ : Fin q) :
      (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun n => phase n = ψ) =
        LambertDigits.Binary.phasePositions q ψ.val Y := by
    ext n
    simp only [LambertDigits.Binary.phasePositions, mem_filter, Fin.ext_iff, phase]
  apply finitePartitionWeak hq (fun Y => Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) phase a ν
  · filter_upwards [(eventually_ge_atTop (2*(q : ℝ))).filter_mono hl] with Y hY
    have hp (ψ : Fin q) : (LambertDigits.Binary.phasePositions q ψ.val Y).Nonempty :=
      Finset.card_pos.mp (LambertDigits.Binary.phasePositions_card_pos hq ψ.isLt hY)
    refine ⟨?_, fun ψ => by rw [he]; exact hp ψ⟩
    exact (hp ⟨0,hq⟩).mono (Finset.filter_subset _ _)
  · intro ψ
    simpa only [he] using (originalPhaseWeight hq ψ).mono_left hl
  · intro ψ
    simpa only [he] using hphase ψ

end LambertDigits.Pairs.Arithmetic
