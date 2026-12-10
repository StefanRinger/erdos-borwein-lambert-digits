import LambertDigits.Digits.Laws.CircleEndpoints
import LambertDigits.Digits.Laws.CompoundCharacteristic
import LambertDigits.Digits.Laws.FourierLimits

/-!
# Fourier identification of the actual binary random-series laws

Finite independence gives the finite characteristic products. Dominated
convergence then identifies the characteristic function of the actual almost
surely convergent random series. This closes the link to the analytic products.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws
noncomputable section

def columnCharacteristic (ρ : Measure ℕ) (t : ℝ) : ℂ :=
  ∫ n, phaseChar (t * (n : ℝ)) ∂ρ

theorem integral_binaryPartial_phase (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (t : ℝ) (R : ℕ) :
    (∫ ω, phaseChar (t * ∑ j ∈ range R, binaryTerm j ω) ∂columnProduct ρ) =
      ∏ j ∈ range R, columnCharacteristic ρ (t / (2 : ℝ) ^ (j + 1)) := by
  have hX : iIndepFun (fun j : Fin R => fun ω : BinarySample => ω j) (columnProduct ρ) :=
    iIndepFun.precomp (g := fun j : Fin R => (j : ℕ)) Fin.val_injective
      (iIndepFun_infinitePi (fun _ : ℕ => measurable_id))
  calc
    _ = ∫ ω, ∏ j : Fin R,
        phaseChar ((t / (2 : ℝ) ^ (j.val + 1)) * (ω j : ℝ)) ∂columnProduct ρ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      dsimp only
      rw [mul_sum, phaseChar_sum]
      rw [Fin.prod_univ_eq_prod_range
        (fun j : ℕ => phaseChar ((t / (2 : ℝ) ^ (j + 1)) * (ω j : ℝ))) R]
      apply prod_congr rfl
      intro j _
      congr 1
      unfold binaryTerm
      ring
    _ = ∏ j : Fin R, ∫ ω,
        phaseChar ((t / (2 : ℝ) ^ (j.val + 1)) * (ω j : ℝ)) ∂columnProduct ρ :=
      hX.integral_fun_prod_comp
        (f := fun (j : Fin R) (n : ℕ) => phaseChar ((t / (2 : ℝ) ^ (j.val + 1)) * (n : ℝ)))
        (fun j => (measurable_pi_apply (j : ℕ)).aemeasurable)
        (fun _ => Measurable.of_discrete.aestronglyMeasurable)
    _ = _ := by
      rw [← Fin.prod_univ_eq_prod_range
        (fun j : ℕ => columnCharacteristic ρ (t / (2 : ℝ) ^ (j + 1))) R]
      apply prod_congr rfl
      intro j _
      exact (hasLaw_column ρ j).integral_comp
        (f := fun n : ℕ => phaseChar ((t / (2 : ℝ) ^ (j.val + 1)) * (n : ℝ)))
        Measurable.of_discrete.aestronglyMeasurable

theorem binaryRandomSeries_characteristic_limit (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (t : ℝ) :
    Tendsto (fun R : ℕ => ∏ j ∈ range R,
      columnCharacteristic ρ (t / (2 : ℝ) ^ (j + 1))) atTop
      (𝓝 (∫ ω, phaseChar (t * binaryRandomSeries ω) ∂columnProduct ρ)) := by
  have hlim : Tendsto (fun R : ℕ =>
      ∫ ω, phaseChar (t * ∑ j ∈ range R, binaryTerm j ω) ∂columnProduct ρ) atTop
      (𝓝 (∫ ω, phaseChar (t * binaryRandomSeries ω) ∂columnProduct ρ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro R
      apply Measurable.aestronglyMeasurable
      apply continuous_phaseChar.measurable.comp
      fun_prop
    · exact integrable_const 1
    · intro R
      exact Eventually.of_forall (fun ω => (norm_phaseChar _).le)
    · filter_upwards [summable_binaryTerm_ae ρ hρ] with ω hω
      exact (continuous_phaseChar.tendsto _).comp (hω.hasSum.tendsto_sum_nat.const_mul t)
  simpa only [integral_binaryPartial_phase] using hlim

theorem binaryCircleLaw_characteristic (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (k : ℤ) :
    (∫ x, phaseChar ((k : ℝ) * x) ∂binaryCircleLaw ρ) =
      ∫ ω, phaseChar ((k : ℝ) * binaryRandomSeries ω) ∂columnProduct ρ := by
  have hm : Measurable (fun x : ℝ => phaseChar ((k : ℝ) * x)) :=
    continuous_phaseChar.measurable.comp (measurable_const.mul measurable_id)
  rw [binaryCircleLaw, integral_map (by fun_prop) hm.aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall (fun ω => phaseChar_int_mul_fract k _)

theorem poissonOne_columnCharacteristic (t : ℝ) :
    columnCharacteristic poissonOne t = Complex.exp (phaseChar t - 1) := by
  unfold columnCharacteristic
  calc
    _ = ∫ n : ℕ, phaseChar t ^ n ∂poissonOne := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun n => by dsimp only; rw [mul_comm, phaseChar_nat_mul])
    _ = _ := integral_poissonOne_complex_pow _

theorem poissonOne_binary_column (k : ℤ) (j : ℕ) :
    columnCharacteristic poissonOne ((k : ℝ) / (2 : ℝ) ^ (j + 1)) =
      Complex.exp (betaMinus k j) := by
  rw [poissonOne_columnCharacteristic]
  simp only [betaMinus, binaryColumnCharacter, Nat.cast_one, mul_one]

theorem tau_binary_column (π : MarkDensity) (hπ : marksDensities π) (k : ℤ) (j : ℕ) :
    columnCharacteristic (tauColumnLaw π hπ) ((k : ℝ) / (2 : ℝ) ^ (j + 1)) =
      Complex.exp (betaTau π k j) := by
  rw [columnCharacteristic, tauColumnLaw_characteristic, hπ.betaTau_eq_integerMarkSeries]
  congr 1
  apply tsum_congr
  intro u
  rw [div_mul_eq_mul_div]

theorem unmarkedCircleLaw_fourier (k : ℤ) :
    (∫ x, phaseChar ((k : ℝ) * x) ∂unmarkedCircleLaw) = fourierLimitMinus k := by
  change (∫ x, phaseChar ((k : ℝ) * x) ∂binaryCircleLaw poissonOne) = _
  rw [binaryCircleLaw_characteristic]
  have h := binaryRandomSeries_characteristic_limit poissonOne integrable_poissonOne_natCast (k : ℝ)
  simp only [poissonOne_binary_column] at h
  exact tendsto_nhds_unique h (hasProd_exp_betaMinus k).tendsto_prod_nat

theorem tauCircleLaw_fourier (π : MarkDensity) (hπ : marksDensities π) (k : ℤ) :
    (∫ x, phaseChar ((k : ℝ) * x) ∂tauCircleLaw π hπ) = fourierLimitTau π k := by
  change (∫ x, phaseChar ((k : ℝ) * x) ∂binaryCircleLaw (tauColumnLaw π hπ)) = _
  rw [binaryCircleLaw_characteristic]
  have h := binaryRandomSeries_characteristic_limit (tauColumnLaw π hπ)
    (tauColumnLaw_integrable_natCast π hπ) (k : ℝ)
  simp only [tau_binary_column π hπ] at h
  exact tendsto_nhds_unique h (hπ.hasProd_exp_betaTau k).tendsto_prod_nat

end
end LambertDigits.Digits.Laws

#print axioms LambertDigits.Digits.Laws.unmarkedCircleLaw_fourier
#print axioms LambertDigits.Digits.Laws.tauCircleLaw_fourier
