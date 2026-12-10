import LambertDigits.Probability.LogarithmicKernel

/-! # Finite logarithmic transfer for Corollary

Scale integration is decomposed into a finite sum of exact kernels.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory
namespace LambertDigits.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The logarithmically weighted scale integrand as a finite kernel sum. -/
theorem scales_log_integrand_sum (a : ℕ → E) {u X : ℝ}
    (hu : 1 ≤ u) (huX : u ≤ X) :
    u⁻¹ • scalesMean a u =
      ∑ m ∈ Finset.Ioc 0 ⌊2 * X⌋₊,
        (if u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u then u⁻¹ ^ 2 else 0) • a m := by
  have hu0 : 0 ≤ u := by linarith
  have hX0 : 0 ≤ X := hu0.trans huX
  have he : (Finset.Ioc 0 ⌊2 * X⌋₊).filter
      (fun m : ℕ => u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u) =
        Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    rw [Nat.floor_lt hu0, Nat.le_floor_iff (show 0 ≤ 2 * u by positivity),
      Nat.le_floor_iff (show 0 ≤ 2 * X by positivity)]
    constructor
    · rintro ⟨_, hm⟩
      exact hm
    · intro hm
      refine ⟨⟨?_, ?_⟩, hm⟩
      · have hmr : (0 : ℝ) < m := hu0.trans_lt hm.1
        exact_mod_cast hmr
      · linarith [hm.2]
  rw [scales_mean_eq_ioc a hu0, smul_smul, ← pow_two, Finset.smul_sum]
  rw [← he, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> simp

/-- The exact sum of all weights up to the upper interval endpoint 2X. -/
theorem scales_log_integral_sum (a : ℕ → E) {X : ℝ} (hX : 1 ≤ X) :
    (∫ u in Set.Ioc (1 : ℝ) X, u⁻¹ • scalesMean a u) =
      ∑ m ∈ Finset.Ioc 0 ⌊2 * X⌋₊, scalesLogKernel m X • a m := by
  have hfun : (fun u : ℝ => u⁻¹ • scalesMean a u) =ᵐ[
      volume.restrict (Set.Ioc (1 : ℝ) X)]
      (fun u => ∑ m ∈ Finset.Ioc 0 ⌊2 * X⌋₊,
        (if u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u then u⁻¹ ^ 2 else 0) • a m) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact scales_log_integrand_sum a hu.1.le hu.2
  rw [integral_congr_ae hfun, integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [integral_smul_const]
    rfl
  · intro m _
    exact (scales_log_kernel_integrable m X).smul_const (a m)

/-- Integrability of the scale integrand on each finite interval. -/
theorem scales_log_integrable (a : ℕ → E) {X : ℝ} (hX : 1 ≤ X) :
    IntegrableOn (fun u : ℝ => u⁻¹ • scalesMean a u) (Set.Ioc (1 : ℝ) X) := by
  have hint : IntegrableOn (fun u : ℝ => ∑ m ∈ Finset.Ioc 0 ⌊2 * X⌋₊,
      (if u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u then u⁻¹ ^ 2 else 0) • a m)
      (Set.Ioc (1 : ℝ) X) := by
    apply integrable_finset_sum
    intro m _
    exact (scales_log_kernel_integrable m X).smul_const (a m)
  apply hint.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact (scales_log_integrand_sum a hu.1.le hu.2).symm

#print axioms scales_log_integral_sum

end LambertDigits.Probability
