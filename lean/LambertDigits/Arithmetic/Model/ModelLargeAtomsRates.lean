import LambertDigits.Arithmetic.Model.ModelLargeAtoms
import LambertDigits.Arithmetic.Model.ModelPrimeWeight

/-!
# The literal large-atom rate from the appendix

With η=2xi⁴/logN, the actual independent
reference law satisfies P(D_c>N^(1/2))≤exp(−xi³). The weighted prime
sum is established, and the real thresholds for N and xi are treated
uniformly under xi≤2loglogN. No arithmetic large-atom moment is used.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

def modelCoreExponent (N xi : ℝ) : ℝ := 2 * xi ^ 4 / Real.log N
def modelWindowEnd (N xi : ℝ) : ℝ := Real.exp (Real.log N / xi ^ 4)

theorem model_window_end_eq_rpow {N : ℝ} (hN : 0 < N) (xi : ℝ) :
    modelWindowEnd N xi = N ^ ((xi ^ 4)⁻¹) := by
  rw [Real.rpow_def_of_pos hN]
  rfl

theorem model_core_exponent_nonneg {N xi : ℝ} (hN : 1 < N) :
    0 ≤ modelCoreExponent N xi := by
  unfold modelCoreExponent
  exact div_nonneg (by positivity) (Real.log_pos hN).le

theorem model_core_exponent_log_window {N xi : ℝ} (hN : 1 < N) (hxi : 0 < xi) :
    modelCoreExponent N xi * Real.log (modelWindowEnd N xi) = 2 := by
  unfold modelCoreExponent modelWindowEnd
  rw [Real.log_exp]
  field_simp [ne_of_gt (Real.log_pos hN), ne_of_gt hxi]

/-- All prime factors in the window together cost at most 14. -/
theorem model_core_power_sum_le (P : Finset ℕ) {N xi : ℝ}
    (hN : 1 < N) (hxi : 0 < xi)
    (hWindowRange : modelPrimeWeightThreshold ≤ modelWindowEnd N xi)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ modelWindowEnd N xi) :
    (∑ p ∈ P, ((p : ℝ) ^ modelCoreExponent N xi - 1) / p) ≤ 14 :=
  prime_power_increment_sum_le_fourteen P hWindowRange (model_core_exponent_nonneg hN)
    (model_core_exponent_log_window hN hxi).le hP

/-- The exponential calculation of the appendix rate for finite data. -/
theorem model_core_exponent_le {N xi R S : ℝ} (hN : 1 < N)
    (hxi : 15 ≤ xi) (hR0 : 0 ≤ R) (hR : R ≤ xi ^ 3) (hS : S ≤ 14) :
    -modelCoreExponent N xi * Real.log N / 2 + R * S ≤ -(xi ^ 3) := by
  have hcancel : -modelCoreExponent N xi * Real.log N / 2 = -(xi ^ 4) := by
    unfold modelCoreExponent
    field_simp [ne_of_gt (Real.log_pos hN)]
  rw [hcancel]
  have hRS := mul_le_mul_of_nonneg_left hS hR0
  have hpow := mul_le_mul_of_nonneg_right hxi
    (pow_nonneg (by linarith : 0 ≤ xi) 3)
  nlinarith

namespace ModelLargeAtoms

variable {I : Type} [Fintype I]

/-- The large-atom part of Lemma, now without an analytic theorem parameter.
-/
theorem reference_large_atoms_paper (P : Finset ℕ) {N xi : ℝ}
    (hN : 1 < N) (hxi : 15 ≤ xi) (hT : (Fintype.card I : ℝ) ≤ xi ^ 3)
    (hWindowRange : modelPrimeWeightThreshold ≤ modelWindowEnd N xi)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ modelWindowEnd N xi)
    (hNorm : ∀ p : ↥P, (Fintype.card I : ℝ) / (p.val : ℝ) ≤ 1) :
    (referenceLaw (I := I) (fun p : ↥P => (p.val : ℝ))
      (fun p => by exact_mod_cast (hP p.val p.property).1.one_lt.le) hNorm).eventMass
        (fun v => N ^ (1 / 2 : ℝ) < core (fun p : ↥P => (p.val : ℝ)) v) ≤
          Real.exp (-(xi ^ 3)) := by
  have hS : (∑ p : ↥P, ((p.val : ℝ) ^ modelCoreExponent N xi - 1) / p.val) ≤ 14 := by
    exact (Finset.sum_coe_sort P
      (fun p : ℕ => ((p : ℝ) ^ modelCoreExponent N xi - 1) / p)).le.trans
        (model_core_power_sum_le P hN (by linarith) hWindowRange hP)
  apply (reference_large_atoms_le (I := I) (fun p : ↥P => (p.val : ℝ))
    (fun p => by exact_mod_cast (hP p.val p.property).1.one_lt.le) hNorm
    (modelCoreExponent N xi) (model_core_exponent_nonneg hN) N (by linarith)).trans
  apply Real.exp_le_exp.mpr
  exact model_core_exponent_le hN hxi (Nat.cast_nonneg _) hT hS

end ModelLargeAtoms

/-- The prime threshold is absorbed uniformly by fixed thresholds for N
and xi. The modulus Q and the concrete prime subset play no role. -/
theorem model_core_window_threshold_uniform :
    ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 65 ≤ xi₀ ∧
      ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
        modelPrimeWeightThreshold ≤ modelWindowEnd N xi := by
  obtain ⟨N₀, hN₀, hgap⟩ := model_sieve_window_uniform
  refine ⟨N₀, max 65 (modelPrimeWeightThreshold + 1), hN₀, le_max_left _ _, ?_⟩
  intro N xi hN hxi hupper
  have hxi65 : 65 ≤ xi := (le_max_left _ _).trans hxi
  have hNpos : 0 < N := by linarith
  rw [model_window_end_eq_rpow hNpos]
  exact (model_sieve_fixed_threshold hxi).le.trans
    (hgap N hN xi (by linarith) hupper).le

#print axioms model_core_power_sum_le
#print axioms ModelLargeAtoms.reference_large_atoms_paper
#print axioms model_core_window_threshold_uniform

end LambertDigits.Arithmetic.Model
