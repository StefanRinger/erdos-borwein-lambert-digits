/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfMismatch
import LambertDigits.Correlation.Natural.PhasesInterpolation
import LambertDigits.PrimeInputs.PrimePhases

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface

/-- Paper: lem:half-distance (Lemma E.15), the exact unit-circle distance identity. -/
theorem unitPhase_norm_sub_sq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ^ (2 : ℕ) = 2 * (1 - (z * star w).re) := by
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm z,
    ← Complex.sq_norm w, hz, hw]
  norm_num
  ring

/-- Paper: lem:half-distance (Lemma E.15), squaring separates a nonreal twist.
This pointwise version uses the unit prime values on the selected block. -/
theorem unitPhase_square_comparison {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    1 - (w ^ (2 : ℕ)).re ≤
      8 * (1 - (z * star w).re) + 2 * (1 - (z ^ (2 : ℕ)).re) := by
  have hw2 : ‖w ^ (2 : ℕ)‖ = 1 := by rw [norm_pow, hw]; norm_num
  have hz2 : ‖z ^ (2 : ℕ)‖ = 1 := by rw [norm_pow, hz]; norm_num
  have hnorm : ‖1 - w ^ (2 : ℕ)‖ ≤ ‖1 - z ^ (2 : ℕ)‖ + 2 * ‖z - w‖ := by
    calc
      _ = ‖(1 - z ^ (2 : ℕ)) + (z - w) * (z + w)‖ := by congr 1; ring
      _ ≤ ‖1 - z ^ (2 : ℕ)‖ + ‖(z - w) * (z + w)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        have hsum : ‖z + w‖ ≤ 2 := by simpa only [hz, hw, one_add_one_eq_two] using norm_add_le z w
        nlinarith [mul_le_mul_of_nonneg_left hsum (norm_nonneg (z - w))]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hwid : ‖1 - w ^ (2 : ℕ)‖ ^ (2 : ℕ) = 2 * (1 - (w ^ (2 : ℕ)).re) := by
    rw [norm_sub_rev]
    exact Complex.norm_sub_one_sq_eq_of_norm_eq_one hw2
  have hzid : ‖1 - z ^ (2 : ℕ)‖ ^ (2 : ℕ) = 2 * (1 - (z ^ (2 : ℕ)).re) := by
    rw [norm_sub_rev]
    exact Complex.norm_sub_one_sq_eq_of_norm_eq_one hz2
  have hzw := unitPhase_norm_sub_sq hz hw
  nlinarith [sq_nonneg (‖1 - z ^ (2 : ℕ)‖ - 2 * ‖z - w‖)]

/-- Paper: lem:half-distance (Lemma E.15), the squared near-half phase is quadratically close to one. -/
theorem halfPhase_square_error {δ θ : ℝ}
    (hnear : PhaseDistanceAtMost δ (θ - 1 / 2)) :
    1 - (ePhase θ ^ (2 : ℕ)).re ≤ 8 * Real.pi ^ (2 : ℕ) * δ ^ (2 : ℕ) := by
  obtain ⟨k, hk⟩ := hnear
  let v : ℝ := θ - 1 / 2 - (k : ℝ)
  have hv : |v| ≤ δ := hk
  have hδ : 0 ≤ δ := (abs_nonneg v).trans hv
  have hphase : (ePhase θ ^ (2 : ℕ)).re = Real.cos (4 * Real.pi * v) := by
    rw [LambertDigits.Correlation.Natural.ePhase_eq_ePhase, ← LambertDigits.Correlation.Natural.ePhase_nat_mul 2 θ]
    simp only [LambertDigits.Collision.ePhase, Complex.exp_ofReal_mul_I_re, Nat.cast_ofNat]
    rw [show 2 * Real.pi * (2 * θ) =
      4 * Real.pi * v + (((2 * k + 1 : ℤ) : ℝ) * (2 * Real.pi)) by dsimp [v]; push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  rw [hphase, show 4 * Real.pi * v = 2 * (2 * Real.pi * v) by ring,
    Real.cos_two_mul_eq_one_sub]
  have hsin := Real.abs_sin_le_abs (x := 2 * Real.pi * v)
  have hsin2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hv2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
  simp only [sq_abs] at hsin2 hv2
  nlinarith [mul_le_mul_of_nonneg_left hv2 (sq_nonneg Real.pi)]

/-- Paper: lem:half-distance (Lemma E.15), active mismatches have numerator at least one near the half phase. -/
theorem halfPhase_re_nonpos {δ θ : ℝ}
    (hnear : PhaseDistanceAtMost δ (θ - 1 / 2)) (hδ : δ ≤ 1 / 4) :
    (ePhase θ).re ≤ 0 := by
  obtain ⟨k, hk⟩ := hnear
  let v : ℝ := θ - 1 / 2 - (k : ℝ)
  have hv : |v| ≤ 1 / 4 := hk.trans hδ
  have harg : |2 * Real.pi * v| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * Real.pi)]
  have hcos := Real.cos_nonneg_of_mem_Icc (abs_le.mp harg)
  rw [ePhase, Complex.exp_ofReal_mul_I_re,
    show 2 * Real.pi * θ = 2 * Real.pi * v + Real.pi + (k : ℝ) * (2 * Real.pi) by dsimp [v]; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  linarith

#print axioms unitPhase_square_comparison
#print axioms halfPhase_square_error
#print axioms halfPhase_re_nonpos
end LambertDigits.Correlation.Construction
