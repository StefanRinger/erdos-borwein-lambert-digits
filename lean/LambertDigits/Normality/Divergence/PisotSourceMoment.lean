import LambertDigits.Normality.Divergence.ActiveMean
import LambertDigits.Normality.Divergence.ActiveScaleComparison
import LambertDigits.Normality.Divergence.MomentGrowth
import LambertDigits.Pisot.Transfer.AdditiveTruncation

noncomputable section
open Finset Filter LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence

/-- Paper: lem:truncation (Lemma A.12), the signed zero extension commutes
    with the prescribed positive fractional moment. -/
theorem zeroExtendedCoefficient_fractional (u : ℕ → ℤ) {η : ℝ}
    (hη : 0 < η) (j : ℤ) :
    |LambertDigits.Pisot.Transfer.zeroExtendedCoefficient (fun n => (u n : ℝ)) j| ^ η =
      |LambertDigits.Pisot.Transfer.zeroExtendedCoefficient (fun n => |(u n : ℝ)| ^ η) j| := by
  by_cases hj : 0 < j
  · simp only [LambertDigits.Pisot.Transfer.zeroExtendedCoefficient, if_pos hj,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  · simp only [LambertDigits.Pisot.Transfer.zeroExtendedCoefficient, if_neg hj, abs_zero,
      Real.zero_rpow hη.ne']

/-- Paper: lem:active-mean (Lemma F.4) and lem:truncation (Lemma A.12),
    the actual two-stage arithmetic source has the active fractional moment
    uniformly over the full signed shift range. -/
theorem pisotActiveSourceMomentBound {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q D e : ℕ} {j : ℤ},
      0 < N → 0 < Q → 0 < e → e ≤ D →
      4 * (Q : ℝ) ≤ N → |(j : ℝ)| ≤ N →
      (∑ n ∈ LambertDigits.Arithmetic.Model.sample (N : ℝ), LambertDigits.Arithmetic.Model.pointMass (N : ℝ) Q n *
        |LambertDigits.Pisot.Transfer.zeroExtendedCoefficient (fun m => (u m : ℝ))
          ((LambertDigits.Arithmetic.Model.coverIndex e n : ℤ) + j)| ^ d.tailExponent) ≤
        C * (D : ℝ) * Real.exp (d.activeScale (4 * (N : ℝ)) / 2) := by
  obtain ⟨C, hC, hprefix⟩ := activeMeanBound_of_representation d hu
  refine ⟨8*C, by positivity, ?_⟩
  intro N Q D e j hN hQ he heD hQN hj
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hfour : ⌊4 * (N : ℝ)⌋₊ = 4*N := by
    rw [show 4*(N : ℝ) = ((4*N : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  have hp := LambertDigits.Pisot.Transfer.sum_zeroExtended_shift_le (LambertDigits.Arithmetic.Model.sample (N : ℝ)) he j
    (fun m => |(u m : ℝ)| ^ d.tailExponent) (LambertDigits.Arithmetic.Model.pointMass (N : ℝ) Q)
    (a := 2/(N : ℝ)) (by positivity)
    (fun n _ => LambertDigits.Pisot.Transfer.point_mass_le_two_div hQ hQN n)
    (fun n hn hpos => LambertDigits.Pisot.Transfer.shiftedCeiling_le_four_N hN1 he hn (abs_le.mp hj).2 hpos)
  have hsets : Icc 1 (4*N) = Ioc 0 (4*N) := by
    ext n; simp only [mem_Icc, mem_Ioc]; omega
  simp only [hfour, hsets, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hp
  have hm := hprefix (4*(N : ℝ)) (by linarith)
  rw [hfour] at hm
  calc
    _ = ∑ n ∈ LambertDigits.Arithmetic.Model.sample (N : ℝ), LambertDigits.Arithmetic.Model.pointMass (N : ℝ) Q n *
        |LambertDigits.Pisot.Transfer.zeroExtendedCoefficient (fun m => |(u m : ℝ)| ^ d.tailExponent)
          ((LambertDigits.Arithmetic.Model.coverIndex e n : ℤ) + j)| := by
      simp only [zeroExtendedCoefficient_fractional u d.tailExponent_pos]
    _ ≤ (e : ℝ) * (2/(N : ℝ)) *
        ∑ m ∈ Ioc 0 (4*N), |(u m : ℝ)| ^ d.tailExponent := hp
    _ ≤ (e : ℝ) * (2/(N : ℝ)) *
        (C * (4*(N : ℝ)) * Real.exp (d.activeScale (4*(N : ℝ))/2)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 8*C*(e : ℝ)*Real.exp (d.activeScale (4*(N : ℝ))/2) := by field_simp; ring
    _ ≤ _ := by
      gcongr

#print axioms zeroExtendedCoefficient_fractional
#print axioms pisotActiveSourceMomentBound
end LambertDigits.Normality.Divergence
