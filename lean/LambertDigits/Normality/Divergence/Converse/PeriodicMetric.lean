import LambertDigits.Normality.Divergence.Converse.PeriodicConvolution

noncomputable section
open Finset Filter LambertDigits.Pisot.Geometry LambertDigits.Digits.Foundation.Resonant LambertDigits.Averages.MatrixCore
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: transfer:periodic-approximation (Lemma A.10), the bounded torus metric is controlled by every positive fractional norm. -/
theorem torusClass_dist_le_norm_rpow {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    dist (torusClass x) (torusClass y) ≤ ‖x - y‖ ^ η := by
  have hnorm := torusClass_dist_le_norm x y
  by_cases hn : ‖x - y‖ ≤ 1
  · exact hnorm.trans (Real.self_le_rpow_of_le_one (norm_nonneg _) hn hη1)
  · have hdiam : dist (torusClass x) (torusClass y) ≤ 1 := by
      apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro i
      rw [dist_eq_norm]
      exact (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero).trans (by norm_num)
    exact hdiam.trans (Real.one_le_rpow (le_of_not_ge hn) hη.le)

/-- Paper: transfer:periodic-approximation (Lemma A.10), finite vector sums retain fractional subadditivity. -/
theorem norm_sum_rpow_le {V : Type*} [NormedAddCommGroup V]
    {ι : Type*} (s : Finset ι) (f : ι → V) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ‖∑ i ∈ s, f i‖ ^ η ≤ ∑ i ∈ s, ‖f i‖ ^ η :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) hη.le).trans
    (finite_sum_rpow_le s (fun i => ‖f i‖) (fun _ => norm_nonneg _) hη hη1)

/-- Paper: transfer:periodic-approximation (Lemma A.10), summable vector series retain fractional subadditivity. -/
theorem norm_tsum_rpow_le {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (f : ℕ → V) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hf : Summable (fun j => ‖f j‖ ^ η)) :
    ‖∑' j, f j‖ ^ η ≤ ∑' j, ‖f j‖ ^ η := by
  have hs := summable_of_summable_fractional (fun j => ‖f j‖)
    (fun j => norm_nonneg _) hη hη1 hf
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_tsum_le_tsum_norm hs) hη.le).trans
    (tsum_rpow_le_of_summable (fun j => ‖f j‖) (fun j => norm_nonneg _) hη hη1 hs hf)

/-- Paper: transfer:periodic-approximation (Lemma A.10), every actual integer-periodic coefficient sequence is uniformly bounded. -/
theorem periodic_integer_bounded (u : ℤ → ℤ) {P : ℕ} (hP : 0 < P)
    (hu : Function.Periodic u (P : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, |(u n : ℝ)| ≤ C := by
  let C := (∑ i ∈ range P, |(u (i : ℤ) : ℝ)|) + 1
  have hsum : 0 ≤ ∑ i ∈ range P, |(u (i : ℤ) : ℝ)| := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro n
  have hPi : (0 : ℤ) < P := by exact_mod_cast hP
  have hm0 := Int.emod_nonneg n hPi.ne'
  have hmP := Int.emod_lt_of_pos n hPi
  have hc : ((n % P).toNat : ℤ) = n % P := Int.toNat_of_nonneg hm0
  have hi : (n % P).toNat < P := by exact_mod_cast (show ((n % P).toNat : ℤ) < P by simpa only [hc] using hmP)
  have he : u (n % P) = u n := by
    rw [Int.emod_def]
    simpa only [mul_comm, Int.cast_id] using hu.sub_int_mul_eq (x := n) (n / P)
  have hb := single_le_sum (fun i (_ : i ∈ range P) => abs_nonneg (u (i : ℤ) : ℝ)) (mem_range.mpr hi)
  rw [hc, he] at hb
  exact hb.trans (by dsimp [C]; linarith)

#check @torusClass_dist_le_norm_rpow
#print axioms torusClass_dist_le_norm_rpow
#check @norm_sum_rpow_le
#print axioms norm_sum_rpow_le
#check @norm_tsum_rpow_le
#print axioms norm_tsum_rpow_le
#check @periodic_integer_bounded
#print axioms periodic_integer_bounded
end LambertDigits.Normality.Divergence.Converse
