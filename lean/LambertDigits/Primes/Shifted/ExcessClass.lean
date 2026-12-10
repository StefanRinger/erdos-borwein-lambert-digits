import LambertDigits.Primes.Shifted.OmegaDeviations
import LambertDigits.Primes.Shifted.WeightedCover

/-! # The third class in the divisor-multiple estimate

The large-prime-factor event is covered by the natural squaring shells,
and each shell is bounded by the actual finite-prefix upper moment.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- The third class in `lem:ew`; the divisor relation is unnecessary
for its upper bound and is consequently omitted from this larger event.
-/
def excessClass (X Y : ℕ) (z : ℝ) : Finset ℕ :=
  (Icc 1 X).filter (fun n => ∃ a : ℕ, Y < a ∧ a ≤ X ∧
    z * Real.log (Real.log (a : ℝ)) < (smallOmega a n : ℝ))

/-- `lem:ew`: a uniform logarithmic bound for the third class.
-/
theorem excessClass_log_bound {z : ℝ} (hz1 : 1 < z) (hzU : z ≤ 5 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 3 ≤ Y →
      ((excessClass X Y z).card : ℝ) ≤
        C * (X : ℝ) * (Real.log (Y : ℝ)) ^ (-omegaRate z) := by
  obtain ⟨C, hC, hdev⟩ := exists_upper_square_log_deviation hz1 hzU
  have hδ : 0 < omegaRate z := by
    have hh := omegaRate_quadratic (z := z) (by linarith) (by linarith)
    have hp : 0 < (z - 1) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hr : (2 : ℝ) ^ (-omegaRate z) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨C / (1 - (2 : ℝ) ^ (-omegaRate z)), div_pos hC (by linarith), ?_⟩
  intro X Y hY
  let E : ℕ → Finset ℕ := fun i => (Icc 1 X).filter (fun n =>
    z * Real.log (Real.log (logShell Y i : ℝ)) ≤
      (smallOmega (logShell Y i ^ 2) n : ℝ))
  have hcover : ∀ n ∈ excessClass X Y z, ∃ i, n ∈ E i := by
    intro n hn
    obtain ⟨hnI, a, haY, haX, hlarge⟩ := mem_filter.mp hn
    obtain ⟨i, hi0, hi1⟩ := exists_logShell_index (by omega : 2 ≤ Y) haY
    have hQ : 3 ≤ logShell Y i := hY.trans (logShell_ge (by omega) i)
    have hl : Real.log (logShell Y i : ℝ) ≤ Real.log (a : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < logShell Y i by omega)) (by exact_mod_cast hi0.le)
    have hll : Real.log (Real.log (logShell Y i : ℝ)) ≤ Real.log (Real.log (a : ℝ)) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < logShell Y i by omega))) hl
    have homega : smallOmega a n ≤ smallOmega (logShell Y i ^ 2) n :=
      smallOmega_mono_cutoff (by simpa only [logShell_succ] using hi1) n
    refine ⟨i, mem_filter.mpr ⟨hnI, ?_⟩⟩
    have hh := mul_le_mul_of_nonneg_left hll (by linarith : 0 ≤ z)
    have ho : (smallOmega a n : ℝ) ≤ smallOmega (logShell Y i ^ 2) n := by exact_mod_cast homega
    linarith
  have hb (i : ℕ) : (∑ n ∈ E i, (1 : ℝ)) ≤
      (C * (X : ℝ)) * (Real.log (logShell Y i : ℝ)) ^ (-omegaRate z) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one, E, upperOmegaCount] using
      hdev (logShell Y i) X (by exact (show 2 ≤ Y by omega).trans (logShell_ge (by omega) i))
  have hh := sum_le_log_shell_cover (excessClass X Y z) E (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) hcover (by omega : 2 ≤ Y) hδ (by positivity) hb
  simpa only [sum_const, nsmul_eq_mul, mul_one, div_mul_eq_mul_div, mul_div_assoc] using hh

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.excessClass_log_bound
