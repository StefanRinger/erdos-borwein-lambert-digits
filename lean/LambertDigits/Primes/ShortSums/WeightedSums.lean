import LambertDigits.Primes.ShortSums.Assumptions
import LambertDigits.Primes.ShortSums.FiniteAbel
import LambertDigits.Primes.ShortSums.KusminLogarithm

/-! # Weights and conjugation for both height ranges of the short sums -/

noncomputable section
open Finset Complex
open scoped BigOperators ComplexConjugate

namespace LambertDigits.Primes.ShortSums

def logPhase (u t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * (Real.log ((n : ℝ) + u) : ℂ))

def powerTerm (u σ t : ℝ) (n : ℕ) : ℂ :=
  ((n : ℂ) + (u : ℂ)) ^ (-(⟨σ, t⟩ : ℂ))

theorem logPhase_neg (u t : ℝ) (n : ℕ) :
    logPhase u (-t) n = conj (logPhase u t n) := by
  unfold logPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

theorem norm_sum_logPhase_abs (N R : ℕ) (u t : ℝ) :
    ‖∑ n ∈ Ioc N R, logPhase u t n‖ = ‖∑ n ∈ Ioc N R, logPhase u |t| n‖ := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht]
    simp only [logPhase_neg, ← map_sum, Complex.norm_conj]

/-- The real monotone amplitude is separated exactly from the phase. -/
theorem cpow_weight_phase {x : ℝ} (hx : 0 < x) (σ t : ℝ) :
    (x : ℂ) ^ (-(⟨σ, t⟩ : ℂ)) =
      (x ^ (-σ) : ℝ) • Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx, Complex.real_smul,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  apply Complex.ext <;> simp <;> ring

/-- Individual terms starting at 1 have norm at most 1 for σ≥0. -/
theorem norm_power_term_le_one {u σ t : ℝ} (hu : 0 < u) (hσ : 0 ≤ σ)
    {n : ℕ} (hn : 1 ≤ n) : ‖powerTerm u σ t n‖ ≤ 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < (n : ℝ) + u := by positivity
  rw [powerTerm, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simpa using hσ)

/-- Finite Abel summation without loss of interval length. -/
theorem norm_sum_power_term_le {N R : ℕ} (hN : 1 ≤ N) (hNR : N ≤ R)
    {u σ t A : ℝ} (hu : 0 < u) (hσ : 0 ≤ σ) (hA : 0 ≤ A)
    (hpartial : ∀ r ∈ Icc N R, ‖∑ n ∈ Ioc N r, logPhase u t n‖ ≤ A) :
    ‖∑ n ∈ Ioc N R, powerTerm u σ t n‖ ≤ (N : ℝ) ^ (-σ) * A := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have heq (n : ℕ) : powerTerm u σ t n =
      (((n : ℝ) + u) ^ (-σ) : ℝ) • logPhase u t n := by
    simpa only [powerTerm, logPhase, Complex.ofReal_add, Complex.ofReal_natCast] using
      cpow_weight_phase (by positivity : 0 < (n : ℝ) + u) σ t
  simp_rw [heq]
  have h := norm_sum_Ioc_smul_le_of_partial_sums
    (fun n => ((n : ℝ) + u) ^ (-σ)) (logPhase u t) hNR hA
    (fun i _ => Real.rpow_nonneg (by positivity) _)
    (fun i _ => Real.rpow_le_rpow_of_nonpos (by positivity)
      (by push_cast; linarith) (by linarith)) hpartial
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hA
  apply Real.rpow_le_rpow_of_nonpos hN0 _ (by linarith)
  push_cast
  linarith

/-- After conjugation, the established first derivative test holds for both signs. -/
theorem norm_sum_log_phase_large_indices
    (N R : ℕ) {u t : ℝ} (hN : 3 ≤ N) (hNR : N ≤ R) (hR : R ≤ 2 * N)
    (hu : 0 < u) (hu₁ : u ≤ 1) (ht : 0 < |t|) (htN : |t| ≤ (N : ℝ)) :
    ‖∑ n ∈ Ioc N R, logPhase u t n‖ ≤ 48 * (N : ℝ) / |t| := by
  rw [norm_sum_logPhase_abs]
  exact logarithmic_sum_large_indices N R u |t| hN hNR hR hu hu₁ ht htN

#print axioms cpow_weight_phase
#print axioms norm_sum_power_term_le
#print axioms norm_sum_log_phase_large_indices

end LambertDigits.Primes.ShortSums
