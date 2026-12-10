

import LambertDigits.NumberFields.Galois.LowFrequencyRemainder
import LambertDigits.NumberFields.Galois.LowFrequencyPair
import LambertDigits.Additive.LowFrequencyModel
import LambertDigits.Collision.LowFrequencyRates

/-!
# Finite low-frequency transfer for actual partially active exponents

The existing common omega exceptional set is used unchanged.
Only after all large prime squares are excluded is the arithmetic
remainder replaced by the small deterministic width `(E(1)+C*w)/t`.
The Poisson model remains a joint pair product for all gaps.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois

/-- A short summation adapter independent of the arithmetic source.
The grid sum belongs to a single common Poisson mean. -/
theorem profile_sum_with_joint_mean {L μ ε : ℝ} (hμ : 0 ≤ μ) (hL : 1 ≤ L)
    (S : Finset ℕ) (A : ℕ → ℂ)
    (hA : ∀ q ∈ S, ‖A q - poissonDifferenceMean μ
      (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))‖ ≤ ε) :
    (∑ q ∈ S, (A q).re) ≤ 3 * L + S.card * ε := by
  have hp := norm_poisson_profile_sum_le hμ hL S
  have hpoint (q : ℕ) (hq : q ∈ S) : (A q).re ≤
      (poissonDifferenceMean μ
        (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))).re + ε := by
    have hh := (Complex.re_le_norm _).trans (hA q hq)
    rw [Complex.sub_re] at hh
    linarith
  calc
    _ ≤ ∑ q ∈ S, ((poissonDifferenceMean μ
        (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))).re + ε) :=
      sum_le_sum hpoint
    _ = (∑ q ∈ S, poissonDifferenceMean μ
        (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))).re + S.card * ε := by
      rw [sum_add_distrib, ← Complex.re_sum]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add ((Complex.re_le_norm _).trans hp) le_rfl

namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def normalizedDefect (b : ℕ) (target : ℤ) (n : ℕ) : ℝ :=
  ((d.exponent (n + b) : ℝ) - (d.exponent n : ℝ)) / t - target

def activeMeanDefect (X u : ℝ) (b : ℕ) (target : ℤ) (n : ℕ) : ℝ :=
  (windowDifference (middleActiveWindow d.factors.P₀ X u) n b : ℝ) - target

def activeProfileMean (X u L : ℝ) (b : ℕ) (target : ℤ) : ℂ :=
  sourcesMean u (fun n => Complex.ofReal
    (gridProfile L (d.activeMeanDefect X u b target n)))

def activeKernelMean (X u : ℝ) (b : ℕ) (target : ℤ) (g : ℕ → ℂ) : ℂ :=
  sourcesMean u (fun n => g n * kernel (L₀ X) (d.normalizedDefect b target n))

def activeMeanKernelMean (X u : ℝ) (b : ℕ) (target : ℤ) (g : ℕ → ℂ) : ℂ :=
  sourcesMean u (fun n => g n * kernel (L₀ X)
    (d.activeMeanDefect X u b target n))

def activeKernelSum (X u : ℝ) (S : Finset ℕ) (gap : ℕ → ℕ)
    (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ S, d.activeKernelMean X u (gap q) q (g q)

def remainderWidth (X : ℝ) : ℝ := (d.initialExponent + d.C * w X) / t

theorem remainder_width_nonneg (X : ℝ) : 0 ≤ d.remainderWidth X := by
  have hC : 0 ≤ d.C := zero_le_one.trans d.one_le_C
  unfold remainderWidth
  positivity

theorem normalized_defect_eq_mean {X u : ℝ} (hu : 0 ≤ u)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X) {n b : ℕ} (hn : 0 < n)
    (hg : LambertDigits.Additive.Model.globalOmegaGood X u n) (hb : b ≤ H X) (target : ℤ) :
    d.normalizedDefect b target n = d.activeMeanDefect X u b target n +
      d.outsideRemainderDelta X u n b / t := by
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt d.one_le_t)
  unfold normalizedDefect activeMeanDefect
  rw [d.exponent_difference_on_global_omega_good hu hS hn hg hb]
  field_simp
  ring

theorem normalized_remainder_abs_le (X u : ℝ) (n b : ℕ) :
    |d.outsideRemainderDelta X u n b / (t : ℝ)| ≤ d.remainderWidth X := by
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ))]
  exact div_le_div_of_nonneg_right (d.outside_remainder_delta_abs_le X u n b) (Nat.cast_nonneg t)

/-- The existing general exceptional-set theorem is applied to the
actual partially active exponent and its established remainder. -/
theorem active_kernel_mean_remainder_error {X u M A : ℝ} {b : ℕ}
    (hu : 0 < u) (hS : ∀ p ∈ d.factors.S₀, p ≤ P X)
    (hb : b ≤ H X) (hA : 0 ≤ A)
    (target : ℤ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ d.remainderWidth X →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖d.activeKernelMean X u b target g - d.activeMeanKernelMean X u b target g‖ ≤
      A * (d.activeProfileMean X u (L₀ X) b target).re +
        2 * M * LambertDigits.Additive.Model.globalOmegaException X u := by
  have htest (x : ℝ) (n : ℕ) : ‖g n * kernel (L₀ X) x‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hK x)
  have hh := LambertDigits.Additive.Model.sources_mean_global_omega_comparison (X := X) hu
    (fun n => g n * kernel (L₀ X) (d.normalizedDefect b target n))
    (fun n => g n * kernel (L₀ X) (d.activeMeanDefect X u b target n))
    (fun n => A * gridProfile (L₀ X) (d.activeMeanDefect X u b target n))
    (fun n => htest _ n) (fun n => htest _ n)
    (fun n => mul_nonneg hA (gridProfile_nonneg _ _)) (by
      intro n hn hgood
      have hnpos : 0 < n := by have hn' := (mem_Ioc.mp hn).1; omega
      rw [← mul_sub, norm_mul, d.normalized_defect_eq_mean hu.le hS hnpos hgood hb]
      exact (mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)).trans
        (by simpa only [one_mul] using
          hshift _ _ (d.normalized_remainder_abs_le X u n b)))
  have he : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      A * gridProfile (L₀ X) (d.activeMeanDefect X u b target n)) / u =
        A * (d.activeProfileMean X u (L₀ X) b target).re := by
    rw [activeProfileMean, sources_mean_of_real_re, ← mul_sum]
    ring
  change ‖d.activeKernelMean X u b target g -
    d.activeMeanKernelMean X u b target g‖ ≤ _ at hh
  rwa [he] at hh

theorem active_kernel_sum_finite_error {X u M A ε : ℝ}
    (hu : 0 < u) (hS₀ : ∀ p ∈ d.factors.S₀, p ≤ P X)
    (hA : 0 ≤ A) (hL : 1 ≤ L₀ X)
    (S : Finset ℕ) (gap : ℕ → ℕ) (g : ℕ → ℕ → ℂ)
    (hgap : ∀ q ∈ S, gap q ≤ H X) (hg : ∀ q ∈ S, ∀ n, ‖g q n‖ ≤ 1)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ d.remainderWidth X →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x)
    (hProfil : ∀ q ∈ S, ‖d.activeProfileMean X u (L₀ X) (gap q) q -
      poissonDifferenceMean (activeTwoMean d.factors.P₀ X u)
        (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) - q)))‖ ≤ ε)
    (hModel : ∀ q ∈ S, ‖d.activeMeanKernelMean X u (gap q) q (g q) -
      sourcesMean u (g q) * poissonDifferenceMean (activeTwoMean d.factors.P₀ X u)
        (fun j => kernel (L₀ X) ((j : ℝ) - q))‖ ≤ M * ε) :
    ‖d.activeKernelSum X u S gap g - activeModelKernelSum d.factors.P₀ X u S g‖ ≤
      A * (3 * L₀ X + S.card * ε) +
        2 * M * S.card * LambertDigits.Additive.Model.globalOmegaException X u + S.card * (M * ε) := by
  have hProf := profile_sum_with_joint_mean
    (active_two_mean_nonneg d.factors.P₀ X u) hL S
    (fun q => d.activeProfileMean X u (L₀ X) (gap q) q) hProfil
  have hpoint (q : ℕ) (hq : q ∈ S) :
      ‖d.activeKernelMean X u (gap q) q (g q) - sourcesMean u (g q) *
        poissonDifferenceMean (activeTwoMean d.factors.P₀ X u)
          (fun j => kernel (L₀ X) ((j : ℝ) - q))‖ ≤
      A * (d.activeProfileMean X u (L₀ X) (gap q) q).re +
        2 * M * LambertDigits.Additive.Model.globalOmegaException X u + M * ε :=
    (norm_sub_le_norm_sub_add_norm_sub _
      (d.activeMeanKernelMean X u (gap q) q (g q)) _).trans
      (add_le_add (d.active_kernel_mean_remainder_error hu hS₀ (hgap q hq) hA
        q (g q) (hg q hq) hK hshift) (hModel q hq))
  unfold activeKernelSum activeModelKernelSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ S, ‖d.activeKernelMean X u (gap q) q (g q) - sourcesMean u (g q) *
        poissonDifferenceMean (activeTwoMean d.factors.P₀ X u)
          (fun j => kernel (L₀ X) ((j : ℝ) - q))‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ S, (A * (d.activeProfileMean X u (L₀ X) (gap q) q).re +
        2 * M * LambertDigits.Additive.Model.globalOmegaException X u + M * ε) := sum_le_sum hpoint
    _ = A * (∑ q ∈ S, (d.activeProfileMean X u (L₀ X) (gap q) q).re) +
        2 * M * S.card * LambertDigits.Additive.Model.globalOmegaException X u + S.card * (M * ε) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hProf hA) le_rfl) le_rfl

end PartiallyActiveData
end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.normalized_defect_eq_mean
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_kernel_mean_remainder_error
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_kernel_sum_finite_error
