import LambertDigits.Collision.PlusSourcesMean
import LambertDigits.Collision.PoissonExpectation
import LambertDigits.Collision.KernelNatDistances

/-!
# The reflected low frequency kernel sum for n+ω(n)

The plus case has the same global remainder and envelope cost.
The profile grid sum is evaluated at J+b instead of J−b.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def plusProfileSourcesMean (X u L : ℝ) (b : ℕ) : ℂ :=
  sourcesMean u (fun n => Complex.ofReal (gridProfile L (meanPlusDefect X u n b)))

def meanPlusProfileSum (X u L : ℝ) : ℝ :=
  ∑ b ∈ Icc 1 (H X), (plusProfileSourcesMean X u L b).re

def middlePlusKernelContribution (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b))

private theorem positiveGaps_card (X : ℝ) : (Icc 1 (H X)).card = H X := by
  simp only [Nat.card_Icc, Nat.add_sub_cancel]

/-- The Poisson value of the already summed profile envelope costs at most
3L. The center is an integer; the number of gaps does not occur. -/
theorem norm_poisson_plus_profile_sum_le {mu L : ℝ} (hmu : 0 ≤ mu) (hL : 1 ≤ L)
    (S : Finset ℕ) :
    ‖∑ b ∈ S, poissonDifferenceMean mu
      (fun j => Complex.ofReal (gridProfile L ((j : ℝ) + b)))‖ ≤ 3 * L := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  apply norm_sum_poisson_difference_mean_le hmu S _ (fun _ => 1)
  · intro b hb j
    exact norm_profile_le_one hLp _
  · intro j
    calc
      _ ≤ ∑ b ∈ S, ‖Complex.ofReal (gridProfile L ((j : ℝ) + b))‖ := norm_sum_le _ _
      _ = ∑ b ∈ S, gridProfile L ((j : ℝ) + b) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gridProfile_nonneg L _)]
      _ ≤ 3 * L := by
        simpa only [Int.cast_sub, Int.cast_natCast] using gridProfile_nat_finset_sum_plus_le hL S j

/-- The envelope sum is coupled before taking the limit. The unavoidable
factor H multiplies only the small coupling error ε, not the main term. -/
theorem mean_plus_profile_sum_le {X u L mu ε : ℝ} (hmu : 0 ≤ mu) (hL : 1 ≤ L)
    (hTest : ∀ b ∈ Icc 1 (H X),
      ‖plusProfileSourcesMean X u L b - poissonDifferenceMean mu
        (fun j => Complex.ofReal (gridProfile L ((j : ℝ) + b)))‖ ≤ ε) :
    meanPlusProfileSum X u L ≤ 3 * L + (H X : ℝ) * ε := by
  have hp := norm_poisson_plus_profile_sum_le hmu hL (Icc 1 (H X))
  have hpoint (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      (plusProfileSourcesMean X u L b).re ≤
        (poissonDifferenceMean mu (fun j => Complex.ofReal (gridProfile L ((j : ℝ) + b)))).re + ε := by
    have hh := (Complex.re_le_norm _).trans (hTest b hb)
    rw [Complex.sub_re] at hh
    linarith
  calc
    _ ≤ ∑ b ∈ Icc 1 (H X),
        ((poissonDifferenceMean mu
          (fun j => Complex.ofReal (gridProfile L ((j : ℝ) + b)))).re + ε) :=
      Finset.sum_le_sum hpoint
    _ = (∑ b ∈ Icc 1 (H X), poissonDifferenceMean mu
        (fun j => Complex.ofReal (gridProfile L ((j : ℝ) + b)))).re + (H X : ℝ) * ε := by
      rw [Finset.sum_add_distrib, ← Complex.re_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, positiveGaps_card]
    _ ≤ _ := add_le_add ((Complex.re_le_norm _).trans hp) le_rfl

/-- A single source gap: exact remainder decomposition on the global good
event, and twice the uniform kernel norm otherwise. -/
theorem plus_kernel_sources_remainder_replacement {X u M A : ℝ} {b : ℕ}
    (hu : 0 < u) (hb : b ≤ H X) (hA : 0 ≤ A)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖sourcesMean u (fun n => kernel (L₀ X) (omegaPlusDefect n b : ℝ)) -
      sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b))‖ ≤
        A * (plusProfileSourcesMean X u (L₀ X) b).re + 2 * M * globalException X u := by
  have hh := sources_mean_bad_comparison (X := X) hu
    (fun n => kernel (L₀ X) (omegaPlusDefect n b : ℝ))
    (fun n => kernel (L₀ X) (meanPlusDefect X u n b))
    (fun n => A * gridProfile (L₀ X) (meanPlusDefect X u n b))
    (fun n => hK _) (fun n => hK _)
    (fun n => mul_nonneg hA (gridProfile_nonneg _ _)) (by
      intro n hn hg
      rw [omega_plus_defect_on_global_good hg hb]
      exact hshift _ _ (restDelta_abs_le X u n b))
  have he : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      A * gridProfile (L₀ X) (meanPlusDefect X u n b)) / u =
        A * (plusProfileSourcesMean X u (L₀ X) b).re := by
    rw [plusProfileSourcesMean, sources_mean_of_real_re, ← Finset.mul_sum]
    ring
  rwa [he] at hh

/-- The entire actual low frequency sum after replacing the remainder. -/
theorem deep_plus_contribution_mean_le {X u M A : ℝ} (hu : 0 < u) (hA : 0 ≤ A)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖deepPlusContribution X u - middlePlusKernelContribution X u‖ ≤
      A * meanPlusProfileSum X u (L₀ X) + 2 * M * (H X : ℝ) * globalException X u := by
  rw [deep_plus_contribution_eq_sum_sources_mean, middlePlusKernelContribution, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ Icc 1 (H X),
        ‖sourcesMean u (fun n => kernel (L₀ X) (omegaPlusDefect n b : ℝ)) -
          sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b))‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Icc 1 (H X),
        (A * (plusProfileSourcesMean X u (L₀ X) b).re + 2 * M * globalException X u) := by
      apply Finset.sum_le_sum
      intro b hb
      exact plus_kernel_sources_remainder_replacement hu (Finset.mem_Icc.mp hb).2 hA hK hshift
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, positiveGaps_card, meanPlusProfileSum]
      ring

theorem middle_plus_kernel_contribution_model_le {X u mu ε : ℝ}
    (hTest : ∀ b ∈ Icc 1 (H X),
      ‖sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b)) -
        poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ ≤ ε) :
    ‖middlePlusKernelContribution X u - ∑ b ∈ Icc 1 (H X),
      poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ ≤ (H X : ℝ) * ε := by
  rw [middlePlusKernelContribution, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ Icc 1 (H X),
        ‖sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b)) -
          poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ Icc 1 (H X), ε := Finset.sum_le_sum hTest
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, positiveGaps_card]

/-- The complete finite low frequency transfer. All hypotheses are
quantitative bounds to be applied to the actual kernels in the next
theorem; no independence of a remainder is assumed. -/
theorem deep_plus_contribution_poisson_le {X u mu M A ε : ℝ} (hu : 0 < u)
    (hmu : 0 ≤ mu) (hL : 1 ≤ L₀ X) (hA : 0 ≤ A)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x)
    (hProfil : ∀ b ∈ Icc 1 (H X),
      ‖plusProfileSourcesMean X u (L₀ X) b - poissonDifferenceMean mu
        (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) + b)))‖ ≤ ε)
    (hModell : ∀ b ∈ Icc 1 (H X),
      ‖sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b)) -
        poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ ≤ M * ε) :
    ‖deepPlusContribution X u - ∑ b ∈ Icc 1 (H X),
      poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ ≤
        A * (3 * L₀ X + (H X : ℝ) * ε) +
          2 * M * (H X : ℝ) * globalException X u + (H X : ℝ) * (M * ε) := by
  have hRest := deep_plus_contribution_mean_le hu hA hK hshift
  have hPoi := middle_plus_kernel_contribution_model_le hModell
  have hProf := mean_plus_profile_sum_le hmu hL hProfil
  calc
    _ ≤ ‖deepPlusContribution X u - middlePlusKernelContribution X u‖ +
        ‖middlePlusKernelContribution X u - ∑ b ∈ Icc 1 (H X),
          poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (A * meanPlusProfileSum X u (L₀ X) +
        2 * M * (H X : ℝ) * globalException X u) + (H X : ℝ) * (M * ε) :=
      add_le_add hRest hPoi
    _ ≤ _ := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hProf hA) le_rfl) le_rfl

#print axioms mean_plus_profile_sum_le
#print axioms deep_plus_contribution_poisson_le

end LambertDigits.Collision
