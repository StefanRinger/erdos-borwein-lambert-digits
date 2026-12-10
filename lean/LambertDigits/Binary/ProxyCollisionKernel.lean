import LambertDigits.Binary.ProxyCollisionModel
import LambertDigits.Collision.LowFrequencyModel
import LambertDigits.Collision.LowFrequencyRates

/-! # Summed ordinary-frequency kernel comparison for quotient collisions

This adapts the existing rest-envelope argument to a source gap
`gap q` and a separate prescribed omega difference `q`. The source weights
may be any bounded functions of one fixed residue class. The resulting
uniform comparison uses the same proven outer error rate as. In the
binary proxy application one sets `gap q = t*q` and `q ≤ H/t`.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary.ProxyCollisionKernel
open LambertDigits.Collision LambertDigits.Binary.ProxyCollisionModel

def fullDefect (b : ℕ) (target : ℤ) (n : ℕ) : ℝ :=
  (LambertDigits.Arithmetic.Model.omega (n + b) : ℝ) - (LambertDigits.Arithmetic.Model.omega n : ℝ) - target

def middleDefect (X u : ℝ) (b : ℕ) (target : ℤ) (n : ℕ) : ℝ :=
  (meanCount X u (n + b) : ℝ) - (meanCount X u n : ℝ) - target

def profileMean (X u L : ℝ) (b : ℕ) (target : ℤ) : ℂ :=
  sourcesMean u (fun n => Complex.ofReal (gridProfile L (middleDefect X u b target n)))

def kernelMean (X u : ℝ) (b : ℕ) (target : ℤ) (g : ℕ → ℂ) : ℂ :=
  sourcesMean u (fun n => g n * kernel (L₀ X) (fullDefect b target n))

def middleKernelMean (X u : ℝ) (b : ℕ) (target : ℤ) (g : ℕ → ℂ) : ℂ :=
  sourcesMean u (fun n => g n * kernel (L₀ X) (middleDefect X u b target n))

def modelKernelMean (X u : ℝ) (target : ℤ) (g : ℕ → ℂ) : ℂ :=
  sourcesMean u g *
    poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
      (fun j => kernel (L₀ X) ((j : ℝ) - target))

def kernelSum (X u : ℝ) (S : Finset ℕ) (gap : ℕ → ℕ) (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ S, kernelMean X u (gap q) q (g q)

def modelKernelSum (X u : ℝ) (S : Finset ℕ) (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ S, modelKernelMean X u q (g q)

theorem fullDefect_eq_middle_on_good {X u : ℝ} {n b : ℕ}
    (hg : globalGood X u n) (hb : b ≤ H X) (target : ℤ) :
    fullDefect b target n = middleDefect X u b target n + restDelta X u n b := by
  have hh := omega_difference_on_global_good hg hb
  unfold fullDefect middleDefect
  linarith

theorem kernelMean_remainder_le {X u M A : ℝ} {b : ℕ}
    (hu : 0 < u) (hb : b ≤ H X) (hA : 0 ≤ A)
    (target : ℤ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖kernelMean X u b target g - middleKernelMean X u b target g‖ ≤
      A * (profileMean X u (L₀ X) b target).re + 2 * M * globalException X u := by
  have htest (x : ℝ) (n : ℕ) : ‖g n * kernel (L₀ X) x‖ ≤ M := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖kernel (L₀ X) x‖ :=
        mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)
      _ ≤ M := by simpa only [one_mul] using hK x
  have hh := sources_mean_bad_comparison (X := X) hu
    (fun n => g n * kernel (L₀ X) (fullDefect b target n))
    (fun n => g n * kernel (L₀ X) (middleDefect X u b target n))
    (fun n => A * gridProfile (L₀ X) (middleDefect X u b target n))
    (fun n => htest _ n) (fun n => htest _ n)
    (fun n => mul_nonneg hA (gridProfile_nonneg _ _)) (by
      intro n hn hgood
      rw [← mul_sub, norm_mul, fullDefect_eq_middle_on_good hgood hb]
      calc
        _ ≤ 1 * ‖kernel (L₀ X) (middleDefect X u b target n + restDelta X u n b) -
            kernel (L₀ X) (middleDefect X u b target n)‖ :=
          mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using
          (hshift _ _ (restDelta_abs_le X u n b)))
  have he : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      A * gridProfile (L₀ X) (middleDefect X u b target n)) / u =
      A * (profileMean X u (L₀ X) b target).re := by
    rw [profileMean, sources_mean_of_real_re, ← mul_sum]
    ring
  change ‖kernelMean X u b target g - middleKernelMean X u b target g‖ ≤ _ at hh
  rwa [he] at hh

theorem profileSum_le {X u L mu ε : ℝ} (hmu : 0 ≤ mu) (hL : 1 ≤ L)
    (S : Finset ℕ) (gap : ℕ → ℕ)
    (hTest : ∀ q ∈ S,
      ‖profileMean X u L (gap q) q - poissonDifferenceMean mu
        (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))‖ ≤ ε) :
    (∑ q ∈ S, (profileMean X u L (gap q) q).re) ≤ 3 * L + S.card * ε := by
  have hp := norm_poisson_profile_sum_le hmu hL S
  have hpoint (q : ℕ) (hq : q ∈ S) :
      (profileMean X u L (gap q) q).re ≤
        (poissonDifferenceMean mu
          (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))).re + ε := by
    have hh := (Complex.re_le_norm _).trans (hTest q hq)
    rw [Complex.sub_re] at hh
    linarith
  calc
    _ ≤ ∑ q ∈ S, ((poissonDifferenceMean mu
        (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))).re + ε) :=
      sum_le_sum hpoint
    _ = (∑ q ∈ S, poissonDifferenceMean mu
        (fun j => Complex.ofReal (gridProfile L ((j : ℝ) - q)))).re + S.card * ε := by
      rw [sum_add_distrib, ← Complex.re_sum]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add ((Complex.re_le_norm _).trans hp) le_rfl

theorem kernelSum_finite_error {X u M A ε : ℝ} (hu : 0 < u) (hA : 0 ≤ A)
    (hL : 1 ≤ L₀ X) (S : Finset ℕ) (gap : ℕ → ℕ) (g : ℕ → ℕ → ℂ)
    (hgap : ∀ q ∈ S, gap q ≤ H X)
    (hg : ∀ q ∈ S, ∀ n, ‖g q n‖ ≤ 1)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x)
    (hProfil : ∀ q ∈ S, ‖profileMean X u (L₀ X) (gap q) q -
      poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
        (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) - q)))‖ ≤ ε)
    (hModel : ∀ q ∈ S,
      ‖middleKernelMean X u (gap q) q (g q) - modelKernelMean X u q (g q)‖ ≤ M * ε) :
    ‖kernelSum X u S gap g - modelKernelSum X u S g‖ ≤
      A * (3 * L₀ X + S.card * ε) +
        2 * M * S.card * globalException X u + S.card * (M * ε) := by
  have hProf := profileSum_le (LambertDigits.Arithmetic.Model.ModelImport.mean_nonneg _) hL S gap hProfil
  have hpoint (q : ℕ) (hq : q ∈ S) :
      ‖kernelMean X u (gap q) q (g q) - modelKernelMean X u q (g q)‖ ≤
        A * (profileMean X u (L₀ X) (gap q) q).re +
          2 * M * globalException X u + M * ε := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ (middleKernelMean X u (gap q) q (g q)) _).trans
      (add_le_add (kernelMean_remainder_le hu (hgap q hq) hA q (g q) (hg q hq) hK hshift)
        (hModel q hq))
  unfold kernelSum modelKernelSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ S, ‖kernelMean X u (gap q) q (g q) - modelKernelMean X u q (g q)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ q ∈ S, (A * (profileMean X u (L₀ X) (gap q) q).re +
        2 * M * globalException X u + M * ε) := sum_le_sum hpoint
    _ = A * (∑ q ∈ S, (profileMean X u (L₀ X) (gap q) q).re) +
        2 * M * S.card * globalException X u + S.card * (M * ε) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hProf hA) le_rfl) le_rfl

/-- Same proven outer error rate as  now for arbitrary separated source
gaps and integer target differences with one fixed finite label period.
-/
theorem kernelSum_uniform_majorant (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∃ CK CR : ℝ, 0 < CK ∧ 0 < CR ∧
      ∀ Q : ℕ, 0 < Q → ∀ᶠ X : ℝ in atTop,
        ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ∀ S : Finset ℕ, S.card ≤ H X → ∀ gap : ℕ → ℕ,
          (∀ q ∈ S, 1 ≤ gap q ∧ gap q ≤ H X) →
          ∀ g : ℕ → ℕ → ℂ,
          (∀ q ∈ S, ∀ n, ‖g q n‖ ≤ 1) →
          (∀ q ∈ S, Function.Periodic (g q) Q) →
            ‖kernelSum X u S gap g - modelKernelSum X u S g‖ ≤ lowModelError CK CR X := by
  obtain ⟨CK, hCK, hKern⟩ := kernel_uniform_bound
  obtain ⟨CR, hCR, hRest⟩ := kernel_small_shift_bound
  refine ⟨CK, CR, hCK, hCR, ?_⟩
  intro Q hQ
  filter_upwards [two_shift_test_uniform hModell,
    periodic_quotient_test_uniform hModell hQ,
    L₀_tendsto.eventually_ge_atTop 1, eventually_w_le_L₀,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2, global_exception_uniform,
    lambda_tendsto.eventually_ge_atTop 1] with X hTest hPeriodic hL hw hsqrt hBad hlam
  intro u hu S hcard gap hgap g hg hperiod
  have hLp : 0 < L₀ X := lt_of_lt_of_le zero_lt_one hL
  have hu2 : 2 ≤ u := hsqrt.trans hu.1
  have hup : 0 < u := by linarith
  have hsp : 0 < Real.sqrt X := by linarith
  let M := CK / L₀ X
  let A := CR * (w X : ℝ) / (L₀ X) ^ 2
  let ε := 16 / lambda X ^ 4 + 1 / u
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M := hKern (L₀ X) hLp
  have hshift : ∀ x δ : ℝ, |δ| ≤ (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x :=
    hRest (L₀ X) hLp (w X : ℝ) (Nat.cast_nonneg _) hw
  have hProfil : ∀ q ∈ S, ‖profileMean X u (L₀ X) (gap q) q -
      poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
        (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) - q)))‖ ≤ ε := by
    intro q hq
    have hh := hTest u hu (gap q) (hgap q hq).1 (hgap q hq).2
      (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) - q))) 1
      (fun _ => norm_profile_le_one hLp _)
    simpa only [meanDifferenceMean, profileMean, middleDefect, sourcesMean,
      Int.cast_sub, Int.cast_natCast, mul_one, one_div, ε] using hh
  have hModel : ∀ q ∈ S,
      ‖middleKernelMean X u (gap q) q (g q) - modelKernelMean X u q (g q)‖ ≤ M * ε := by
    intro q hq
    have hh := hPeriodic u hu (gap q) (hgap q hq).1 (hgap q hq).2
      (g q) (hg q hq) (hperiod q hq) q (kernel (L₀ X)) M hK
    change ‖middleKernelMean X u (gap q) q (g q) - modelKernelMean X u q (g q)‖ ≤
      16 * M / lambda X ^ 4 at hh
    apply hh.trans
    dsimp only [ε]
    calc
      16 * M / lambda X ^ 4 = M * (16 / lambda X ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (one_div_nonneg.mpr hup.le)) hM
  have hpoint := kernelSum_finite_error hup hA hL S gap g
    (fun q hq => (hgap q hq).2) hg hK hshift hProfil hModel
  have hcardR : (S.card : ℝ) ≤ H X := by exact_mod_cast hcard
  have hRate : (S.card : ℝ) * ε ≤ modelSumsRate X :=
    (mul_le_mul_of_nonneg_right hcardR hε).trans (model_sums_rate_u_le hsp hu.1)
  have hBadX : globalException X u ≤ globalBeta X := hBad u hu.1
  have hBad0 : 0 ≤ globalException X u := by
    unfold globalException
    positivity
  have hBadProd : (S.card : ℝ) * globalException X u ≤ (H X : ℝ) * globalBeta X :=
    (mul_le_mul_of_nonneg_right hcardR hBad0).trans
      (mul_le_mul_of_nonneg_left hBadX (Nat.cast_nonneg _))
  have hAL : A * (3 * L₀ X) = (3 * CR) * ((w X : ℝ) / L₀ X) := by
    dsimp only [A]
    field_simp
  calc
    _ ≤ A * (3 * L₀ X + S.card * ε) +
        2 * M * S.card * globalException X u + S.card * (M * ε) := hpoint
    _ = (3 * CR) * ((w X : ℝ) / L₀ X) + A * (S.card * ε) +
        M * (S.card * ε) + (2 * CK) * (S.card * globalException X u / L₀ X) := by
      rw [mul_add, hAL]
      dsimp only [M]
      ring
    _ ≤ (3 * CR) * ((w X : ℝ) / L₀ X) + A * modelSumsRate X +
        M * modelSumsRate X + (2 * CK) * ((H X : ℝ) * globalBeta X / L₀ X) := by
      apply add_le_add
      · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRate hA))
          (mul_le_mul_of_nonneg_left hRate hM)
      · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBadProd hLp.le)
          (by positivity)
    _ = lowModelError CK CR X := by
      unfold lowModelError
      dsimp only [A, M]
      ring

theorem kernelSum_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    {Q : ℕ} (hQ : 0 < Q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ S : Finset ℕ, S.card ≤ H X → ∀ gap : ℕ → ℕ,
        (∀ q ∈ S, 1 ≤ gap q ∧ gap q ≤ H X) →
        ∀ g : ℕ → ℕ → ℂ, (∀ q ∈ S, ∀ n, ‖g q n‖ ≤ 1) →
        (∀ q ∈ S, Function.Periodic (g q) Q) →
          ‖kernelSum X u S gap g - modelKernelSum X u S g‖ ≤ ε := by
  obtain ⟨CK, CR, _, _, hbound⟩ := kernelSum_uniform_majorant hModell
  filter_upwards [hbound Q hQ, (low_model_error_tendsto CK CR).eventually (ge_mem_nhds hε)]
    with X hX hεX
  intro u hu S hS gap hgap g hg hperiod
  exact (hX u hu S hS gap hgap g hg hperiod).trans hεX

#print axioms kernelMean_remainder_le
#print axioms kernelSum_finite_error
#print axioms kernelSum_uniform_majorant
#print axioms kernelSum_uniform

end LambertDigits.Binary.ProxyCollisionKernel
