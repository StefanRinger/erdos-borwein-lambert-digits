import LambertDigits.Foundations.Analytic.SignedOriginalKernel
import LambertDigits.Collision.GlobalMertens

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois LambertDigits.Partial
open scoped BigOperators Topology Classical

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-low-weighted (Equation C.12), the three bounded
complex comparisons add before any arithmetic expression is expanded. -/
theorem threeComplexComparisons (a b c d : ℂ) {A B C : ℝ}
    (hab : ‖a-b‖≤A) (hbc : ‖b-c‖≤B) (hcd : ‖c-d‖≤C) :
    ‖a-d‖≤A+B+C := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub a b d
  have h2 := norm_sub_le_norm_sub_add_norm_sub b c d
  linarith only [h1,h2,hab,hbc,hcd]

/-- Paper: eq:res-low-weighted (Equation C.12), summing both complex
endpoint strips over the actual positive short gaps. -/
theorem sumGapBoundaryBound (K : ℕ) {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (F G : ℕ → ℂ)
    (hFG : ∀ b ∈ Icc 1 K, ‖F b-G b‖ ≤ 2*(b:ℝ)*M/u) :
    ‖(∑ b ∈ Icc 1 K, F b) - ∑ b ∈ Icc 1 K, G b‖ ≤
      2*(K:ℝ)^2*M/u := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ Icc 1 K, ‖F b-G b‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ Icc 1 K, 2*(K:ℝ)*M/u := by
      apply sum_le_sum
      intro b hb
      exact (hFG b hb).trans (by
        gcongr
        exact_mod_cast (mem_Icc.mp hb).2)
    _ = _ := by simp; ring

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

def originalSignedKernelSum (r : ℕ) (X u : ℝ) (K : ℕ) (g : ℤ → ℕ → ℂ) : ℂ :=
  ∑ b ∈ nonzeroSignedGaps K, originalSignedKernelMean d r X u b (g b)

def originalSignedModelKernelSum (r : ℕ) (X u : ℝ) (K : ℕ)
    (g : ℤ → ℕ → ℂ) : ℂ :=
  ∑ b ∈ nonzeroSignedGaps K, sourcesMean u (g b) *
    signedPoissonKernelWeight r t (activeTwoMean d.factors.P₀ X u) (L₀ X) b

/-- Paper: eq:res-low-weighted (Equation C.12), the signed sum uses
two positive coupling sums and pays their actual complex source endpoints. -/
theorem originalSignedKernelFiniteError (r K : ℕ) {X u M εp εm : ℝ}
    (hu : 0 < u) (hM : 0 ≤ M)
    (g : ℤ → ℕ → ℂ)
    (hg : ∀ b ∈ nonzeroSignedGaps K, ∀ n, ‖g b n‖ ≤ 1)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hp : ‖originalRationalKernelSum d r 0 X u (Icc 1 K) (fun b => g (b:ℤ)) -
      rationalModelKernelSum d r 0 X u (Icc 1 K) (fun b => g (b:ℤ))‖ ≤ εp)
    (hm : ‖originalRationalKernelSum d r 0 X u (Icc 1 K)
          (fun b n => g (-(b:ℤ)) (n+b)) -
      rationalModelKernelSum d r 0 X u (Icc 1 K)
          (fun b n => g (-(b:ℤ)) (n+b))‖ ≤ εm) :
    ‖originalSignedKernelSum d r X u K g -
      originalSignedModelKernelSum d r X u K g‖ ≤
        εp + εm + 4*(K:ℝ)^2*M/u := by
  let Am := ∑ b ∈ Icc 1 K, originalSignedKernelMean d r X u (-(b:ℤ)) (g (-(b:ℤ)))
  let Bm := ∑ b ∈ Icc 1 K, sourcesMean u (g (-(b:ℤ))) *
    signedPoissonKernelWeight r t (activeTwoMean d.factors.P₀ X u) (L₀ X) (-(b:ℤ))
  let Ar := originalRationalKernelSum d r 0 X u (Icc 1 K)
    (fun b n => g (-(b:ℤ)) (n+b))
  let Br := rationalModelKernelSum d r 0 X u (Icc 1 K)
    (fun b n => g (-(b:ℤ)) (n+b))
  have hgneg (b : ℕ) (hb : b ∈ Icc 1 K) : ∀ n, ‖g (-(b:ℤ)) n‖ ≤ 1 := by
    apply hg
    apply memNonzeroSignedGaps.mpr
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    exact ⟨by have := (mem_Icc.mp hb).1; omega, (mem_Icc.mp hb).2⟩
  have hAm : ‖Am-Ar‖ ≤ 2*(K:ℝ)^2*M/u := by
    dsimp only [Am, Ar, originalRationalKernelSum]
    simp only [Int.cast_zero, add_zero]
    apply sumGapBoundaryBound K hu hM
    intro b hb
    exact originalSignedKernelNegativeBoundary d r b hu hM _ (hgneg b hb) hK
  have hBm : ‖Br-Bm‖ ≤ 2*(K:ℝ)^2*M/u := by
    dsimp only [Bm, Br, rationalModelKernelSum]
    simp only [Int.cast_zero, add_zero]
    apply sumGapBoundaryBound K hu hM
    intro b hb
    exact signedPoissonWeightedSourceBoundary (t := t) r b
      (active_two_mean_nonneg d.factors.P₀ X u) hu hM _ (hgneg b hb) hK
  have hminus : ‖Am-Bm‖ ≤ εm + 4*(K:ℝ)^2*M/u := by
    change ‖Ar-Br‖ ≤ εm at hm
    exact (threeComplexComparisons Am Ar Br Bm hAm hm hBm).trans_eq (by ring)
  have hAsplit : originalSignedKernelSum d r X u K g =
      originalRationalKernelSum d r 0 X u (Icc 1 K) (fun b => g (b:ℤ)) + Am := by
    rw [originalSignedKernelSum, sumNonzeroSignedGaps, sum_add_distrib]
    simp_rw [originalSignedKernelPositive]
    simp only [originalRationalKernelSum, Int.cast_zero, add_zero, Am]
  have hBsplit : originalSignedModelKernelSum d r X u K g =
      rationalModelKernelSum d r 0 X u (Icc 1 K) (fun b => g (b:ℤ)) + Bm := by
    rw [originalSignedModelKernelSum, sumNonzeroSignedGaps, sum_add_distrib]
    simp only [rationalModelKernelSum, signedPoissonKernelWeight,
      Int.cast_zero, add_zero, Int.cast_natCast, Bm]
  rw [hAsplit, hBsplit, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hp hminus).trans_eq (by ring))

/-- Paper: eq:res-low-weighted (Equation C.12), the actual signed
original exponent kernel converges uniformly for arbitrary bounded complex
source weights at every admissible varying modulus and real source scale. -/
theorem dynamicSignedOriginalKernelUniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      ∀ r : ℕ, 0 < r → ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ Q : ℕ, 0 < Q → 2*(Q:ℝ) ≤ u → (Q:ℝ) ≤ u^(1/8:ℝ) →
        (∀ p ∈ twoShiftPrimeWindow X u, p.Coprime Q) →
      ∀ g : ℤ → ℕ → ℂ,
        (∀ b ∈ nonzeroSignedGaps (H X), ∀ n, ‖g b n‖ ≤ 1) →
        (∀ b ∈ nonzeroSignedGaps (H X), Function.Periodic (g b) Q) →
          ‖originalSignedKernelSum d r X u (H X) g -
            originalSignedModelKernelSum d r X u (H X) g‖ ≤ ε := by
  obtain ⟨CK, hCK, hKern⟩ := kernel_uniform_bound
  have hlim : Tendsto (fun X => (4*CK)*((H X:ℝ)^2/sqrt X)) atTop (𝓝 0) := by
    simpa using H_sq_div_sqrt_tendsto.const_mul (4*CK)
  filter_upwards [dynamicOriginalKernelUniform d (ε/3) (by linarith),
    hlim.eventually (ge_mem_nhds (show (0:ℝ)<ε/3 by linarith)),
    L₀_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with X hDyn hsmall hL hX
  intro r hr u hu Q hQ hQu hQpow hcop g hg hperiod
  have hsqrt : 0 < sqrt X := (by norm_num : (0:ℝ)<1).trans_le (Real.one_le_sqrt.mpr hX)
  have hup : 0 < u := hsqrt.trans_le hu.1
  have hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ CK := by
    intro x
    exact (hKern (L₀ X) (by linarith) x).trans
      (div_le_self hCK.le hL)
  have hmemP (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      (b:ℤ) ∈ nonzeroSignedGaps (H X) := by
    apply memNonzeroSignedGaps.mpr
    simpa only [Int.natAbs_natCast] using
      And.intro (by have := (mem_Icc.mp hb).1; omega : 0<b) (mem_Icc.mp hb).2
  have hmemN (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      -(b:ℤ) ∈ nonzeroSignedGaps (H X) := by
    apply memNonzeroSignedGaps.mpr
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
      And.intro (by have := (mem_Icc.mp hb).1; omega : 0<b) (mem_Icc.mp hb).2
  have hcard : (Icc 1 (H X)).card ≤ H X := by simp
  have hgap : ∀ b ∈ Icc 1 (H X), 1≤b ∧ b≤H X := fun b hb => mem_Icc.mp hb
  have hp := hDyn r hr 0 u hu Q hQ hQu hQpow hcop (Icc 1 (H X)) hcard hgap
    (fun b => g (b:ℤ))
    (fun b hb => hg _ (hmemP b hb))
    (fun b hb => hperiod _ (hmemP b hb))
  have hm := hDyn r hr 0 u hu Q hQ hQu hQpow hcop (Icc 1 (H X)) hcard hgap
    (fun b n => g (-(b:ℤ)) (n+b))
    (fun b hb n => hg _ (hmemN b hb) (n+b)) (by
      intro b hb n
      change g (-(b:ℤ)) (n+Q+b) = g (-(b:ℤ)) (n+b)
      rw [show n+Q+b=(n+b)+Q by omega, hperiod _ (hmemN b hb)])
  have hbnd : 4*(H X:ℝ)^2*CK/u ≤ ε/3 := by
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg (H X:ℝ)) hsqrt hu.1
    calc
      _ = (4*CK)*((H X:ℝ)^2/u) := by ring
      _ ≤ (4*CK)*((H X:ℝ)^2/sqrt X) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ ε/3 := hsmall
  exact (originalSignedKernelFiniteError d r (H X) hup hCK.le g hg hK hp hm).trans
    (by linarith)

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.sumGapBoundaryBound
#print axioms LambertDigits.Foundations.Analytic.threeComplexComparisons
#print axioms LambertDigits.Foundations.Analytic.originalSignedKernelFiniteError
#print axioms LambertDigits.Foundations.Analytic.dynamicSignedOriginalKernelUniform
