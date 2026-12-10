import LambertDigits.Foundations.Analytic.SignedOriginalKernelUniform

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois LambertDigits.Partial
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-low-weighted (Equation C.12), both actual signed
kernel sums are complex linear in the bounded source weight. -/
theorem signedKernelDifferenceScalar (r : ℕ) (X u : ℝ) (K : ℕ)
    (g : ℤ → ℕ → ℂ) (z : ℂ) :
    originalSignedKernelSum d r X u K (fun b n => z*g b n) -
      originalSignedModelKernelSum d r X u K (fun b n => z*g b n) =
      z*(originalSignedKernelSum d r X u K g -
        originalSignedModelKernelSum d r X u K g) := by
  have hmean (F : ℕ→ℂ) : sourcesMean u (fun n => z*F n) = z*sourcesMean u F := by
    unfold sourcesMean
    rw [← mul_sum]
    ring
  have hA : originalSignedKernelSum d r X u K (fun b n => z*g b n) =
      z*originalSignedKernelSum d r X u K g := by
    unfold originalSignedKernelSum originalSignedKernelMean
    simp_rw [mul_assoc, hmean]
    rw [← mul_sum]
  have hB : originalSignedModelKernelSum d r X u K (fun b n => z*g b n) =
      z*originalSignedModelKernelSum d r X u K g := by
    unfold originalSignedModelKernelSum
    simp_rw [hmean,mul_assoc]
    rw [← mul_sum]
  rw [hA,hB,mul_sub]

/-- Paper: eq:res-low-weighted (Equation C.12), the signed actual
kernel model is uniform for all complex Q-periodic weights with any fixed
finite bound M, including M=0, on every unchanged real inner source scale. -/
theorem dynamicSignedOriginalKernelBoundedUniform (M : ℝ) (hM : 0≤M)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop,
      ∀ r : ℕ, 0<r → ∀u∈Set.Icc (sqrt X) X,
      ∀Q:ℕ, 0<Q → 2*(Q:ℝ)≤u → (Q:ℝ)≤u^(1/8:ℝ) →
        (∀p∈twoShiftPrimeWindow X u,p.Coprime Q) →
      ∀g:ℤ→ℕ→ℂ,
        (∀b∈nonzeroSignedGaps (H X),∀n,‖g b n‖≤M) →
        (∀b∈nonzeroSignedGaps (H X),Function.Periodic (g b) Q) →
          ‖originalSignedKernelSum d r X u (H X) g -
            originalSignedModelKernelSum d r X u (H X) g‖≤ε := by
  let N := max 1 M
  have hN : 0<N := zero_lt_one.trans_le (le_max_left 1 M)
  have hMN : M≤N := le_max_right 1 M
  filter_upwards [dynamicSignedOriginalKernelUniform d (ε/N) (div_pos hε hN)] with X hX
  intro r hr u hu Q hQ hQu hQpow hcop g hg hperiod
  let gn : ℤ→ℕ→ℂ := fun b n => g b n / (N:ℂ)
  have hgn (b:ℤ) (hb:b∈nonzeroSignedGaps (H X)) (n:ℕ) : ‖gn b n‖≤1 := by
    dsimp only [gn]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
    exact (div_le_one hN).mpr ((hg b hb n).trans hMN)
  have hgnper (b:ℤ) (hb:b∈nonzeroSignedGaps (H X)) : Function.Periodic (gn b) Q := by
    intro n
    dsimp only [gn]
    rw [hperiod b hb n]
  have hsmall := hX r hr u hu Q hQ hQu hQpow hcop gn hgn hgnper
  have heq : (fun b n => (N:ℂ)*gn b n)=g := by
    funext b n
    dsimp only [gn]
    have hNC : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
    field_simp
  have hscalar := signedKernelDifferenceScalar d r X u (H X) gn (N:ℂ)
  rw [heq] at hscalar
  rw [hscalar,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
  calc
    _ ≤ N*(ε/N) := mul_le_mul_of_nonneg_left hsmall hN.le
    _ = ε := by field_simp

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.signedKernelDifferenceScalar
#print axioms LambertDigits.Foundations.Analytic.dynamicSignedOriginalKernelBoundedUniform
