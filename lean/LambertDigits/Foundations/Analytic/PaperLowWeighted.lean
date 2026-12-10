import LambertDigits.Foundations.Analytic.OriginalSignedLowLabels
import LambertDigits.Foundations.Analytic.SignedPeriodicLabels
import LambertDigits.Foundations.Analytic.PaperWeightedKernelComparison
import LambertDigits.Foundations.Analytic.PaperCappedLabels
import LambertDigits.Foundations.Analytic.PaperParameterUniform
import LambertDigits.Foundations.Analytic.OriginalSignedFourierBoundary

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois LambertDigits.Partial
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-low-weighted (Equation C.12), the actual printed
small-prime support/mark/phase pair indicator, periodically extended to
signed integer sources with the exact modulus Q. -/
def paperRecordedPairWeight (r R γ : ℕ) (X : ℝ) (b : ℤ) (n : ℕ) : ℂ :=
  signedPeriodicPairWeight (paperCappedLabel d r X) (LambertDigits.Arithmetic.Model.PaperParameter.Q X)
    (acceptedOriginalLabels c t r R γ) b n

/-- Paper: eq:res-low-weighted (Equation C.12), A_Q(b;u) is the
original real arithmetic source average of the actual recorded pair. -/
def paperRecordedPairMean (r R γ : ℕ) (X u : ℝ) (b : ℤ) : ℂ :=
  sourcesMean u (paperRecordedPairWeight d r R γ X b)

/-- Paper: eq:res-low-weighted (Equation C.12), the literal pair
record is 1-bounded for every signed gap and every source integer. -/
theorem paperRecordedPairWeightNorm (r R γ : ℕ) (X : ℝ) (b : ℤ) (n : ℕ) :
    ‖paperRecordedPairWeight d r R γ X b n‖≤1 :=
  signedPeriodicPairWeightNorm _ _ _ _ _

/-- Paper: eq:res-low-weighted (Equation C.12), the literal pair
record is periodic at Q, with no auxiliary modulus enlargement. -/
theorem paperRecordedPairWeightPeriodic (r R γ : ℕ) (X : ℝ) (b : ℤ) :
    Function.Periodic (paperRecordedPairWeight d r R γ X b)
      (LambertDigits.Arithmetic.Model.PaperParameter.Q X) :=
  signedPeriodicPairWeightPeriodic _ _ _ _

/-- Paper: eq:res-low-weighted (Equation C.12), both original
support/mark/phase labels agree with their actual printed record on the
common signed good event, at the same two positive source integers. -/
theorem paperRecordedPairWeightEqOriginal (r R γ : ℕ) {X u : ℝ}
    (hperiod : t ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q X)
    (hS : ∀p∈d.factors.S₀,p≤P X)
    (hPU : (P X:ℝ)≤meanBound X u)
    {b : ℤ} (hb : b∈nonzeroSignedGaps (H X))
    {n : ℕ} (hn : n∈sample u)
    (hpos : 0<(n:ℤ)+b) (hgood : paperGlobalGood X u n) :
    paperRecordedPairWeight d r R γ X b n =
      originalSignedLiteralWeight d r R γ b n := by
  have hn0 : n≠0 := by have := (mem_Ioc.mp hn).1; omega
  have hm0 : signedSource n b≠0 := by unfold signedSource; omega
  have hg0 : paperSourceGood X u n := by
    have hh := hgood 0 (by simp)
    simpa only [signedSource, add_zero, Int.toNat_natCast] using hh
  have hgb : paperSourceGood X u (signedSource n b) :=
    hgood b (memNonzeroSignedGaps.mp hb).2
  have hlabel0 : paperCappedLabel d r X n = d.literalMarkLabel r n :=
    paperCappedLabelEqOriginal d r hn0 hg0 hS hPU
  have hlabelb : paperCappedLabel d r X (signedSource n b) =
      d.literalMarkLabel r (signedSource n b) :=
    paperCappedLabelEqOriginal d r hm0 hgb hS hPU
  unfold paperRecordedPairWeight
  rw [signedPeriodicPairWeightEq (paperCappedLabelPeriodic d r X hperiod)
    _ b n hpos.le, hlabel0, hlabelb]
  simp only [originalSignedLiteralWeight, hpos, true_and]

/-- Paper: eq:res-low-weighted (Equation C.12), the full literal
signed Low term equals the printed weighted actual difference-Poisson
model up to a uniformly vanishing error on every real sqrt(X)≤u≤X.
The good event, periodic record and Q hypotheses are all proved inputs. -/
theorem paperLowWeightedUniform {r : ℕ} (hr : 0<r) (R γ : ℕ)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      ‖originalSignedLowContribution d r R γ X u -
        ∑b∈nonzeroSignedGaps (H X),
          signedPoissonKernelWeight r t (activeTwoMean d.factors.P₀ X u) (L₀ X) b *
            paperRecordedPairMean d r R γ X u b‖≤ε := by
  obtain ⟨CK,hCK,hKern⟩ := kernel_uniform_bound
  filter_upwards [dynamicSignedOriginalKernelUniform d (ε/2) (by linarith),
    paperGlobalGapMassUniform (ε/(8*CK)) (by positivity),
    paperParametersUniform d, originalSignedSourcesPositiveUniform,
    L₀_tendsto.eventually_ge_atTop 1,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 1]
      with X hmodel hbad hparam hpos hL hsqrt
  intro u hu
  have hup : 0<u := zero_lt_one.trans_le (hsqrt.trans hu.1)
  obtain ⟨hS,hperiod,hQ,hparamu⟩ := hparam
  obtain ⟨hPU,hQpow,hQtwo,_hcopActive⟩ := hparamu u hu
  have hK : ∀x:ℝ, ‖kernel (L₀ X) x‖≤CK := by
    intro x
    exact (hKern (L₀ X) (by linarith) x).trans (div_le_self hCK.le hL)
  have hfirst := originalSignedKernelGoodComparison d r (H X) hup hCK.le
    (originalSignedLiteralWeight d r R γ) (paperRecordedPairWeight d r R γ X)
    (fun b hb n => originalSignedLiteralWeightNorm d r R γ b n)
    (fun b hb n => paperRecordedPairWeightNorm d r R γ X b n) hK (by
      intro b hb n hn hgood
      exact (paperRecordedPairWeightEqOriginal d r R γ hperiod hS hPU hb hn
        (hpos u hu b hb n hn) hgood).symm)
  have hfirstSmall :
      ‖originalSignedKernelSum d r X u (H X) (originalSignedLiteralWeight d r R γ) -
        originalSignedKernelSum d r X u (H X) (paperRecordedPairWeight d r R γ X)‖≤ε/2 := by
    apply hfirst.trans
    calc
      _ = (4*CK)*((H X:ℝ)*paperGlobalBadMass X u) := by ring
      _ ≤ (4*CK)*(ε/(8*CK)) := mul_le_mul_of_nonneg_left (hbad u hu) (by positivity)
      _ = ε/2 := by field_simp; ring
  have hsecond := hmodel r hr u hu (LambertDigits.Arithmetic.Model.PaperParameter.Q X) hQ hQtwo hQpow
    (fun p hp => paperWindowPrimesCoprimeModulus X u hp)
    (paperRecordedPairWeight d r R γ X)
    (fun b hb n => paperRecordedPairWeightNorm d r R γ X b n)
    (fun b hb => paperRecordedPairWeightPeriodic d r R γ X b)
  rw [originalSignedLowEqLiteralKernel]
  have heq : originalSignedModelKernelSum d r X u (H X)
      (paperRecordedPairWeight d r R γ X) =
      ∑b∈nonzeroSignedGaps (H X),
        signedPoissonKernelWeight r t (activeTwoMean d.factors.P₀ X u) (L₀ X) b *
          paperRecordedPairMean d r R γ X u b := by
    unfold originalSignedModelKernelSum paperRecordedPairMean
    apply sum_congr rfl
    intro b hb
    ring
  rw [← heq]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (originalSignedKernelSum d r X u (H X) (paperRecordedPairWeight d r R γ X)) _).trans
      ((add_le_add hfirstSmall hsecond).trans_eq (by ring))

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperRecordedPairWeightNorm
#print axioms LambertDigits.Foundations.Analytic.paperRecordedPairWeightPeriodic
#print axioms LambertDigits.Foundations.Analytic.paperRecordedPairWeightEqOriginal
#print axioms LambertDigits.Foundations.Analytic.paperLowWeightedUniform
