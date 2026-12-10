import LambertDigits.Additive.TwoSiteModel
import LambertDigits.Collision.LowFrequencyModel

/-! # Product kernel envelopes before and after the unconditional pair coupling -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
two-dimensional low-frequency test. -/
def twoKernelTest (L : ℝ) (k l : ℕ) (z : ℕ×ℕ) : ℂ :=
  kernel L ((z.1 : ℝ)-(k : ℝ))*kernel L ((z.2 : ℝ)-(l : ℝ))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), a product
derivative envelope that is summable in both exponent indices. -/
def twoKernelProfile (L : ℝ) (k l : ℕ) (z : ℕ×ℕ) : ℝ :=
  gridProfile L ((z.1 : ℝ)-(k : ℝ))*gridProfile L ((z.2 : ℝ)-(l : ℝ))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the product
profile is nonnegative everywhere. -/
theorem twoKernelProfileNonneg (L : ℝ) (k l : ℕ) (z : ℕ×ℕ) :
    0≤twoKernelProfile L k l z :=
  mul_nonneg (gridProfile_nonneg _ _) (gridProfile_nonneg _ _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the profile
test has norm at most one for the genuine two-site coupling. -/
theorem twoKernelProfileNormLe {L : ℝ} (hL : 0<L) (k l : ℕ) (z : ℕ×ℕ) :
    ‖(twoKernelProfile L k l z : ℂ)‖≤1 := by
  rw [twoKernelProfile,Complex.ofReal_mul,norm_mul]
  exact (mul_le_mul (norm_profile_le_one hL _) (norm_profile_le_one hL _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), after passing
to a common independent Poisson pair the full double lattice costs 9L². -/
theorem twoKernelProfileSumLe {L : ℝ} (hL : 1≤L) (S : Finset ℕ) (z : ℕ×ℕ) :
    (∑k∈S,∑l∈S,twoKernelProfile L k l z)≤9*L^2 := by
  have hleft := gridProfile_nat_finset_sum_le hL S (z.1 : ℤ)
  have hright := gridProfile_nat_finset_sum_le hL S (z.2 : ℤ)
  simp only [Int.cast_sub,Int.cast_natCast] at hleft hright
  calc
    _ = (∑k∈S,gridProfile L ((z.1 : ℝ)-(k : ℝ)))*
        (∑l∈S,gridProfile L ((z.2 : ℝ)-(l : ℝ))) := by
      simp only [twoKernelProfile,mul_sum,sum_mul]
      exact sum_comm
    _ ≤ (3*L)*(3*L) := mul_le_mul hleft hright
      (sum_nonneg (fun _ _ => gridProfile_nonneg _ _)) (by linarith)
    _ = 9*L^2 := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), bounded
product-Poisson tests are actually summable. -/
theorem poissonPairMeanSummable {μ : ℝ} (hμ : 0≤μ) (F : ℕ×ℕ → ℂ)
    {M : ℝ} (hF : ∀z,‖F z‖≤M) :
    Summable (fun z : ℕ×ℕ =>
      ((PaperParameter.poissonMass μ z.1*PaperParameter.poissonMass μ z.2 : ℝ) : ℂ)*F z) :=
  complex_mean_summable (poissonPairLaw μ hμ) F hF

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the product
Poisson mean retains a uniform test bound. -/
theorem poissonPairMeanNormLe {μ : ℝ} (hμ : 0≤μ) (F : ℕ×ℕ → ℂ)
    {M : ℝ} (hF : ∀z,‖F z‖≤M) : ‖poissonPairMean μ F‖≤M :=
  norm_complex_mean_le (poissonPairLaw μ hμ) F hF

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), finite
exponent sums pass through the independent Poisson expectation. -/
theorem poissonPairMeanFinsetSum {μ : ℝ} (hμ : 0≤μ)
    {I : Type*} (S : Finset I) (F : I → ℕ×ℕ → ℂ) (M : I → ℝ)
    (hF : ∀i∈S,∀z,‖F i z‖≤M i) :
    poissonPairMean μ (fun z => ∑i∈S,F i z)=∑i∈S,poissonPairMean μ (F i) := by
  unfold poissonPairMean
  simp_rw [mul_sum]
  exact Summable.tsum_finsetSum (fun i hi => poissonPairMeanSummable hμ (F i) (hF i hi))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the profile
bound is used on the model expectations, after each pair has been coupled. -/
theorem poissonPairProfileSumLe {μ L : ℝ} (hμ : 0≤μ) (hL : 1≤L) (S : Finset ℕ) :
    ‖∑k∈S,∑l∈S,poissonPairMean μ (fun z => (twoKernelProfile L k l z : ℂ))‖≤9*L^2 := by
  let F : (ℕ×ℕ) → (ℕ×ℕ) → ℂ := fun kl z => (twoKernelProfile L kl.1 kl.2 z : ℂ)
  have hsum : (∑k∈S,∑l∈S,poissonPairMean μ (fun z => (twoKernelProfile L k l z : ℂ))) =
      ∑kl∈S×ˢS,poissonPairMean μ (F kl) := by simp only [sum_product,F]
  rw [hsum,←poissonPairMeanFinsetSum hμ (S×ˢS) F (fun _ => 1)
    (fun kl hkl z => twoKernelProfileNormLe (lt_of_lt_of_le zero_lt_one hL) _ _ _)]
  apply poissonPairMeanNormLe hμ
  intro z
  have he : (∑kl∈S×ˢS,F kl z) = ((∑k∈S,∑l∈S,twoKernelProfile L k l z : ℝ) : ℂ) := by
    simp only [sum_product,F]
    push_cast
    rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => twoKernelProfileNonneg _ _ _ _)))]
  exact twoKernelProfileSumLe hL S z

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), two bounded
source-dependent rests cost a product profile; summing model expectations
therefore gives O(w/L), not a spurious exponent-count factor. -/
theorem twoKernelShiftEnvelope :
    ∃C : ℝ, 0<C ∧ ∀L : ℝ, 0<L → ∀r : ℝ, 0≤r → r≤L →
      ∀x y δ ε : ℝ, |δ|≤r → |ε|≤r →
      ‖kernel L (x+δ)*kernel L (y+ε)-kernel L x*kernel L y‖≤
        (C*r/L^3)*(gridProfile L x*gridProfile L y) := by
  obtain ⟨A,hA,hdecay⟩ := kernel_polynomial_decay 2
  obtain ⟨B,hB,hshift⟩ := kernel_small_shift_bound
  refine ⟨5*A*B,by positivity,?_⟩
  intro L hL r hr hrL x y δ ε hδ hε
  have hk (z : ℝ) : ‖kernel L z‖≤(A/L)*gridProfile L z := by
    simpa only [gridProfile,inverseSquareProfile,div_eq_mul_inv,one_mul] using hdecay L hL z
  have hshifted : ‖kernel L (y+ε)‖≤(4*A/L)*gridProfile L y := by
    calc
      _ ≤ (A/L)*gridProfile L (y+ε) := hk _
      _ ≤ (A/L)*(4*gridProfile L y) := mul_le_mul_of_nonneg_left
        (gridProfile_shift_le hL (by simpa using hε.trans hrL)) (by positivity)
      _ = _ := by ring
  have he : kernel L (x+δ)*kernel L (y+ε)-kernel L x*kernel L y =
      (kernel L (x+δ)-kernel L x)*kernel L (y+ε)+
        kernel L x*(kernel L (y+ε)-kernel L y) := by ring
  rw [he]
  calc
    _ ≤ ‖kernel L (x+δ)-kernel L x‖*‖kernel L (y+ε)‖+
        ‖kernel L x‖*‖kernel L (y+ε)-kernel L y‖ := by
      simpa only [norm_mul] using norm_add_le
        ((kernel L (x+δ)-kernel L x)*kernel L (y+ε))
        (kernel L x*(kernel L (y+ε)-kernel L y))
    _ ≤ ((B*r/L^2)*gridProfile L x)*((4*A/L)*gridProfile L y)+
        ((A/L)*gridProfile L x)*((B*r/L^2)*gridProfile L y) :=
      add_le_add (mul_le_mul (hshift L hL r hr hrL x δ hδ) hshifted
        (norm_nonneg _) (mul_nonneg (by positivity) (gridProfile_nonneg _ _)))
        (mul_le_mul (hk x) (hshift L hL r hr hrL y ε hε)
          (norm_nonneg _) (mul_nonneg (by positivity) (gridProfile_nonneg _ _)))
    _ = _ := by field_simp; ring

end LambertDigits.Additive
