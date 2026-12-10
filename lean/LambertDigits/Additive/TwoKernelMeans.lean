import LambertDigits.Additive.TwoKernelSource
import LambertDigits.Additive.PowerPairExpansion

/-! # Summing the separately coupled two-site expectations -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), deleting
exponent pairs only decreases the nonnegative product-profile sum. -/
theorem poissonPairProfileSubsetSumLe {μ L : ℝ} (hμ : 0≤μ) (hL : 1≤L)
    (S : Finset ℕ) (T : Finset (ℕ×ℕ)) (hT : T⊆S×ˢS) :
    ‖∑kl∈T,poissonPairMean μ (fun z => (twoKernelProfile L kl.1 kl.2 z : ℂ))‖≤9*L^2 := by
  rw [←poissonPairMeanFinsetSum hμ T _ (fun _ => 1)
    (fun kl hkl z => twoKernelProfileNormLe (lt_of_lt_of_le zero_lt_one hL) _ _ _)]
  apply poissonPairMeanNormLe hμ
  intro z
  have he : (∑kl∈T,(twoKernelProfile L kl.1 kl.2 z : ℂ))=
      ((∑kl∈T,twoKernelProfile L kl.1 kl.2 z : ℝ) : ℂ) := by push_cast; rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun _ _ => twoKernelProfileNonneg _ _ _ _))]
  calc
    _ ≤ ∑kl∈S×ˢS,twoKernelProfile L kl.1 kl.2 z :=
      sum_le_sum_of_subset_of_nonneg hT (fun kl hkl hnot => twoKernelProfileNonneg _ _ _ _)
    _ ≤ 9*L^2 := by simpa only [sum_product] using twoKernelProfileSumLe hL S z

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), first compare
each original pair expectation to its independent Poisson model, then sum
the common model profiles. No pointwise sum of different right counters occurs. -/
theorem twoKernelSourceProfilesSumLe {X u L μ ε : ℝ} (hμ : 0≤μ) (hL : 1≤L)
    (S : Finset ℕ) (T : Finset (ℕ×ℕ)) (hT : T⊆S×ˢS) (gap : ℕ×ℕ → ℕ)
    (hTest : ∀kl∈T,
      ‖twoSiteMiddleMean X u (gap kl) (fun z => (twoKernelProfile L kl.1 kl.2 z : ℂ))-
        poissonPairMean μ (fun z => (twoKernelProfile L kl.1 kl.2 z : ℂ))‖≤ε) :
    (∑kl∈T,(twoSiteMiddleMean X u (gap kl)
      (fun z => (twoKernelProfile L kl.1 kl.2 z : ℂ))).re)≤9*L^2+(T.card : ℝ)*ε := by
  have hp := poissonPairProfileSubsetSumLe hμ hL S T hT
  have hpoint (kl : ℕ×ℕ) (hkl : kl∈T) :
      (twoSiteMiddleMean X u (gap kl) (fun z => (twoKernelProfile L kl.1 kl.2 z : ℂ))).re≤
        (poissonPairMean μ (fun z => (twoKernelProfile L kl.1 kl.2 z : ℂ))).re+ε := by
    have hh := (Complex.re_le_norm _).trans (hTest kl hkl)
    rw [Complex.sub_re] at hh
    linarith
  calc
    _ ≤ ∑kl∈T,((poissonPairMean μ
        (fun z => (twoKernelProfile L kl.1 kl.2 z : ℂ))).re+ε) := sum_le_sum hpoint
    _ = (∑kl∈T,poissonPairMean μ
        (fun z => (twoKernelProfile L kl.1 kl.2 z : ℂ))).re+(T.card : ℝ)*ε := by
      rw [sum_add_distrib,←Complex.re_sum]
      simp
    _ ≤ _ := add_le_add ((Complex.re_le_norm _).trans hp) le_rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
product-Poisson kernel expectation is exactly p_k p_l. -/
theorem twoKernelPoissonMeanEq {μ L : ℝ} (hμ : 0≤μ) (hL : 0<L) (k l : ℕ) :
    poissonPairMean μ (twoKernelTest L k l)=
      singlePoissonKernelMass μ L k*singlePoissonKernelMass μ L l := by
  obtain ⟨C,hC,hK⟩ := kernel_uniform_bound
  exact poissonPairProduct hμ (fun z => kernel L ((z : ℝ)-(k : ℝ)))
    (fun z => kernel L ((z : ℝ)-(l : ℝ))) (fun z => hK L hL _) (fun z => hK L hL _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), explicit
finite source-to-Poisson error. Only coupling errors and the actual common
exception receive the exponent-pair count; the main rest costs A·9L². -/
theorem powerPairLowModelError {alpha X u M A μ ε : ℝ} (hu : 0<u)
    (hμ : 0≤μ) (hL : 1≤L₀ X) (hA : 0≤A) (K : ℕ) (good : ℕ → Prop)
    (hK : ∀x : ℝ,‖kernel (L₀ X) x‖≤M)
    (hshift : ∀x y δ ε' : ℝ, |δ|≤(w X : ℝ) → |ε'|≤(w X : ℝ) →
      ‖kernel (L₀ X) (x+δ)*kernel (L₀ X) (y+ε')-kernel (L₀ X) x*kernel (L₀ X) y‖≤
        A*(gridProfile (L₀ X) x*gridProfile (L₀ X) y))
    (hgood : ∀kl∈powerExponentPairs alpha K,∀n∈sample u,good n →
      outsideCount X u n≤w X ∧ outsideCount X u (n+powerPairGap alpha kl)≤w X)
    (hProfile : ∀kl∈powerExponentPairs alpha K,
      ‖twoSiteMiddleMean X u (powerPairGap alpha kl)
          (fun z => (twoKernelProfile (L₀ X) kl.1 kl.2 z : ℂ))-
        poissonPairMean μ (fun z => (twoKernelProfile (L₀ X) kl.1 kl.2 z : ℂ))‖≤ε)
    (hKernel : ∀kl∈powerExponentPairs alpha K,
      ‖twoSiteMiddleMean X u (powerPairGap alpha kl) (twoKernelTest (L₀ X) kl.1 kl.2)-
        poissonPairMean μ (twoKernelTest (L₀ X) kl.1 kl.2)‖≤M^2*ε) :
    ‖powerPairLow alpha K X u-
      2*(∑kl∈powerExponentPairs alpha K,
        singlePoissonKernelMass μ (L₀ X) kl.1*singlePoissonKernelMass μ (L₀ X) kl.2)‖≤
      2*(A*(9*(L₀ X)^2+((powerExponentPairs alpha K).card : ℝ)*ε)+
        2*M^2*((powerExponentPairs alpha K).card : ℝ)*sourceBadMean u good+
        ((powerExponentPairs alpha K).card : ℝ)*M^2*ε) := by
  let T := powerExponentPairs alpha K
  have hprof := twoKernelSourceProfilesSumLe hμ hL (range (K+1)) T
    (filter_subset _ _) (powerPairGap alpha) hProfile
  have hpoint (kl : ℕ×ℕ) (hkl : kl∈T) :
      ‖twoFrequencyLow (powerPairGap alpha kl) kl.1 kl.2 X u-
        singlePoissonKernelMass μ (L₀ X) kl.1*singlePoissonKernelMass μ (L₀ X) kl.2‖≤
      A*(twoSiteMiddleMean X u (powerPairGap alpha kl)
        (fun z => (twoKernelProfile (L₀ X) kl.1 kl.2 z : ℂ))).re+
        2*M^2*sourceBadMean u good+M^2*ε := by
    rw [←twoKernelPoissonMeanEq hμ (lt_of_lt_of_le zero_lt_one hL)]
    exact (norm_sub_le_norm_sub_add_norm_sub _
      (twoSiteMiddleMean X u (powerPairGap alpha kl) (twoKernelTest (L₀ X) kl.1 kl.2)) _).trans
      (add_le_add (twoKernelSourceError hu _ _ _ good hA hK hshift (hgood kl hkl))
        (hKernel kl hkl))
  unfold powerPairLow
  rw [←mul_sub,←sum_sub_distrib,norm_mul]
  norm_num only [Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ)≤2)
  calc
    _ ≤ ∑kl∈T,‖twoFrequencyLow (powerPairGap alpha kl) kl.1 kl.2 X u-
        singlePoissonKernelMass μ (L₀ X) kl.1*singlePoissonKernelMass μ (L₀ X) kl.2‖ := norm_sum_le _ _
    _ ≤ ∑kl∈T,(A*(twoSiteMiddleMean X u (powerPairGap alpha kl)
        (fun z => (twoKernelProfile (L₀ X) kl.1 kl.2 z : ℂ))).re+
        2*M^2*sourceBadMean u good+M^2*ε) := sum_le_sum hpoint
    _ = A*(∑kl∈T,(twoSiteMiddleMean X u (powerPairGap alpha kl)
        (fun z => (twoKernelProfile (L₀ X) kl.1 kl.2 z : ℂ))).re)+
        2*M^2*(T.card : ℝ)*sourceBadMean u good+(T.card : ℝ)*M^2*ε := by
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hprof hA) le_rfl) le_rfl

end LambertDigits.Additive
