import LambertDigits.Additive.ArcKernels

/-! # Exact two-frequency orthogonality and low kernels -/
noncomputable section
open Finset MeasureTheory LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), integer
orthogonality under the actual centered probability frequency measure. -/
theorem centeredCharacterIntegral (z : ℤ) :
    (∫θ,ePhase (θ*(z : ℝ)) ∂frequencyMass)=if z=0 then 1 else 0 := by
  rw [frequencyMass,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num : (-1/2 : ℝ)≤1/2)]
  exact integral_ePhase_integer_centered z

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the finite
two-dimensional integral factors without a joint-source independence claim. -/
theorem finiteTwoFrequencyIntegral {I : Type*} (S : Finset I)
    (f g : I → ℝ → ℂ)
    (hf : ∀i∈S, Integrable (f i) frequencyMass)
    (hg : ∀i∈S, Integrable (g i) frequencyMass) :
    (∫θ,∫φ,∑i∈S,f i θ*g i φ ∂frequencyMass ∂frequencyMass)=
      ∑i∈S,(∫θ,f i θ ∂frequencyMass)*(∫φ,g i φ ∂frequencyMass) := by
  have hinner (θ : ℝ) :
      (∫φ,∑i∈S,f i θ*g i φ ∂frequencyMass)=
        ∑i∈S,f i θ*(∫φ,g i φ ∂frequencyMass) := by
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro i hi
      exact (hg i hi).const_mul _
  simp_rw [hinner]
  rw [integral_finsetSum]
  · simp only [integral_mul_const]
  · intro i hi
    exact (hf i hi).mul_const _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), exact
two-dimensional expansion of both omega indicators on any finite source set. -/
theorem finiteTwoFrequencyCount {I : Type*} (S : Finset I) (v w : I → ℤ) :
    ((S.filter (fun i => v i=0 ∧ w i=0)).card : ℂ)=
      ∫θ,∫φ,∑i∈S,ePhase (θ*(v i : ℝ))*ePhase (φ*(w i : ℝ))
        ∂frequencyMass ∂frequencyMass := by
  rw [finiteTwoFrequencyIntegral]
  · simp_rw [centeredCharacterIntegral]
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp_all
  · intro i hi
    exact (continuous_ePhase.comp (continuous_id.mul continuous_const)).continuousOn.integrableOn_Icc
  · intro i hi
    exact (continuous_ePhase.comp (continuous_id.mul continuous_const)).continuousOn.integrableOn_Icc

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), applying the
same low cutoff in both coordinates produces the product of the actual kernels. -/
theorem finiteTwoFrequencyLow {I : Type*} (S : Finset I) (v w : I → ℤ)
    {L : ℝ} (hL : 4≤L) :
    (∫θ,∫φ,∑i∈S, ((eta (L*θ) : ℂ)*ePhase (θ*(v i : ℝ)))*
      ((eta (L*φ) : ℂ)*ePhase (φ*(w i : ℝ))) ∂frequencyMass ∂frequencyMass)=
      ∑i∈S,kernel L (v i : ℝ)*kernel L (w i : ℝ) := by
  rw [finiteTwoFrequencyIntegral]
  · have hk (x : ℝ) : (∫θ,(eta (L*θ) : ℂ)*ePhase (θ*x) ∂frequencyMass)=kernel L x := by
      simpa only [frequencyMass,neg_div] using (kernel_eq_setIntegral hL x).symm
    simp only [hk]
  · intro i hi
    exact ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
      (continuous_ePhase.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc
  · intro i hi
    exact ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
      (continuous_ePhase.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
omega-pair character mean, with both exponent frequencies retained. -/
def twoFrequencySourceMean (b k l : ℕ) (u θ φ : ℝ) : ℂ :=
  (1/(u : ℂ))*∑n∈Ioc ⌊u⌋₊ ⌊2*u⌋₊,
    ePhase (θ*((LambertDigits.Arithmetic.Model.omega n : ℝ)-(k : ℝ)))*
      ePhase (φ*((LambertDigits.Arithmetic.Model.omega (n+b) : ℝ)-(l : ℝ)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
first high-frequency term, leaving the second function arbitrary. -/
def twoFrequencyHighFirst (b k l : ℕ) (X u : ℝ) : ℂ :=
  ∫θ,∫φ,(highWeight X θ : ℂ)*twoFrequencySourceMean b k l u θ φ
    ∂frequencyMass ∂frequencyMass

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the second
high-frequency term will use AS after interchanging its two functions. -/
def twoFrequencyHighSecond (b k l : ℕ) (X u : ℝ) : ℂ :=
  ∫θ,∫φ,(eta (L₀ X*θ) : ℂ)*(highWeight X φ : ℂ)*
    twoFrequencySourceMean b k l u θ φ ∂frequencyMass ∂frequencyMass

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), continuity
of the genuine two-frequency source mean in each frequency separately. -/
theorem twoFrequencySourceMeanContinuous (b k l : ℕ) (u : ℝ) :
    Continuous (fun p : ℝ×ℝ => twoFrequencySourceMean b k l u p.1 p.2) := by
  unfold twoFrequencySourceMean
  apply continuous_const.mul
  apply continuous_finset_sum
  intro n hn
  exact (continuous_ePhase.comp (continuous_fst.mul continuous_const)).mul
    (continuous_ePhase.comp (continuous_snd.mul continuous_const))

end LambertDigits.Additive
