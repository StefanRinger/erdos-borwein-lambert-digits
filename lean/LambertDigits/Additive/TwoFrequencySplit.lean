import LambertDigits.Additive.TwoFrequencyHigh
import LambertDigits.Collision.SourcesMean

/-! # Exact two-frequency low/high decomposition for each exponent pair -/
noncomputable section
open Finset MeasureTheory LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
count of the prescribed two exponents on the original source interval. -/
def twoFrequencyCount (b k l : ℕ) (u : ℝ) : ℂ :=
  (((LambertDigits.Arithmetic.Model.sample u).filter (fun n => LambertDigits.Arithmetic.Model.omega n=k ∧
    LambertDigits.Arithmetic.Model.omega (n+b)=l)).card : ℂ)/(u : ℂ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
low-frequency contribution before any source or Poisson replacement. -/
def twoFrequencyLow (b k l : ℕ) (X u : ℝ) : ℂ :=
  sourcesMean u (fun n =>
    kernel (L₀ X) ((LambertDigits.Arithmetic.Model.omega n : ℝ)-(k : ℝ))*
      kernel (L₀ X) ((LambertDigits.Arithmetic.Model.omega (n+b) : ℝ)-(l : ℝ)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), arbitrary
continuous rectangular frequency weights factor only in the Fourier variables. -/
theorem twoFrequencyWeightedMean (b k l : ℕ) (u : ℝ) (A B : ℝ → ℂ)
    (hA : Continuous A) (hB : Continuous B) :
    (∫θ,∫φ,A θ*B φ*twoFrequencySourceMean b k l u θ φ ∂frequencyMass ∂frequencyMass)=
      (1/(u : ℂ))*∑n∈LambertDigits.Arithmetic.Model.sample u,
        (∫θ,A θ*ePhase (θ*((LambertDigits.Arithmetic.Model.omega n : ℝ)-(k : ℝ))) ∂frequencyMass)*
        (∫φ,B φ*ePhase (φ*((LambertDigits.Arithmetic.Model.omega (n+b) : ℝ)-(l : ℝ))) ∂frequencyMass) := by
  have he (θ φ : ℝ) : A θ*B φ*twoFrequencySourceMean b k l u θ φ =
      (1/(u : ℂ))*∑n∈LambertDigits.Arithmetic.Model.sample u,
        (A θ*ePhase (θ*((LambertDigits.Arithmetic.Model.omega n : ℝ)-(k : ℝ))))*
        (B φ*ePhase (φ*((LambertDigits.Arithmetic.Model.omega (n+b) : ℝ)-(l : ℝ)))) := by
    unfold twoFrequencySourceMean LambertDigits.Arithmetic.Model.sample
    simp only [mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  simp_rw [he,integral_const_mul]
  congr 1
  apply finiteTwoFrequencyIntegral
  · intro n hn
    exact (hA.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc
  · intro n hn
    exact (hB.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), exact
two-dimensional orthogonality for the literal arithmetic exponent count. -/
theorem twoFrequencyCountEqIntegral (b k l : ℕ) (u : ℝ) :
    twoFrequencyCount b k l u =
      ∫θ,∫φ,twoFrequencySourceMean b k l u θ φ ∂frequencyMass ∂frequencyMass := by
  have h := twoFrequencyWeightedMean b k l u (fun _ => 1) (fun _ => 1)
    continuous_const continuous_const
  simp only [one_mul] at h
  rw [h]
  have he (n j : ℕ) : (∫θ,ePhase (θ*((n : ℝ)-(j : ℝ))) ∂frequencyMass)=
      if n=j then 1 else 0 := by
    have hh := centeredCharacterIntegral ((n : ℤ)-(j : ℤ))
    simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero,Int.natCast_inj] using hh
  simp_rw [he]
  unfold twoFrequencyCount
  rw [card_filter]
  push_cast
  rw [div_eq_mul_inv,mul_comm]
  simp only [one_div]
  congr 1
  apply sum_congr rfl
  intro n hn
  split_ifs <;> simp_all

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), applying the
two actual smooth cutoffs gives precisely the two real source kernels. -/
theorem twoFrequencyLowEqIntegral (b k l : ℕ) {X : ℝ} (hL : 4≤L₀ X) (u : ℝ) :
    twoFrequencyLow b k l X u =
      ∫θ,∫φ,(eta (L₀ X*θ) : ℂ)*(eta (L₀ X*φ) : ℂ)*
        twoFrequencySourceMean b k l u θ φ ∂frequencyMass ∂frequencyMass := by
  have hc : Continuous (fun θ : ℝ => (eta (L₀ X*θ) : ℂ)) :=
    Complex.continuous_ofReal.comp (eta_continuous.comp (continuous_const.mul continuous_id))
  rw [twoFrequencyWeightedMean b k l u _ _ hc hc]
  have hk (x : ℝ) : (∫θ,(eta (L₀ X*θ) : ℂ)*ePhase (θ*x) ∂frequencyMass)=kernel (L₀ X) x := by
    simpa only [frequencyMass,neg_div] using (kernel_eq_setIntegral hL x).symm
  simp_rw [hk]
  unfold twoFrequencyLow sourcesMean
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
two-exponent count splits into the product low kernel and the two AS pieces. -/
theorem twoFrequencyCountEqLowHigh (b k l : ℕ) {X : ℝ} (hL : 4≤L₀ X) (u : ℝ) :
    twoFrequencyCount b k l u=twoFrequencyLow b k l X u+
      twoFrequencyHighFirst b k l X u+twoFrequencyHighSecond b k l X u := by
  let low : ℝ → ℂ := fun θ => (eta (L₀ X*θ) : ℂ)
  let high : ℝ → ℂ := fun θ => (highWeight X θ : ℂ)
  have hl : Continuous low := Complex.continuous_ofReal.comp
    (eta_continuous.comp (continuous_const.mul continuous_id))
  have hh : Continuous high := Complex.continuous_ofReal.comp (high_weight_continuous X)
  have hsum (x : ℝ) :
      (∫θ,low θ*ePhase (θ*x) ∂frequencyMass)+
        (∫θ,high θ*ePhase (θ*x) ∂frequencyMass)=
          ∫θ,ePhase (θ*x) ∂frequencyMass := by
    have hli : Integrable (fun θ => low θ*ePhase (θ*x)) frequencyMass :=
      ((hl.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc)
    have hhi : Integrable (fun θ => high θ*ePhase (θ*x)) frequencyMass :=
      ((hh.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc)
    rw [←integral_add hli hhi]
    apply integral_congr_ae
    filter_upwards [] with θ
    simp only [low,high,highWeight,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [twoFrequencyCountEqIntegral,twoFrequencyLowEqIntegral b k l hL]
  unfold twoFrequencyHighFirst twoFrequencyHighSecond
  have hf := twoFrequencyWeightedMean b k l u (fun _ => 1) (fun _ => 1)
    continuous_const continuous_const
  simp only [one_mul] at hf
  have hf1 := twoFrequencyWeightedMean b k l u high (fun _ => 1) hh continuous_const
  simp only [mul_one,one_mul] at hf1
  rw [hf,twoFrequencyWeightedMean b k l u low low hl hl,hf1,
    twoFrequencyWeightedMean b k l u low high hl hh]
  rw [←mul_add,←mul_add,←sum_add_distrib,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hleft := hsum ((LambertDigits.Arithmetic.Model.omega n : ℝ)-(k : ℝ))
  have hright := hsum ((LambertDigits.Arithmetic.Model.omega (n+b) : ℝ)-(l : ℝ))
  rw [←hleft,←hright]
  ring

end LambertDigits.Additive
